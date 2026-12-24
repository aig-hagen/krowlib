/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Complexity.RAM.Basic

/-!
# Executing RAM programs

An executable run function for the RAM. The guesses of a nondeterministic program are read from a
sequence `g : ℕ → ℕ` given in advance, so that the run is a function of `g`. A program accepts iff
the run succeeds for some `g`: this is the usual description of nondeterminism by certificates,
compare the proof of Theorem 2.6 in Arora and Barak (2009).

## Main definitions

* `RAM.next B v i c`: the successor of `c` under `i` when a guess takes the value `v`.
* `RAM.run P B T g c`: the configuration at `accept` that `P` reaches from `c` within `T` steps
  with the guesses `g`, if there is one.

## Main results

* `RAM.accepts_iff_run`: `P` accepts iff `run` succeeds for some sequence of guesses.
* `RAM.Program.IsDeterministic.accepts_iff_run`: for a deterministic program the guesses do not
  matter, so acceptance within given bounds can be decided by running the program.

## Implementation notes

* Step `j` of the run reads entry `j` of `g`, whether or not it is a guess. So a sequence contains
  entries that are never used, and no counter for the guesses is needed.

## References

* S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Theorem 2.6.
-/

@[expose] public section

namespace RAM

variable {R B v : ℕ} {i : Instr R} {c c' : Config R} {P : Program R}

/-! ### The successor function -/

/-- The successor of `c` under the instruction `i` when a guess takes the value `v`; `none` if the
instruction cannot be executed with values below `B`, or is `accept`. -/
def next (B v : ℕ) : Instr R → Config R → Option (Config R)
  | .loadc d w, c =>
    if w < B then some { c with pc := c.pc + 1, reg := Function.update c.reg d w } else none
  | .add d a b, c =>
    if c.reg a + c.reg b < B then
      some { c with pc := c.pc + 1, reg := Function.update c.reg d (c.reg a + c.reg b) }
    else none
  | .sub d a b, c =>
    some { c with pc := c.pc + 1, reg := Function.update c.reg d (c.reg a - c.reg b) }
  | .jz r t, c => some { c with pc := if c.reg r = 0 then t else c.pc + 1 }
  | .jlt a b t, c => some { c with pc := if c.reg a < c.reg b then t else c.pc + 1 }
  | .load d a, c =>
    if c.mem (c.reg a) < B then
      some { c with pc := c.pc + 1, reg := Function.update c.reg d (c.mem (c.reg a)) }
    else none
  | .store a s, c =>
    some { c with pc := c.pc + 1, mem := Function.update c.mem (c.reg a) (c.reg s) }
  | .guess d, c =>
    if v < B then some { c with pc := c.pc + 1, reg := Function.update c.reg d v } else none
  | .accept, _ => none

/-- A successor computed by `next` is a successor in the sense of `Exec`. -/
theorem exec_of_next (h : next B v i c = some c') : Exec B i c c' := by
  -- For each instruction, the test in `next` is the condition in `Exec`.
  cases i <;> simp only [next, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at h
  case loadc => exact exec_loadc_iff.2 ⟨h.1, h.2.symm⟩
  case add => exact exec_add_iff.2 ⟨h.1, h.2.symm⟩
  case sub => exact exec_sub_iff.2 h.symm
  case jz => exact exec_jz_iff.2 h.symm
  case jlt => exact exec_jlt_iff.2 h.symm
  case load => exact exec_load_iff.2 ⟨h.1, h.2.symm⟩
  case store => exact exec_store_iff.2 h.symm
  case guess => exact exec_guess_iff.2 ⟨v, h.1, h.2.symm⟩

/-- Every successor in the sense of `Exec` is computed by `next` for a suitable guess. -/
theorem exists_next_of_exec (hB : 0 < B) (h : Exec B i c c') :
    ∃ v < B, next B v i c = some c' := by
  -- Only `guess` uses the value; for the other instructions take 0.
  cases h with
  | loadc d w _ hw => exact ⟨0, hB, by simp [next, hw]⟩
  | add d a b _ hw => exact ⟨0, hB, by simp [next, hw]⟩
  | sub d a b => exact ⟨0, hB, rfl⟩
  | jzT r t _ hr => exact ⟨0, hB, by simp [next, hr]⟩
  | jzF r t _ hr => exact ⟨0, hB, by simp [next, hr]⟩
  | jltT a b t _ hr => exact ⟨0, hB, by simp [next, hr]⟩
  | jltF a b t _ hr => exact ⟨0, hB, by simp [next, hr]⟩
  | load d a _ hw => exact ⟨0, hB, by simp [next, hw]⟩
  | store a s => exact ⟨0, hB, rfl⟩
  -- The guessed value itself.
  | guess d v _ hv => exact ⟨v, hv, by simp [next, hv]⟩

/-- For an instruction other than `guess`, the value of the guess does not matter. -/
theorem next_congr (hi : ∀ d, i ≠ .guess d) (v v' : ℕ) : next B v i c = next B v' i c := by
  -- Only the case `guess` of `next` mentions the value.
  cases i with
  | guess d => exact absurd rfl (hi d)
  | _ => rfl

/-! ### The run function -/

/-- Run `P` from `c` for at most `T` steps, with entry `j` of `g` as the guess of step `j`. The
result is the configuration at `accept`, or `none` if `accept` is not reached. -/
def run (P : Program R) (B : ℕ) : ℕ → (ℕ → ℕ) → Config R → Option (Config R)
  -- No time is left: the program must be at `accept`.
  | 0, _, c => if P[c.pc]? = some .accept then some c else none
  -- Otherwise stop at `accept`, or execute one instruction and continue with the other guesses.
  | T + 1, g, c =>
    if P[c.pc]? = some .accept then some c
    else P[c.pc]?.bind fun i ↦ (next B (g 0) i c).bind (run P B T fun j ↦ g (j + 1))

/-- At `accept`, the run stops. -/
theorem run_of_accept (h : P[c.pc]? = some .accept) (T : ℕ) (g : ℕ → ℕ) :
    run P B T g c = some c := by
  -- Both cases of the definition test for `accept` first.
  cases T <;> simp [run, h]

/-- A step with the first guess, followed by a run with the other guesses, is a run. -/
theorem run_succ {T : ℕ} {g : ℕ → ℕ} (hi : P[c.pc]? = some i)
    (hn : next B (g 0) i c = some c') :
    run P B (T + 1) g c = run P B T (fun j ↦ g (j + 1)) c' := by
  -- The instruction is not `accept`, which has no successor.
  have hne : i ≠ .accept := by
    rintro rfl
    simp [next] at hn
  -- So the definition takes the second branch.
  simp [run, hi, hne, hn]

/-- **Soundness**: a successful run ends at `accept`, and it is a run in the sense of `Steps`. -/
theorem steps_of_run {T : ℕ} {g : ℕ → ℕ} {d : Config R} (h : run P B T g c = some d) :
    Steps P B T c d ∧ P[d.pc]? = some .accept := by
  -- Induct on the time.
  induction T generalizing c g with
  | zero =>
    -- Without time, the program is at `accept` already.
    simp only [run, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨ha, rfl⟩ := h
    exact ⟨.refl _ _, ha⟩
  | succ T ih =>
    by_cases ha : P[c.pc]? = some .accept
    · -- At `accept` the run is empty.
      rw [run_of_accept ha, Option.some.injEq] at h
      subst h
      exact ⟨.refl _ _, ha⟩
    · -- Otherwise there are an instruction and its successor.
      simp only [run, ha, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨i, hi, c', hn, h⟩ := h
      -- The rest of the run is given by the induction hypothesis.
      exact ⟨.step ⟨i, hi, exec_of_next hn⟩ (ih h).1, (ih h).2⟩

/-- **Completeness**: an accepting run is computed by `run` for suitable guesses. -/
theorem exists_run_of_steps (hB : 0 < B) {T : ℕ} {d : Config R} (h : Steps P B T c d)
    (ha : P[d.pc]? = some .accept) : ∃ g : ℕ → ℕ, (∀ j, g j < B) ∧ run P B T g c = some d := by
  -- Induct on the run.
  induction h with
  -- For the empty run, no guess is used.
  | refl T c => exact ⟨fun _ ↦ 0, fun _ ↦ hB, run_of_accept ha T _⟩
  | step hs _ ih =>
    -- Guesses `g` for the rest of the run, and a guess `v` for the first step.
    obtain ⟨g, hg, hr⟩ := ih ha
    obtain ⟨i, hi, he⟩ := hs
    obtain ⟨v, hv, hn⟩ := exists_next_of_exec hB he
    -- Put `v` in front of `g`.
    refine ⟨fun j ↦ j.casesOn v g, fun j ↦ ?_, ?_⟩
    -- All guesses are below the bound.
    · cases j with
      | zero => exact hv
      | succ j => exact hg j
    -- The run starts with the first step.
    · rw [run_succ hi hn]
      exact hr

/-- **Nondeterminism by certificates**: a program accepts iff its run succeeds for some sequence of
guesses below the bound. Arora and Barak (2009), proof of Theorem 2.6.

Deviation: there the machines are Turing machines with two choices in each step. -/
theorem accepts_iff_run (hB : 0 < B) {T : ℕ} :
    Accepts P c T B ↔ ∃ g : ℕ → ℕ, (∀ j, g j < B) ∧ (run P B T g c).isSome := by
  constructor
  · -- An accepting run is computed for suitable guesses.
    rintro ⟨d, hd, ha⟩
    obtain ⟨g, hg, hr⟩ := exists_run_of_steps hB hd ha
    exact ⟨g, hg, by simp [hr]⟩
  · -- A successful run is an accepting run.
    rintro ⟨g, -, hr⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hr
    exact ⟨d, steps_of_run hd⟩

/-! ### Deterministic programs -/

/-- The run of a deterministic program does not depend on the guesses. -/
theorem Program.IsDeterministic.run_congr (hP : P.IsDeterministic) (T : ℕ) (g g' : ℕ → ℕ)
    (c : Config R) : run P B T g c = run P B T g' c := by
  -- Induct on the time.
  induction T generalizing c g g' with
  -- Without time, the guesses do not occur.
  | zero => rfl
  | succ T ih =>
    simp only [run]
    -- Compare the two runs after the test for `accept` and for the end of the program.
    split
    · rfl
    · refine Option.bind_congr fun i hi ↦ ?_
      -- The instruction occurs in the program, so it is not a guess.
      have hne : ∀ d, i ≠ .guess d := fun d e ↦ hP d (e ▸ List.mem_of_getElem? hi)
      -- The first steps agree, and so do the remaining runs.
      rw [next_congr hne (g 0) (g' 0)]
      exact Option.bind_congr fun c' _ ↦ ih _ _ c'

/-- A deterministic program accepts iff its run succeeds, here with all guesses 0. -/
theorem Program.IsDeterministic.accepts_iff_run (hP : P.IsDeterministic) (hB : 0 < B) {T : ℕ} :
    Accepts P c T B ↔ (run P B T (fun _ ↦ 0) c).isSome := by
  rw [RAM.accepts_iff_run hB]
  constructor
  · -- Replace the guesses by 0.
    rintro ⟨g, -, hr⟩
    rwa [hP.run_congr T _ g]
  · -- The guesses 0 are below the bound.
    exact fun hr ↦ ⟨fun _ ↦ 0, fun _ ↦ hB, hr⟩

end RAM

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.List.GetD
public import Mathlib.Logic.Function.Basic

/-!
# Random access machines

The random access machine (RAM) with addition and subtraction, as in Cook and Reckhow (1973),
Section 1, extended by an instruction that guesses a number, as in Grandjean and Olive (2004),
Section 1.2.

## Main definitions

* `RAM.Instr`, `RAM.Program`: instructions and programs.
* `RAM.Config`, `RAM.Exec`, `RAM.Step`, `RAM.Steps`: configurations, the effect of an instruction,
  one step of a program, and runs of bounded length.
* `RAM.Accepts P c T B`: the program `P` accepts from `c` within `T` steps with values below `B`.
* `RAM.Config.init R w`: the initial configuration for the input `w`, a list of numbers.
* `RAM.Program.IsDeterministic`: the program does not guess.

## Main results

* `RAM.Steps.trans`, `RAM.Steps.mono_time`, `RAM.Steps.mono_bound`, `RAM.Accepts.mono`: runs
  compose, and stay runs when the time bound or the value bound grows.
* `RAM.Steps.bounded`: all registers and cells stay below the value bound.
* `RAM.Program.IsDeterministic.step_unique`: without guesses, the successor is unique.

## Conventions

* Programs `P`; instructions `i`; configurations `c`, `d`; numbers of registers `R`; registers
  `d`, `a`, `b`, `r`, `s`; time bounds `T`, `t`; value bounds `B`; input words `w`.
* Time is the number of steps (uniform cost). `Steps P B t c c'` means *at most* `t` steps.

## Implementation notes

* A machine has finitely many registers, which instructions address directly, and a main memory
  `ℕ → ℕ`, which only `load` and `store` access. Cook and Reckhow (1973) have one infinite sequence
  of registers with direct and indirect addressing.
* Runs carry a bound `B` on the values: an instruction that would produce a value `≥ B` cannot be
  executed. The bound says from which numbers `guess` chooses, and it excludes that numbers with
  many digits are handled at unit cost. It is part of the run, not of the program, so that a
  complexity class can choose it.
* A run that leaves the program, or reaches an instruction that cannot be executed, is stuck and
  does not accept. There is no instruction for rejection.

## References

* S. A. Cook, R. A. Reckhow, *Time bounded random access machines*, Journal of Computer and System
  Sciences 7 (1973), 354–375.
* E. Grandjean, F. Olive, *Graph properties checkable in linear time in the number of vertices*,
  Journal of Computer and System Sciences 68 (2004), 546–597.
-/

@[expose] public section

namespace RAM

/-! ### Programs and configurations -/

/-- The instructions of a RAM with `R` registers and a main memory `mem`. Cook and Reckhow (1973),
Table I; `guess` and `accept` are the instructions 9 and 10 in Grandjean and Olive (2004),
Section 1.2.

Deviation from Cook and Reckhow: the values are natural numbers and not integers, so that `sub` is
truncated; the tests are `r = 0` and `a < b` instead of `r > 0`; the input is in the main memory at
the start, so that there are no instructions to read and to print. -/
inductive Instr (R : ℕ) : Type
  /-- `d := v`. -/
  | loadc (d : Fin R) (v : ℕ)
  /-- `d := a + b`. -/
  | add (d a b : Fin R)
  /-- `d := a - b`, truncated at 0. -/
  | sub (d a b : Fin R)
  /-- If `r = 0`, go to line `t`. -/
  | jz (r : Fin R) (t : ℕ)
  /-- If `a < b`, go to line `t`. -/
  | jlt (a b : Fin R) (t : ℕ)
  /-- `d := mem[a]`. -/
  | load (d a : Fin R)
  /-- `mem[a] := s`. -/
  | store (a s : Fin R)
  /-- `d :=` any value below the value bound. -/
  | guess (d : Fin R)
  /-- Accept. -/
  | accept
  deriving DecidableEq

/-- A program: a list of instructions. The program counter is an index into the list. -/
abbrev Program (R : ℕ) := List (Instr R)

/-- A configuration of a RAM. -/
structure Config (R : ℕ) where
  /-- The program counter. -/
  pc : ℕ
  /-- The contents of the registers. -/
  reg : Fin R → ℕ
  /-- The contents of the main memory. -/
  mem : ℕ → ℕ

/-- The initial configuration for the input `w`: register 0 holds the length of `w`, cell `a` of
the main memory holds entry `a` of `w`, and all other registers and cells hold 0. -/
def Config.init (R : ℕ) (w : List ℕ) : Config R where
  pc := 0
  reg r := if r.val = 0 then w.length else 0
  mem a := w.getD a 0

/-! ### Runs -/

variable {R : ℕ}

/-- `Exec B i c c'`: the instruction `i` leads from `c` to `c'`, with a value below the bound `B`.
For `sub` and `store` no bound has to be checked, see `Exec.bounded`. -/
inductive Exec (B : ℕ) : Instr R → Config R → Config R → Prop
  /-- `d := v`. -/
  | loadc (d : Fin R) (v : ℕ) (c : Config R) (h : v < B) :
      Exec B (.loadc d v) c { c with pc := c.pc + 1, reg := Function.update c.reg d v }
  /-- `d := a + b`. -/
  | add (d a b : Fin R) (c : Config R) (h : c.reg a + c.reg b < B) :
      Exec B (.add d a b) c
        { c with pc := c.pc + 1, reg := Function.update c.reg d (c.reg a + c.reg b) }
  /-- `d := a - b`. -/
  | sub (d a b : Fin R) (c : Config R) :
      Exec B (.sub d a b) c
        { c with pc := c.pc + 1, reg := Function.update c.reg d (c.reg a - c.reg b) }
  /-- The test `r = 0` succeeds. -/
  | jzT (r : Fin R) (t : ℕ) (c : Config R) (h : c.reg r = 0) :
      Exec B (.jz r t) c { c with pc := t }
  /-- The test `r = 0` fails. -/
  | jzF (r : Fin R) (t : ℕ) (c : Config R) (h : c.reg r ≠ 0) :
      Exec B (.jz r t) c { c with pc := c.pc + 1 }
  /-- The test `a < b` succeeds. -/
  | jltT (a b : Fin R) (t : ℕ) (c : Config R) (h : c.reg a < c.reg b) :
      Exec B (.jlt a b t) c { c with pc := t }
  /-- The test `a < b` fails. -/
  | jltF (a b : Fin R) (t : ℕ) (c : Config R) (h : ¬ c.reg a < c.reg b) :
      Exec B (.jlt a b t) c { c with pc := c.pc + 1 }
  /-- `d := mem[a]`. -/
  | load (d a : Fin R) (c : Config R) (h : c.mem (c.reg a) < B) :
      Exec B (.load d a) c
        { c with pc := c.pc + 1, reg := Function.update c.reg d (c.mem (c.reg a)) }
  /-- `mem[a] := s`. -/
  | store (a s : Fin R) (c : Config R) :
      Exec B (.store a s) c
        { c with pc := c.pc + 1, mem := Function.update c.mem (c.reg a) (c.reg s) }
  /-- `d := v` for any `v` below the bound. -/
  | guess (d : Fin R) (v : ℕ) (c : Config R) (h : v < B) :
      Exec B (.guess d) c { c with pc := c.pc + 1, reg := Function.update c.reg d v }

/-- One step of the program `P`: the instruction at the program counter is executed. -/
def Step (P : Program R) (B : ℕ) (c c' : Config R) : Prop :=
  ∃ i, P[c.pc]? = some i ∧ Exec B i c c'

/-- `Steps P B t c c'`: `P` leads from `c` to `c'` in at most `t` steps, with values below `B`. -/
inductive Steps (P : Program R) (B : ℕ) : ℕ → Config R → Config R → Prop
  /-- The empty run. -/
  | refl (t : ℕ) (c : Config R) : Steps P B t c c
  /-- A step, followed by a run. -/
  | step {t : ℕ} {c c' c'' : Config R} :
      Step P B c c' → Steps P B t c' c'' → Steps P B (t + 1) c c''

/-- `P` accepts from `c` within `T` steps and with values below `B`: some run reaches the
instruction `accept`. -/
def Accepts (P : Program R) (c : Config R) (T B : ℕ) : Prop :=
  ∃ d, Steps P B T c d ∧ P[d.pc]? = some .accept

variable {B B' : ℕ} {c c' c'' : Config R} {P : Program R}

/-! ### Inversion of `Exec` -/

/-- The successors under `loadc`. -/
theorem exec_loadc_iff {d : Fin R} {v : ℕ} :
    Exec B (.loadc d v) c c' ↔
      v < B ∧ c' = { c with pc := c.pc + 1, reg := Function.update c.reg d v } :=
  -- Only the constructor `loadc` applies.
  ⟨fun h ↦ by cases h with | loadc _ _ _ h => exact ⟨h, rfl⟩, fun ⟨h, e⟩ ↦ e ▸ .loadc d v c h⟩

/-- The successors under `add`. -/
theorem exec_add_iff {d a b : Fin R} :
    Exec B (.add d a b) c c' ↔ c.reg a + c.reg b < B ∧
      c' = { c with pc := c.pc + 1, reg := Function.update c.reg d (c.reg a + c.reg b) } :=
  -- Only the constructor `add` applies.
  ⟨fun h ↦ by cases h with | add _ _ _ _ h => exact ⟨h, rfl⟩, fun ⟨h, e⟩ ↦ e ▸ .add d a b c h⟩

/-- The successors under `sub`. -/
theorem exec_sub_iff {d a b : Fin R} :
    Exec B (.sub d a b) c c' ↔
      c' = { c with pc := c.pc + 1, reg := Function.update c.reg d (c.reg a - c.reg b) } :=
  -- Only the constructor `sub` applies.
  ⟨fun h ↦ by cases h; rfl, fun e ↦ e ▸ .sub d a b c⟩

/-- The successors under `jz`. -/
theorem exec_jz_iff {r : Fin R} {t : ℕ} :
    Exec B (.jz r t) c c' ↔ c' = { c with pc := if c.reg r = 0 then t else c.pc + 1 } := by
  constructor
  · -- From left to right: the two constructors are the two outcomes of the test.
    intro h
    cases h with
    -- The test succeeds.
    | jzT _ _ _ h => simp [h]
    -- The test fails.
    | jzF _ _ _ h => simp [h]
  · -- From right to left: choose the constructor by the outcome of the test.
    rintro rfl
    by_cases h : c.reg r = 0
    -- The test succeeds.
    · simpa [h] using Exec.jzT (B := B) r t c h
    -- The test fails.
    · simpa [h] using Exec.jzF (B := B) r t c h

/-- The successors under `jlt`. -/
theorem exec_jlt_iff {a b : Fin R} {t : ℕ} :
    Exec B (.jlt a b t) c c' ↔
      c' = { c with pc := if c.reg a < c.reg b then t else c.pc + 1 } := by
  constructor
  · -- From left to right: the two constructors are the two outcomes of the test.
    intro h
    cases h with
    -- The test succeeds.
    | jltT _ _ _ _ h => simp [h]
    -- The test fails.
    | jltF _ _ _ _ h => simp only [h, ite_false]
  · -- From right to left: choose the constructor by the outcome of the test.
    rintro rfl
    by_cases h : c.reg a < c.reg b
    -- The test succeeds.
    · simpa only [h, ite_true] using Exec.jltT (B := B) a b t c h
    -- The test fails.
    · simpa only [h, ite_false] using Exec.jltF (B := B) a b t c h

/-- The successors under `load`. -/
theorem exec_load_iff {d a : Fin R} :
    Exec B (.load d a) c c' ↔ c.mem (c.reg a) < B ∧
      c' = { c with pc := c.pc + 1, reg := Function.update c.reg d (c.mem (c.reg a)) } :=
  -- Only the constructor `load` applies.
  ⟨fun h ↦ by cases h with | load _ _ _ h => exact ⟨h, rfl⟩, fun ⟨h, e⟩ ↦ e ▸ .load d a c h⟩

/-- The successors under `store`. -/
theorem exec_store_iff {a s : Fin R} :
    Exec B (.store a s) c c' ↔
      c' = { c with pc := c.pc + 1, mem := Function.update c.mem (c.reg a) (c.reg s) } :=
  -- Only the constructor `store` applies.
  ⟨fun h ↦ by cases h; rfl, fun e ↦ e ▸ .store a s c⟩

/-- The successors under `guess`: one for each value below the bound. -/
theorem exec_guess_iff {d : Fin R} :
    Exec B (.guess d) c c' ↔
      ∃ v < B, c' = { c with pc := c.pc + 1, reg := Function.update c.reg d v } :=
  -- Only the constructor `guess` applies, with the guessed value as argument.
  ⟨fun h ↦ by cases h with | guess _ v _ h => exact ⟨v, h, rfl⟩,
    fun ⟨v, h, e⟩ ↦ e ▸ .guess d v c h⟩

/-- `accept` has no successor. -/
theorem not_exec_accept : ¬ Exec B .accept c c' :=
  -- No constructor of `Exec` is about `accept`.
  nofun

/-- If the instruction at the program counter is `i`, a step is an execution of `i`. -/
theorem step_iff_of_getElem? {i : Instr R} (hi : P[c.pc]? = some i) :
    Step P B c c' ↔ Exec B i c c' := by
  -- The instruction in the definition of `Step` is determined by the program counter.
  simp [Step, hi]

/-! ### Monotonicity and composition of runs -/

/-- An instruction that can be executed below `B` can be executed below any larger bound. -/
theorem Exec.mono_bound {i : Instr R} (hB : B ≤ B') (h : Exec B i c c') : Exec B' i c c' := by
  -- The same constructor applies; four of them have a condition on the bound, which gets weaker.
  cases h with
  | loadc d v _ h => exact .loadc d v c (h.trans_le hB)
  | add d a b _ h => exact .add d a b c (h.trans_le hB)
  | sub d a b => exact .sub d a b c
  | jzT r t _ h => exact .jzT r t c h
  | jzF r t _ h => exact .jzF r t c h
  | jltT a b t _ h => exact .jltT a b t c h
  | jltF a b t _ h => exact .jltF a b t c h
  | load d a _ h => exact .load d a c (h.trans_le hB)
  | store a s => exact .store a s c
  | guess d v _ h => exact .guess d v c (h.trans_le hB)

/-- A step below `B` is a step below any larger bound. -/
theorem Step.mono_bound (hB : B ≤ B') (h : Step P B c c') : Step P B' c c' :=
  -- The same instruction is executed.
  let ⟨i, hi, he⟩ := h
  ⟨i, hi, he.mono_bound hB⟩

/-- A run within time `t` is a run within any larger time. -/
theorem Steps.mono_time {t t' : ℕ} (ht : t ≤ t') (h : Steps P B t c c') : Steps P B t' c c' := by
  -- Induct on the run.
  induction h generalizing t' with
  -- The empty run fits into any time.
  | refl t c => exact .refl t' c
  -- A step and a run:
  | step hs _ ih =>
    -- `t'` is positive, so one unit is left for the first step.
    obtain ⟨u, rfl⟩ : ∃ u, t' = u + 1 := ⟨t' - 1, by omega⟩
    -- The rest of the run fits into the remaining time by the induction hypothesis.
    exact .step hs (ih (by omega))

/-- A run below the value bound `B` is a run below any larger bound. -/
theorem Steps.mono_bound {t : ℕ} (hB : B ≤ B') (h : Steps P B t c c') : Steps P B' t c c' := by
  -- Induct on the run; each step stays a step.
  induction h with
  | refl t c => exact .refl t c
  | step hs _ ih => exact .step (hs.mono_bound hB) ih

/-- Runs compose, and their times add up. -/
theorem Steps.trans {t t' : ℕ} (h : Steps P B t c c') (h' : Steps P B t' c' c'') :
    Steps P B (t + t') c c'' := by
  -- Induct on the first run.
  induction h with
  -- If it is empty, only the second run is left.
  | refl t c => exact h'.mono_time (by omega)
  -- Otherwise its first step stays in front.
  | @step t _ _ _ hs _ ih =>
    -- Write the time as a successor.
    rw [show t + 1 + t' = t + t' + 1 by omega]
    exact .step hs (ih h')

/-- A single step is a run of time 1. -/
theorem Step.steps (h : Step P B c c') : Steps P B 1 c c' :=
  -- The step is followed by the empty run.
  .step h (.refl 0 c')

/-- Acceptance is monotone in the time bound and in the value bound. -/
theorem Accepts.mono {T T' : ℕ} (hT : T ≤ T') (hB : B ≤ B') (h : Accepts P c T B) :
    Accepts P c T' B' :=
  -- The same run accepts.
  let ⟨d, hd, ha⟩ := h
  ⟨d, (hd.mono_time hT).mono_bound hB, ha⟩

/-! ### All values stay below the bound -/

/-- All registers and all cells of the main memory hold values below `B`. -/
def Config.Bounded (B : ℕ) (c : Config R) : Prop := (∀ r, c.reg r < B) ∧ ∀ a, c.mem a < B

/-- If all values of a function are below `B`, they stay below `B` after an update by a value
below `B`. -/
theorem update_lt {α : Type*} [DecidableEq α] {f : α → ℕ} (hf : ∀ a, f a < B) {v : ℕ}
    (hv : v < B) (a b : α) : Function.update f a v b < B := by
  -- The value at `b` is `v` or `f b`.
  rw [Function.update_apply]
  split
  -- The updated argument.
  · exact hv
  -- Any other argument.
  · exact hf b

/-- Every instruction preserves boundedness, including `sub` and `store`, for which `Exec` has no
condition on the bound. -/
theorem Exec.bounded {i : Instr R} (h : Exec B i c c') (hc : c.Bounded B) : c'.Bounded B := by
  -- Split the assumption into registers and memory.
  obtain ⟨hr, hm⟩ := hc
  cases h with
  -- For these instructions the new value is below the bound by the condition in `Exec`.
  | loadc _ _ _ h => exact ⟨update_lt hr h _, hm⟩
  | add _ _ _ _ h => exact ⟨update_lt hr h _, hm⟩
  | load _ _ _ h => exact ⟨update_lt hr h _, hm⟩
  | guess _ _ _ h => exact ⟨update_lt hr h _, hm⟩
  -- A truncated difference is at most the minuend.
  | sub _ a _ => exact ⟨update_lt hr ((Nat.sub_le _ _).trans_lt (hr a)) _, hm⟩
  -- Jumps change neither registers nor memory.
  | jzT => exact ⟨hr, hm⟩
  | jzF => exact ⟨hr, hm⟩
  | jltT => exact ⟨hr, hm⟩
  | jltF => exact ⟨hr, hm⟩
  -- The stored value comes from a register.
  | store _ s => exact ⟨hr, update_lt hm (hr s) _⟩

/-- All values stay below the bound during a run. So every address that a run uses is below the
bound as well. -/
theorem Steps.bounded {t : ℕ} (h : Steps P B t c c') (hc : c.Bounded B) : c'.Bounded B := by
  -- Induct on the run; each step executes an instruction, which preserves boundedness.
  induction h with
  | refl => exact hc
  | step hs _ ih =>
    obtain ⟨i, _, he⟩ := hs
    exact ih (he.bounded hc)

/-- The initial configuration is bounded by `B` if the length and the entries of the input are
below `B`. -/
theorem Config.bounded_init {w : List ℕ} (hl : w.length < B) (hw : ∀ x ∈ w, x < B) :
    (Config.init R w).Bounded B := by
  constructor
  · -- A register holds the length of the input or 0.
    intro r
    simp only [Config.init]
    split <;> omega
  · -- A cell holds an entry of the input or 0.
    intro a
    simp only [Config.init, List.getD_eq_getElem?_getD]
    rcases h : w[a]? with _ | x
    -- Behind the input.
    · simp only [Option.getD_none]
      omega
    -- In the input.
    · exact hw x (List.mem_of_getElem? h)

/-! ### Deterministic programs -/

/-- The program is deterministic: it does not guess. The RAMs of Cook and Reckhow (1973) are
deterministic, since the instructions in their Table I contain no guess. -/
def Program.IsDeterministic (P : Program R) : Prop := ∀ d, Instr.guess d ∉ P

/-- It is decidable whether a program is deterministic. -/
instance (P : Program R) : Decidable P.IsDeterministic :=
  -- There are finitely many registers `d`.
  inferInstanceAs (Decidable (∀ d, Instr.guess d ∉ P))

/-- An instruction other than `guess` has at most one successor. -/
theorem Exec.unique {i : Instr R} (hi : ∀ d, i ≠ .guess d) (h : Exec B i c c')
    (h' : Exec B i c c'') : c' = c'' := by
  -- In each case both successors are described by the same equation.
  cases i with
  | loadc => exact (exec_loadc_iff.1 h).2.trans (exec_loadc_iff.1 h').2.symm
  | add => exact (exec_add_iff.1 h).2.trans (exec_add_iff.1 h').2.symm
  | sub => exact (exec_sub_iff.1 h).trans (exec_sub_iff.1 h').symm
  | jz => exact (exec_jz_iff.1 h).trans (exec_jz_iff.1 h').symm
  | jlt => exact (exec_jlt_iff.1 h).trans (exec_jlt_iff.1 h').symm
  | load => exact (exec_load_iff.1 h).2.trans (exec_load_iff.1 h').2.symm
  | store => exact (exec_store_iff.1 h).trans (exec_store_iff.1 h').symm
  -- `guess` is excluded.
  | guess d => exact absurd rfl (hi d)
  -- `accept` has no successor.
  | accept => exact absurd h not_exec_accept

/-- In a deterministic program every configuration has at most one successor. -/
theorem Program.IsDeterministic.step_unique (hP : P.IsDeterministic) (h : Step P B c c')
    (h' : Step P B c c'') : c' = c'' := by
  -- Both steps execute the instruction at the program counter.
  obtain ⟨i, hi, he⟩ := h
  rw [step_iff_of_getElem? hi] at h'
  -- It occurs in the program, so it is not a guess.
  exact he.unique (fun d e ↦ hP d (e ▸ List.mem_of_getElem? hi)) h'

end RAM

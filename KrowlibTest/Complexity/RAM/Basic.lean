/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Complexity.RAM.Run
public import Krowlib.Complexity.RAM.TimeClasses

/-! # Tests for random access machines

* A deterministic program that adds up its input, with exact time and value bounds.
* A nondeterministic program that finds a bit 1 in constant time, and its membership in `RAM.NTIME`.
-/

@[expose] public section

namespace RAM.Examples

/-! ## A deterministic program -/

/-- Add up the entries of the input. Register 0 holds the length `n`, register 1 the index `i`,
register 2 the sum, and register 3 is auxiliary. -/
def sumProgram : Program 4 :=
  [.jlt 1 0 2,    -- 0: if `i < n`, enter the loop body
   .accept,       -- 1: otherwise accept
   .load 3 1,     -- 2: load entry `i`
   .add 2 2 3,    -- 3: add it to the sum
   .loadc 3 1,    -- 4: the constant 1
   .add 1 1 3,    -- 5: increase `i`
   .loadc 3 0,    -- 6: the constant 0
   .jz 3 0]       -- 7: jump back to the loop test

/-- The program does not guess. -/
theorem sumProgram_isDeterministic : sumProgram.IsDeterministic := by
  -- Check the instructions.
  decide

/-- `3 + 1 + 4 = 8`, computed in `3 * 7 + 1 = 22` steps with values below 9. -/
example : (run sumProgram 9 22 (fun _ ↦ 0) (.init 4 [3, 1, 4])).map (·.reg 2) = some 8 := by
  -- Run the program.
  decide

/-- The time bound is exact: 21 steps do not suffice. -/
example : ¬ Accepts sumProgram (.init 4 [3, 1, 4]) 21 9 := by
  -- For a deterministic program, acceptance is decided by running it.
  rw [sumProgram_isDeterministic.accepts_iff_run (by decide)]
  decide

/-- The value bound is exact: the sum 8 is not below 8. -/
example : ¬ Accepts sumProgram (.init 4 [3, 1, 4]) 22 8 := by
  -- For a deterministic program, acceptance is decided by running it.
  rw [sumProgram_isDeterministic.accepts_iff_run (by decide)]
  decide

/-- With both bounds the program accepts. -/
example : Accepts sumProgram (.init 4 [3, 1, 4]) 22 9 := by
  -- For a deterministic program, acceptance is decided by running it.
  rw [sumProgram_isDeterministic.accepts_iff_run (by decide)]
  decide

/-! ## A nondeterministic program -/

/-- Guess an address and test that its cell does not hold 0. -/
def someTrueProgram : Program 3 :=
  [.guess 1,      -- 0: guess an address
   .load 2 1,     -- 1: load its cell
   .jz 2 4,       -- 2: if it holds 0, leave the program, so that the run is stuck
   .accept]       -- 3: otherwise accept

/-- The program guesses. -/
example : ¬ someTrueProgram.IsDeterministic := by
  -- Check the instructions.
  decide

/-- On `001`, the guess 2 leads to acceptance. -/
example : (run someTrueProgram 5 3 (fun _ ↦ 2) (.ofWord 3 [false, false, true])).isSome := by
  -- Run the program.
  decide

/-- On the same word, the guess 0 does not. -/
example : (run someTrueProgram 5 3 (fun _ ↦ 0) (.ofWord 3 [false, false, true])).isNone := by
  -- Run the program.
  decide

/-- The words that contain the bit `true`. -/
def someTrue : Language Bool := {w | true ∈ w}

/-- The language is accepted in constant time: a nondeterministic machine with random access need
not read its input. -/
theorem someTrue_mem_NTIME : someTrue ∈ NTIME fun _ ↦ 0 := by
  refine ⟨3, someTrueProgram, 3, fun w ↦ ⟨fun hw ↦ ?_, fun T B h ↦ ?_⟩⟩
  · -- Let `a` be a position of the bit `true`.
    obtain ⟨a, ha, hwa⟩ := List.mem_iff_getElem.1 hw
    have hB : a < valueBound (fun _ ↦ 0) 3 w.length := by
      simp only [valueBound]
      omega
    -- Its cell holds 1.
    have hmem : (Config.ofWord 3 w).mem a = 1 := by
      simp [Config.ofWord, Config.init, ha, hwa]
    -- Guess `a`, load its cell, and pass the test.
    refine ⟨_, .step ⟨_, rfl, .guess 1 a _ hB⟩ (.step ⟨_, rfl, .load 2 1 _ ?_⟩
      (.step ⟨_, rfl, .jzF 2 4 _ ?_⟩ (.refl _ _))), rfl⟩
    -- The loaded value 1 is below the bound.
    · simp [hmem, valueBound]
    -- It is not 0.
    · simp [hmem]
  · -- Conversely, follow an accepting run. It is not empty, and its first step guesses `v`.
    obtain ⟨d, hd, hacc⟩ := h
    rcases hd with _ | ⟨⟨i, hi, he⟩, hd⟩
    · simp [someTrueProgram, Config.ofWord, Config.init] at hacc
    obtain rfl : Instr.guess 1 = i := Option.some.inj hi
    obtain ⟨v, -, rfl⟩ := exec_guess_iff.1 he
    -- The second step loads cell `v`.
    rcases hd with _ | ⟨⟨i, hi, he⟩, hd⟩
    · simp [someTrueProgram, Config.ofWord, Config.init] at hacc
    obtain rfl : Instr.load 2 1 = i := Option.some.inj hi
    obtain ⟨-, rfl⟩ := exec_load_iff.1 he
    -- The third step tests its content.
    rcases hd with _ | ⟨⟨i, hi, he⟩, hd⟩
    · simp [someTrueProgram, Config.ofWord, Config.init] at hacc
    obtain rfl : Instr.jz 2 4 = i := Option.some.inj hi
    rw [exec_jz_iff] at he
    subst he
    by_cases h₀ : (Config.ofWord 3 w).mem v = 0
    · -- If it is 0, the run is stuck behind the program.
      rcases hd with _ | ⟨⟨i, hi, -⟩, -⟩
      · simp [someTrueProgram, h₀] at hacc
      · simp [someTrueProgram, h₀] at hi
    · -- Otherwise position `v` exists and holds the bit `true`.
      simp only [Config.ofWord, Config.init, List.getD_eq_getElem?_getD, List.getElem?_map] at h₀
      rcases hv : w[v]? with _ | b
      · simp [hv] at h₀
      · cases b
        · simp [hv] at h₀
        · exact List.mem_of_getElem? hv

end RAM.Examples

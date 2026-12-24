/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Complexity.LazyDiagonalization

/-! # Tests for lazy diagonalization

The assumptions of the two theorems are satisfiable: small instances with natural numbers as
inputs.
-/

@[expose] public section

namespace LazyDiagonalization.Examples

/-- The chain `0, 1` with `L = ∅`: the set `{1}` copies `L` at 0, and negates it at 1. -/
example : ({1} : Set ℕ) ≠ ∅ :=
  ne_of_chain id (s := 0) (E := 1) (by omega)
    -- Inside the chain: 0 is not in `{1}`, and 1 is not in `∅`.
    (fun n _ hn ↦ by
      obtain rfl : n = 0 := by omega
      simp)
    -- At its end: 1 is in `{1}`, and 0 is not in `∅`.
    (by simp)

/-- The class `{∅}` with the even numbers as ends of the intervals: the set of the even numbers
copies `∅` at the odd numbers and negates it at the even ones, so it is not in the class. -/
example : {n : ℕ | ∃ i, n = 2 * i} ∉ ({∅} : Set (Set ℕ)) := by
  refine notMem_of_simulates (fun _ n ↦ n) (2 * ·) (fun i j h ↦ by simpa using h) ?_
  -- The only language of the class is `∅`; the code does not matter, and the threshold is 0.
  rintro L rfl
  refine ⟨0, 0, fun n _ hn ↦ ?_, fun i _ ↦ ?_⟩
  -- A number that is not an end is not even.
  · simpa using hn
  -- An end is even.
  · simp

end LazyDiagonalization.Examples

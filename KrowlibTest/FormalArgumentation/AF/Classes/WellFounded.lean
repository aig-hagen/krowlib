/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Basic
public import Krowlib.FormalArgumentation.AF.Classes.WellFounded

/-!
# Sanity checks for well-founded frameworks

The chain `0 → 1 → 2` is well-founded, so Dung's Theorem 30 applies to it. The Nixon diamond
`0 ⇄ 1` is not. The infinite chain `⋯ → 2 → 1 → 0` is not well-founded either.

## Main definitions

* `AF.Examples.descending`: every `n + 1` attacks `n`, on all of `ℕ`.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The chain `0 → 1 → 2` is well-founded: going back along attacks, the arguments get smaller. -/
theorem chain_isWellFounded : chain.IsWellFounded := by
  rintro ⟨f, hf⟩
  -- In the chain, an attacker is smaller than the argument it attacks.
  have h : ∀ i, (f (i + 1) : ℕ) < f i := by
    intro i
    have hi := hf i
    revert hi
    generalize f (i + 1) = b
    generalize f i = a
    revert a b
    decide
  -- So `f 0 > f 1 > f 2 > f 3` would be four different elements of `Fin 3`.
  have h₀ : (f 1 : ℕ) < f 0 := h 0
  have h₁ : (f 2 : ℕ) < f 1 := h 1
  have h₂ : (f 3 : ℕ) < f 2 := h 2
  omega

/-- The Nixon diamond `0 ⇄ 1` is not well-founded: `0, 1, 0, 1, …` attack backwards forever. -/
theorem twoCycle_not_isWellFounded : ¬twoCycle.IsWellFounded := by
  -- Alternate between `0` and `1`; each attacks the other.
  refine not_not.2 ⟨fun i ↦ if i % 2 = 0 then 0 else 1, fun i ↦ ?_⟩
  -- Split by the parity of `i`.
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · -- Case `i` even: `1` attacks `0`.
    have h' : (i + 1) % 2 = 1 := by omega
    simp [h, h']
  · -- Case `i` odd: `0` attacks `1`.
    have h' : (i + 1) % 2 = 0 := by omega
    simp [h, h']

/-- All natural numbers are arguments, and each `n + 1` attacks `n`. -/
def descending : AF ℕ where
  args := univ
  att := {p | p.1 = p.2 + 1}
  -- Every natural number is an argument.
  att_subset _ _ := ⟨trivial, trivial⟩

/-- `descending` is not well-founded: `0, 1, 2, …` is an infinite sequence in which each argument
attacks its predecessor. -/
theorem descending_not_isWellFounded : ¬descending.IsWellFounded :=
  -- `n + 1` attacks `n`.
  not_not.2 ⟨id, fun _ ↦ rfl⟩

end AF.Examples

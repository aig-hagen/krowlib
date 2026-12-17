/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Complete
public import Krowlib.FormalArgumentation.AF.Semantics.Grounded
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for the grounded extension

On the chain `0 → 1 → 2` the grounded extension is `{0, 2}`; on the Nixon diamond `0 ⇄ 1` it is
empty (Dung's Example 22).
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The grounded extension of `0 → 1 → 2` is `{0, 2}`: it is a fixed point of `Γ`, and every
fixed point contains it. -/
theorem chain_isGrounded_zero_two : chain.IsGrounded {0, 2} := by
  refine ⟨chain_isComplete_zero_two.isAdmissible.isConflictFree.isComplete_iff.1
    chain_isComplete_zero_two, fun S (hS : S = chain.defended S) ↦ ?_⟩
  -- `0` is unattacked, so every fixed point contains it.
  have h0 : (0 : Fin 3) ∈ S := hS ▸ ⟨by simp, fun b hb ↦ by simp [chain_attacks_iff] at hb⟩
  -- `0` attacks `2`'s only attacker `1`, so every fixed point contains `2`.
  have h2 : (2 : Fin 3) ∈ S := hS ▸ ⟨by simp, fun b hb ↦ by
    rw [chain_attacks_iff] at hb
    obtain ⟨rfl, -⟩ := hb.resolve_left (by simp)
    exact ⟨0, h0, by simp [chain_attacks_iff]⟩⟩
  rintro x (rfl | rfl)
  exacts [h0, h2]

/-- The grounded extension of the Nixon diamond `0 ⇄ 1` is empty. Dung (1995), Example 22. -/
theorem twoCycle_isGrounded_empty : twoCycle.IsGrounded ∅ :=
  ⟨twoCycle_isComplete_empty.isAdmissible.isConflictFree.isComplete_iff.1
    twoCycle_isComplete_empty, fun _ _ ↦ empty_subset _⟩

end AF.Examples

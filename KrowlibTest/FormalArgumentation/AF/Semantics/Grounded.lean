/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Preferred
public import Krowlib.FormalArgumentation.AF.Semantics.Grounded

/-!
# Sanity checks for the grounded extension

On the chain `0 → 1 → 2` the grounded extension is `{0, 2}`; on the Nixon diamond `0 ⇄ 1` it is
empty (Dung's Example 22). On the exchange of Dung's Example 3 we check the iteration of
Example 21. On `twoCycleTail` it differs from the intersection of the preferred
extensions (Dung's Remark 26).
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The grounded extension of `0 → 1 → 2` is `{0, 2}`: `0` is unattacked, and it attacks the only
attacker `1` of `2`, so every fixed point of `Γ` contains both. -/
theorem chain_isGrounded_zero_two : chain.IsGrounded {0, 2} := by
  -- Compare with every set of arguments.
  decide

/-- The grounded extension of the Nixon diamond `0 ⇄ 1` is empty. Dung (1995), Example 22. -/
theorem twoCycle_isGrounded_empty : twoCycle.IsGrounded ∅ := by
  -- Compare with every set of arguments.
  decide

/-- In the exchange of Dung's Example 3, `Γ(∅) = {i₂}`, `Γ²(∅) = {i₁, i₂}` and `Γ³(∅) = Γ²(∅)`.
Dung (1995), Example 21. -/
theorem exchange_defended_iterate :
    Γ_{exchange} ∅ = {1} ∧ Γ_{exchange} (Γ_{exchange} ∅) = {0, 1} ∧
      Γ_{exchange} (Γ_{exchange} (Γ_{exchange} ∅)) = Γ_{exchange} (Γ_{exchange} ∅) := by
  -- `Γ(∅) = {i₂}`, `Γ({i₂}) = {i₁, i₂}` and `Γ({i₁, i₂}) = {i₁, i₂}`: compare element by element,
  -- unfolding defense.
  have h₁ : Γ_{exchange} ∅ = {1} := by
    simp only [Set.ext_iff, mem_defended]
    decide
  have h₂ : Γ_{exchange} {1} = {0, 1} := by
    simp only [Set.ext_iff, mem_defended]
    decide
  have h₃ : Γ_{exchange} {0, 1} = {0, 1} := by
    simp only [Set.ext_iff, mem_defended]
    decide
  -- Chain the three steps.
  exact ⟨h₁, by rw [h₁, h₂], by rw [h₁, h₂, h₃]⟩

/-- The grounded extension of the exchange is `{i₁, i₂}`, which is also its only preferred
extension (`AF.Examples.exchange_isPreferred_iff`). Dung (1995), Example 21. -/
theorem exchange_isGrounded : exchange.IsGrounded {0, 1} := by
  -- Compare with every set of arguments.
  decide

/-- The Nixon diamond `0 ⇄ 1`, with both `0` and `1` attacking `2` and `2 → 3`. -/
abbrev twoCycleTail : AF (Fin 4) := .ofList 4 [(0, 1), (1, 0), (0, 2), (1, 2), (2, 3)]

/-- The intersection of all preferred extensions does not coincide with the grounded extension in
general: in `twoCycleTail` the grounded extension is `∅`, but both preferred extensions `{0, 3}`
and `{1, 3}` contain `3`. Dung (1995), Remark 26.

The paper gives no example. -/
theorem twoCycleTail_isGrounded_empty_sInter_isPreferred :
    twoCycleTail.IsGrounded ∅ ∧ ⋂₀ {P | twoCycleTail.IsPreferred P} = {3} := by
  -- The grounded extension is `∅`: compare with every set of arguments.
  refine ⟨by decide, Subset.antisymm ?_ ?_⟩
  · -- "⊆": `{0, 3}` and `{1, 3}` are preferred, and only `3` is in both.
    intro a ha
    have h₁ : a ∈ ({0, 3} : Set (Fin 4)) := ha {0, 3} (by decide)
    have h₂ : a ∈ ({1, 3} : Set (Fin 4)) := ha {1, 3} (by decide)
    clear ha
    revert a
    decide
  · -- "⊇": every preferred extension contains `3`. Check every finite set.
    have h : ∀ P : Finset (Fin 4), twoCycleTail.IsPreferred P →
        (3 : Fin 4) ∈ (P : Set (Fin 4)) := by
      decide
    refine subset_sInter fun P hP ↦ ?_
    lift P to Finset (Fin 4) using P.toFinite
    simpa using h P hP

end AF.Examples

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Complete
public import Krowlib.FormalArgumentation.AF.Semantics.Preferred
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for preferred extensions

The mutual attack `0 ⇄ 1` is Dung's Nixon diamond (Example 9): `{0}` is one of its two preferred
extensions, and `∅` is complete but not preferred (Theorem 25(1), "but not vice versa"). On the
chain `0 → 1 → 2`, `{0, 2}` is preferred.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- In the Nixon diamond `0 ⇄ 1`, `{0}` is a preferred extension. Dung (1995), Example 9. -/
theorem twoCycle_isPreferred_zero : twoCycle.IsPreferred {0} := by
  refine ⟨twoCycle_isAdmissible_zero, fun T hT h0T x hx ↦ ?_⟩
  fin_cases x
  · rfl
  · -- `1 ∈ T` would conflict with `0 ∈ T`.
    exact absurd (hT.isConflictFree.not_attacks 0 (h0T rfl) 1 hx) (by simp [twoCycle_attacks_iff])

/-- In the Nixon diamond, `∅` is complete but not preferred, so not every complete extension is
preferred. Dung (1995), Theorem 25(1), second half. -/
theorem twoCycle_isComplete_empty_not_isPreferred :
    twoCycle.IsComplete ∅ ∧ ¬twoCycle.IsPreferred ∅ :=
  ⟨twoCycle_isComplete_empty,
    fun hpr ↦ hpr.le_of_ge twoCycle_isAdmissible_zero (empty_subset _) rfl⟩

/-- In `0 → 1 → 2`, `{0, 2}` is preferred: adding `1` would create a conflict with `0`. -/
theorem chain_isPreferred_zero_two : chain.IsPreferred {0, 2} := by
  refine ⟨chain_isAdmissible_zero_two, fun T hT h02 x hx ↦ ?_⟩
  fin_cases x
  · simp
  · exact absurd (hT.isConflictFree.not_attacks 0 (h02 (by simp)) 1 hx)
      (by simp [chain_attacks_iff])
  · simp

end AF.Examples

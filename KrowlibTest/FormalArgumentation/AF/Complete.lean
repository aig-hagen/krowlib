/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Admissible
public import Krowlib.FormalArgumentation.AF.Semantics.Complete
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for complete extensions

On the chain `0 → 1 → 2` the only complete extension is `{0, 2}`; on the mutual attack `0 ⇄ 1`
the empty set is complete.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- `{0, 2}` is complete in `0 → 1 → 2`: admissible, and it defends nothing else. -/
theorem chain_isComplete_zero_two : chain.IsComplete {0, 2} := by
  rw [chain_isAdmissible_zero_two.isConflictFree.isComplete_iff]
  ext x
  fin_cases x <;> simp [Defends, chain_attacks_iff]

/-- `{0}` is admissible but not complete in `0 → 1 → 2`: it defends `2` without containing it. -/
theorem chain_not_isComplete_zero : ¬chain.IsComplete {0} := by
  intro hco
  have h2 := hco.mem_of_defends 2 (by simp) (by simp [Defends, chain_attacks_iff])
  simp at h2

/-- The empty set is not complete in `0 → 1 → 2`: the unattacked `0` is defended by `∅`. -/
theorem chain_not_isComplete_empty : ¬chain.IsComplete ∅ := by
  intro hco
  have h0 := hco.mem_of_defends 0 (by simp) (by simp [Defends, chain_attacks_iff])
  simp at h0

/-- In the mutual attack `0 ⇄ 1`, the empty set is complete: it defends no argument. -/
theorem twoCycle_isComplete_empty : twoCycle.IsComplete ∅ := by
  rw [IsConflictFree.isComplete_iff ⟨empty_subset _, by simp⟩, twoCycle_defended_empty]

/-- In `lone`, `{0}` is complete. The non-argument `1` is trivially defended, but completeness only
asks for defended *arguments*; a definition without that guard would reject `{0}`. -/
theorem lone_isComplete_zero : lone.IsComplete {0} :=
  ⟨⟨⟨subset_rfl, by simp [lone, attacks_iff]⟩, fun _ _ b hb ↦ by simp [lone, attacks_iff] at hb⟩,
    fun _ ha _ ↦ ha⟩

end AF.Examples

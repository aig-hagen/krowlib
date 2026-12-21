/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Admissible
public import Krowlib.FormalArgumentation.AF.Semantics.Complete

/-!
# Sanity checks for complete extensions

On the chain `0 → 1 → 2` the only complete extension is `{0, 2}`; on the mutual attack `0 ⇄ 1`
the empty set is complete.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- `{0, 2}` is the only complete extension of `0 → 1 → 2`: the unattacked `0` is in every complete
extension and defends `2` against `1`. -/
theorem chain_isComplete_iff {E : Set (Fin 3)} : chain.IsComplete E ↔ E = {0, 2} := by
  -- `E` is a finite set, and there are only finitely many of them.
  lift E to Finset (Fin 3) using E.toFinite
  norm_cast
  -- Check every finite set.
  revert E
  decide

/-- `{0}` is admissible but not complete in `0 → 1 → 2`: it defends `2` without containing it. -/
theorem chain_not_isComplete_zero : ¬chain.IsComplete {0} := by
  -- Check the definition on the finite framework.
  decide

/-- The empty set is not complete in `0 → 1 → 2`: the unattacked `0` is defended by `∅`. -/
theorem chain_not_isComplete_empty : ¬chain.IsComplete ∅ := by
  -- Check the definition on the finite framework.
  decide

/-- In the mutual attack `0 ⇄ 1`, the empty set is complete: it defends no argument. -/
theorem twoCycle_isComplete_empty : twoCycle.IsComplete ∅ := by
  -- Check the definition on the finite framework.
  decide

/-- In `lone`, `{0}` is complete. The non-argument `1` is trivially defended, but completeness only
asks for defended *arguments*; a definition without that guard would reject `{0}`. -/
theorem lone_isComplete_zero : lone.IsComplete {0} :=
  ⟨⟨⟨subset_rfl, by simp [lone, attacks_iff]⟩, fun _ _ b hb ↦ by simp [lone, attacks_iff] at hb⟩,
    fun _ ha _ ↦ ha⟩

end AF.Examples

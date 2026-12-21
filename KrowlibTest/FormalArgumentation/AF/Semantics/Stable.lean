/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Preferred
public import Krowlib.FormalArgumentation.AF.Semantics.Stable

/-!
# Sanity checks for stable extensions

## Main definitions

* `AF.Examples.selfLoop`: a single self-attacking argument `0 → 0`, Dung's counterexample in the
  proof of Lemma 15.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- A single self-attacking argument `0 → 0`. -/
abbrev selfLoop : AF (Fin 1) := .ofList 1 [(0, 0)]

/-- In `0 → 1 → 2`, `{0, 2}` is stable: it attacks the only other argument `1`. -/
theorem chain_isStable_zero_two : chain.IsStable {0, 2} := by
  -- Check the definition on the finite framework.
  decide

/-- For a single self-attacking argument, `∅` is preferred but not stable, so not every preferred
extension is stable: no admissible set contains the argument, and `∅` does not attack it.
Dung (1995), Lemma 15, second half. -/
theorem selfLoop_isPreferred_empty_not_isStable :
    selfLoop.IsPreferred ∅ ∧ ¬selfLoop.IsStable ∅ := by
  -- Compare with every set of arguments.
  decide

/-- In `0 → 1 → 2`, `{0}` is admissible but not stable: it does not attack `2`. -/
theorem chain_not_isStable_zero : ¬chain.IsStable {0} := by
  -- Check the definition on the finite framework.
  decide

/-- A single self-attacking argument has no stable extension at all. -/
theorem selfLoop_not_isStable (E : Set (Fin 1)) : ¬selfLoop.IsStable E := by
  -- `E` is a finite set, and there are only finitely many of them.
  lift E to Finset (Fin 1) using E.toFinite
  -- Check every finite set.
  revert E
  decide

/-- In `lone`, `{0}` is stable. It does not attack the non-argument `1`, and stability only asks
for attacks on *arguments*; a definition without that guard would reject `{0}`. -/
theorem lone_isStable_zero : lone.IsStable {0} :=
  ⟨⟨subset_rfl, by simp [lone, attacks_iff]⟩, fun _ ha haE ↦ absurd ha haE⟩

end AF.Examples

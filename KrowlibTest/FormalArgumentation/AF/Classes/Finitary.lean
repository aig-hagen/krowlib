/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Classes.WellFounded
public import KrowlibTest.FormalArgumentation.AF.Semantics.SemiStable
public import KrowlibTest.FormalArgumentation.AF.Semantics.Stage
public import Krowlib.FormalArgumentation.AF.Semantics.Eager

/-!
# Sanity checks for finitary frameworks

Every AF over a finite universe is finitary, so Dung's Lemma 28 applies to it. An AF over `ℕ` in
which every other argument attacks `0` is not finitary.

## Main definitions

* `AF.Examples.infiniteStar`: every argument `n ≠ 0` of `ℕ` attacks `0`.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The chain `0 → 1 → 2` is finitary: there are only finitely many arguments at all. -/
theorem chain_isFinitary : chain.IsFinitary :=
  -- Every set of elements of `Fin 3` is finite.
  fun _ _ ↦ toFinite _

/-- All natural numbers are arguments, and every `n ≠ 0` attacks `0`. -/
def infiniteStar : AF ℕ where
  args := univ
  att := {p | p.1 ≠ 0 ∧ p.2 = 0}
  -- Every natural number is an argument.
  att_subset _ _ := ⟨trivial, trivial⟩

/-- `infiniteStar` is not finitary: `0` has infinitely many attackers. -/
theorem infiniteStar_not_isFinitary : ¬infiniteStar.IsFinitary := by
  intro hfin
  -- The attackers of `0` are all `n ≠ 0`, the complement of `{0}`, which is infinite.
  have h : {b | infiniteStar.Attacks b 0} = {0}ᶜ := by
    ext b
    simp [infiniteStar, Attacks]
  exact (finite_singleton 0).infinite_compl (h ▸ hfin 0 trivial)

/-- The infinite chain `⋯ → 2 → 1 → 0` is finitary: `n` is attacked only by `n + 1`. -/
theorem descending_isFinitary : descending.IsFinitary :=
  -- The attackers of `n` are among `{n + 1}`.
  fun n _ ↦ (finite_singleton (n + 1)).subset fun _ hb ↦ hb

/-- The infinite chain `⋯ → 2 → 1 → 0` has a semi-stable and a stage extension, and exactly one
eager extension. -/
theorem descending_exists :
    (∃ E, descending.IsSemiStable E) ∧ (∃ E, descending.IsStage E) ∧
      ∃! E, descending.IsEager E :=
  -- It is finitary.
  ⟨descending_isFinitary.exists_isSemiStable, descending_isFinitary.exists_isStage,
    descending_isFinitary.existsUnique_isEager⟩


/-- The framework `noSemiStable` of Caminada and Verheij is not finitary, since it has no
semi-stable extension. -/
theorem noSemiStable_not_isFinitary : ¬noSemiStable.IsFinitary := fun hfin ↦
  -- A finitary framework would have a semi-stable extension.
  let ⟨E, hE⟩ := hfin.exists_isSemiStable
  noSemiStable_not_isSemiStable E hE

/-- The framework `noStage` of Verheij is not finitary, since it has no stage extension. -/
theorem noStage_not_isFinitary : ¬noStage.IsFinitary := fun hfin ↦
  -- A finitary framework would have a stage extension.
  let ⟨E, hE⟩ := hfin.exists_isStage
  noStage_not_isStage E hE

end AF.Examples

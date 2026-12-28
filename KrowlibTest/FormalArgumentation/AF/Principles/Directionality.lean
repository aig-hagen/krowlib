/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Basic
public import KrowlibTest.FormalArgumentation.AF.Semantics.SemiStable
public import KrowlibTest.FormalArgumentation.AF.Semantics.Stage
public import Krowlib.FormalArgumentation.AF.Principles.Directionality
public import Krowlib.FormalArgumentation.AF.Principles.LanguageIndependence

/-!
# Sanity checks for the directionality and non-interference principles

Semi-stable, stage and eager semantics satisfy non-interference on finitary frameworks, but not on
all infinite ones. The counterexamples combine the mutual attack `0 ⇄ 1` with an unrelated infinite
framework that has no semi-stable or no stage extension.

## Main definitions

* `AF.Examples.disjSum F G`: the disjoint union of two frameworks over different universes.
-/

@[expose] public section

namespace AF.Examples

open Set

/-! ### Disjoint unions -/

variable {U V : Type*} (F : AF U) (G : AF V)

/-- The disjoint union of `F` and `G`: the arguments and attacks of both, without attacks between
`F` and `G`. -/
def disjSum : AF (U ⊕ V) where
  args := {x | (∃ a ∈ F.args, x = .inl a) ∨ ∃ b ∈ G.args, x = .inr b}
  att := {p | (∃ a b, F.Attacks a b ∧ p = (.inl a, .inl b)) ∨
    ∃ a b, G.Attacks a b ∧ p = (.inr a, .inr b)}
  att_subset := by
    -- Attacks of `F` are between arguments of `F`, and attacks of `G` between those of `G`.
    rintro _ (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · exact ⟨.inl ⟨a, (F.att_subset hab).1, rfl⟩, .inl ⟨b, (F.att_subset hab).2, rfl⟩⟩
    · exact ⟨.inr ⟨a, (G.att_subset hab).1, rfl⟩, .inr ⟨b, (G.att_subset hab).2, rfl⟩⟩

/-- The arguments of `G` are arguments of the disjoint union. -/
theorem disjSum_inr_subset_args : Sum.inr '' G.args ⊆ (disjSum F G).args := by
  rintro _ ⟨b, hb, rfl⟩
  exact .inr ⟨b, hb, rfl⟩

/-- `F` is isomorphic to the restriction of the disjoint union to the arguments of `F`. -/
theorem disjSum_isIsomorphism_inl :
    IsIsomorphism Sum.inl F (disjSum F G ↓ Sum.inl '' F.args) := by
  refine ⟨⟨fun a ha ↦ ⟨.inl ⟨a, ha, rfl⟩, a, ha, rfl⟩, Sum.inl_injective.injOn, fun _ h ↦ h.2⟩,
    fun a ha b hb ↦ ?_⟩
  -- The attacks between arguments of `F` are those of `F`.
  simp [disjSum, AF.Attacks, ha, hb]

/-- `G` is isomorphic to the restriction of the disjoint union to the arguments of `G`. -/
theorem disjSum_isIsomorphism_inr :
    IsIsomorphism Sum.inr G (disjSum F G ↓ Sum.inr '' G.args) := by
  refine ⟨⟨fun a ha ↦ ⟨.inr ⟨a, ha, rfl⟩, a, ha, rfl⟩, Sum.inr_injective.injOn, fun _ h ↦ h.2⟩,
    fun a ha b hb ↦ ?_⟩
  -- The attacks between arguments of `G` are those of `G`.
  simp [disjSum, AF.Attacks, ha, hb]

/-- The arguments of `F` are isolated in the disjoint union. -/
theorem disjSum_isolated_inl :
    (Sum.inl '' F.args)⁻_(disjSum F G) ⊆ Sum.inl '' F.args ∧
      (Sum.inl '' F.args)⁺_(disjSum F G) ⊆ Sum.inl '' F.args := by
  constructor
  · -- An attacker of an argument of `F` is an argument of `F`.
    rintro _ ⟨_, ⟨a, ha, rfl⟩, ⟨b, c, hbc, h⟩ | ⟨b, c, hbc, h⟩⟩ <;> cases h
    exact ⟨b, (F.att_subset hbc).1, rfl⟩
  · -- An argument attacked by an argument of `F` is an argument of `F`.
    rintro _ ⟨_, ⟨a, ha, rfl⟩, ⟨b, c, hbc, h⟩ | ⟨b, c, hbc, h⟩⟩ <;> cases h
    exact ⟨c, (F.att_subset hbc).2, rfl⟩

/-- The arguments of `G` are isolated in the disjoint union. -/
theorem disjSum_isolated_inr :
    (Sum.inr '' G.args)⁻_(disjSum F G) ⊆ Sum.inr '' G.args ∧
      (Sum.inr '' G.args)⁺_(disjSum F G) ⊆ Sum.inr '' G.args := by
  constructor
  · -- An attacker of an argument of `G` is an argument of `G`.
    rintro _ ⟨_, ⟨a, ha, rfl⟩, ⟨b, c, hbc, h⟩ | ⟨b, c, hbc, h⟩⟩ <;> cases h
    exact ⟨b, (G.att_subset hbc).1, rfl⟩
  · -- An argument attacked by an argument of `G` is an argument of `G`.
    rintro _ ⟨_, ⟨a, ha, rfl⟩, ⟨b, c, hbc, h⟩ | ⟨b, c, hbc, h⟩⟩ <;> cases h
    exact ⟨c, (G.att_subset hbc).2, rfl⟩

variable {F G}

/-- If `F` has no semi-stable extension, then neither has the disjoint union of `F` and `G`. -/
theorem disjSum_not_isSemiStable (h : ∀ E, ¬F.IsSemiStable E) (E : Set (U ⊕ V)) :
    ¬(disjSum F G).IsSemiStable E := by
  intro hE
  obtain ⟨hin, hout⟩ := disjSum_isolated_inl F G
  -- The part of `E` in `F` would be a semi-stable extension of the restriction to `F`.
  have hres : (disjSum F G ↓ Sum.inl '' F.args).IsSemiStable (E ∩ Sum.inl '' F.args) := by
    rw [isSemiStable_iff_maximalFor_isAdmissible] at hE ⊢
    exact (maximalFor_range_restrict_iff (P := IsAdmissible) hin hout
      (fun hT _ ha ↦ (hT.isConflictFree.subset_args ha).2) (fun hE ↦ hE.inter_restrict hin)
      (fun hT hE ↦ hT.union_sdiff hin hout hE) ⟨E, hE⟩).2 ⟨E, hE, rfl⟩
  -- By the isomorphism, `F` would have a semi-stable extension.
  have hm := disjSum_isIsomorphism_inl F G
  obtain ⟨T, hT, hTE⟩ := hm.exists_image_eq hres.isComplete.isAdmissible.isConflictFree.subset_args
  exact h T ((hm.isSemiStable_image_iff hT).1 (hTE ▸ hres))

/-- If `F` has no stage extension, then neither has the disjoint union of `F` and `G`. -/
theorem disjSum_not_isStage (h : ∀ E, ¬F.IsStage E) (E : Set (U ⊕ V)) :
    ¬(disjSum F G).IsStage E := by
  intro hE
  obtain ⟨hin, hout⟩ := disjSum_isolated_inl F G
  -- The part of `E` in `F` would be a stage extension of the restriction to `F`.
  have hres : (disjSum F G ↓ Sum.inl '' F.args).IsStage (E ∩ Sum.inl '' F.args) :=
    (maximalFor_range_restrict_iff (P := IsConflictFree) hin hout
      (fun hT _ ha ↦ (hT.subset_args ha).2) (fun hE ↦ hE.inter_restrict)
      (fun hT hE ↦ hT.union_sdiff hin hout hE) ⟨E, hE⟩).2 ⟨E, hE, rfl⟩
  -- By the isomorphism, `F` would have a stage extension.
  have hm := disjSum_isIsomorphism_inl F G
  obtain ⟨T, hT, hTE⟩ := hm.exists_image_eq hres.isConflictFree.subset_args
  exact h T ((hm.isStage_image_iff hT).1 (hTE ▸ hres))

/-! ### Violations of non-interference by infinite frameworks -/

/-- Semi-stable semantics violates non-interference on infinite frameworks: `0 ⇄ 1` has the
semi-stable extension `{0}`, but its disjoint union with `noSemiStable` has none. -/
theorem semiStable_not_nonInterference :
    ¬(Semantics.semiStable : Semantics (NoSemiStableArg ⊕ Fin 2)).NonInterference := by
  intro h
  obtain ⟨hin, hout⟩ := disjSum_isolated_inr noSemiStable twoCycle
  have hm := disjSum_isIsomorphism_inr noSemiStable twoCycle
  -- `{0}` is a semi-stable extension of the restriction to `0 ⇄ 1`.
  have hss := (hm.isSemiStable_image_iff (S := {0}) (by decide)).2 (by decide)
  -- By non-interference it comes from a semi-stable extension of the whole framework.
  obtain ⟨E, hE, -⟩ := (h _ _ (disjSum_inr_subset_args _ _) hin hout).subset hss
  exact disjSum_not_isSemiStable noSemiStable_not_isSemiStable E hE

/-- Stage semantics violates non-interference on infinite frameworks: `0 ⇄ 1` has the stage
extension `{0}`, but its disjoint union with `noStage` has none. -/
theorem stage_not_nonInterference :
    ¬(Semantics.stage : Semantics (ℕ ⊕ Fin 2)).NonInterference := by
  intro h
  obtain ⟨hin, hout⟩ := disjSum_isolated_inr noStage twoCycle
  have hm := disjSum_isIsomorphism_inr noStage twoCycle
  -- `{0}` is a stage extension of the restriction to `0 ⇄ 1`.
  have hstg := (hm.isStage_image_iff (S := {0}) (by decide)).2 (by decide)
  -- By non-interference it comes from a stage extension of the whole framework.
  obtain ⟨E, hE, -⟩ := (h _ _ (disjSum_inr_subset_args _ _) hin hout).subset hstg
  exact disjSum_not_isStage noStage_not_isStage E hE

/-- The eager extensions of the disjoint union of `noSemiStable` and `0 ⇄ 1` are its preferred
extensions, so each of them contains exactly one of `0` and `1`. -/
theorem disjSum_isEager_inter {E : Set (NoSemiStableArg ⊕ Fin 2)}
    (hE : (disjSum noSemiStable twoCycle).IsEager E) :
    E ∩ Sum.inr '' twoCycle.args = Sum.inr '' {0} ∨
      E ∩ Sum.inr '' twoCycle.args = Sum.inr '' {1} := by
  -- There is no semi-stable extension, so `E` is preferred.
  have hpr := (isEager_iff_isPreferred fun ⟨S, hS⟩ ↦
    disjSum_not_isSemiStable noSemiStable_not_isSemiStable S hS).1 hE
  -- By directionality, the part of `E` in `0 ⇄ 1` is preferred there.
  have hres := (Semantics.preferred_directionality _ _ (disjSum_inr_subset_args _ _)
    (disjSum_isolated_inr noSemiStable twoCycle).1).superset ⟨E, hpr, rfl⟩
  have hm := disjSum_isIsomorphism_inr noSemiStable twoCycle
  obtain ⟨T, hT, hTE⟩ := hm.exists_image_eq (Semantics.subset_args _ _ _ hres)
  have hTpr : twoCycle.IsPreferred T := (hm.isPreferred_image_iff hT).1 (hTE ▸ hres)
  -- The preferred extensions of `0 ⇄ 1` are `{0}` and `{1}`.
  have hcases : ∀ T, twoCycle.IsPreferred T → T = {0} ∨ T = {1} := by decide
  rcases hcases T hTpr with rfl | rfl
  · -- Case `T = {0}`.
    exact .inl hTE.symm
  · -- Case `T = {1}`.
    exact .inr hTE.symm

/-- Eager semantics violates non-interference on infinite frameworks: `0 ⇄ 1` has the eager
extension `∅`, but every eager extension of its disjoint union with `noSemiStable` contains `0` or
`1`. -/
theorem eager_not_nonInterference :
    ¬(Semantics.eager : Semantics (NoSemiStableArg ⊕ Fin 2)).NonInterference := by
  intro h
  obtain ⟨hin, hout⟩ := disjSum_isolated_inr noSemiStable twoCycle
  have hm := disjSum_isIsomorphism_inr noSemiStable twoCycle
  -- `∅` is an eager extension of the restriction to `0 ⇄ 1`.
  have hea := (hm.isEager_image_iff (S := ∅) (empty_subset _)).2 (by decide)
  -- By non-interference it comes from an eager extension that contains neither `0` nor `1`.
  obtain ⟨E, hE, hE0⟩ := (h _ _ (disjSum_inr_subset_args _ _) hin hout).subset hea
  have hempty : E ∩ Sum.inr '' twoCycle.args = ∅ := hE0.trans (image_empty _)
  rcases disjSum_isEager_inter hE with h' | h'
  · -- Case `E` contains `0`.
    exact (singleton_nonempty _).image _ |>.ne_empty (h'.symm.trans hempty)
  · -- Case `E` contains `1`.
    exact (singleton_nonempty _).image _ |>.ne_empty (h'.symm.trans hempty)

end AF.Examples

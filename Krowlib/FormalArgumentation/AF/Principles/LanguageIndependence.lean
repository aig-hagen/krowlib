/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Isomorphism
public import Krowlib.FormalArgumentation.AF.Semantics.Basic

/-!
# The language independence principle

The extensions of a framework depend only on its attacks, not on the names of its arguments.

## Main definitions

* `AF.Semantics.LanguageIndependence σ`: isomorphic frameworks have the same extensions, up to the
  isomorphism. van der Torre, Vesic (2018), Principle 1.

## Main results

* `AF.IsIsomorphism.isAdmissible_image_iff`, `AF.IsIsomorphism.isComplete_image_iff`,
  `AF.IsIsomorphism.isGrounded_image_iff`, `AF.IsIsomorphism.isPreferred_image_iff`,
  `AF.IsIsomorphism.isStable_image_iff`, `AF.IsIsomorphism.isSemiStable_image_iff`,
  `AF.IsIsomorphism.isNaive_image_iff`, `AF.IsIsomorphism.isStage_image_iff`,
  `AF.IsIsomorphism.isIdeal_image_iff`, `AF.IsIsomorphism.isEager_image_iff`,
  `AF.IsIsomorphism.isStronglyAdmissible_image_iff`: for an isomorphism `m` from `F` to `G`, the
  image `m '' S` is an extension of `G` iff `S` is an extension of `F`.
  Here `F` and `G` may live in different universes.
* `AF.Semantics.languageIndependence_of_image_iff`: it suffices that `m '' S` is an extension of `G`
  iff `S` is an extension of `F`, for every isomorphism `m` from `F` to `G`.
* All widely used semantics satisfy language independence.

## References

* P. Baroni, M. Giacomin, *On principle-based evaluation of extension-based argumentation
  semantics*, Artificial Intelligence 171 (2007).
* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
-/

@[expose] public section

open Set

namespace AF.Semantics

variable {U : Type*} (σ : Semantics U)

/-! ### Definition -/

/-- `σ` satisfies the language independence principle: if `m` is an isomorphism from `F` to `G`, the
extensions of `G` are the images under `m` of the extensions of `F`.
van der Torre, Vesic (2018), Principle 1; Baroni, Giacomin (2007), Definition 7. -/
def LanguageIndependence : Prop :=
  ∀ (F G : AF U) (m : U → U), IsIsomorphism m F G → σ G = {m '' E | E ∈ σ F}

end AF.Semantics

namespace AF.IsIsomorphism

variable {U V : Type*} {F : AF U} {G : AF V} {m : U → V} {S : Set U} {a : U}

/-! ### Conflict-freeness, defense and admissibility -/

/-- `m '' S` is conflict-free in `G` iff `S` is conflict-free in `F`. -/
theorem isConflictFree_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsConflictFree (m '' S) ↔ F.IsConflictFree S := by
  constructor
  · exact fun hcf ↦ ⟨hS, fun a ha b hb hab ↦ hcf.not_attacks _ (mem_image_of_mem m ha) _
      (mem_image_of_mem m hb) ((hm.attacks_iff a (hS ha) b (hS hb)).1 hab)⟩
  · refine fun hcf ↦ ⟨hm.image_subset_args hS, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hcf.not_attacks a ha b hb ((hm.attacks_iff a (hS ha) b (hS hb)).2 hab)

/-- `m '' S` defends `m a` in `G` iff `S` defends `a` in `F`. -/
theorem defends_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) (ha : a ∈ F.args) :
    G.Defends (m '' S) (m a) ↔ F.Defends S a := by
  constructor
  · intro hdef b hba
    have hb := (F.att_subset hba).1
    exact (hm.mem_attacked_image_iff hS hb).1 (hdef _ ((hm.attacks_iff b hb a ha).1 hba))
  · intro hdef c hca
    -- Every attacker of `m a` is an argument of `G`, hence the image of an argument of `F`.
    obtain ⟨b, hb, rfl⟩ := hm.bijOn.surjOn (G.att_subset hca).1
    exact (hm.mem_attacked_image_iff hS hb).2 (hdef b ((hm.attacks_iff b hb a ha).2 hca))

/-- `m '' S` is admissible in `G` iff `S` is admissible in `F`. -/
theorem isAdmissible_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsAdmissible (m '' S) ↔ F.IsAdmissible S := by
  constructor
  · exact fun hadm ↦ ⟨(hm.isConflictFree_image_iff hS).1 hadm.isConflictFree, fun a ha ↦
      (hm.defends_image_iff hS (hS ha)).1 (hadm.defends _ (mem_image_of_mem m ha))⟩
  · refine fun hadm ↦ ⟨(hm.isConflictFree_image_iff hS).2 hadm.isConflictFree, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (hm.defends_image_iff hS (hS ha)).2 (hadm.defends a ha)

/-! ### Complete, grounded and preferred extensions -/

/-- `m '' S` is complete in `G` iff `S` is complete in `F`. -/
theorem isComplete_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsComplete (m '' S) ↔ F.IsComplete S := by
  constructor
  · exact fun hco ↦ ⟨(hm.isAdmissible_image_iff hS).1 hco.isAdmissible, fun a ha hdef ↦
      (hm.mem_image_iff hS ha).1
        (hco.mem_of_defends _ (hm.bijOn.mapsTo ha) ((hm.defends_image_iff hS ha).2 hdef))⟩
  · refine fun hco ↦ ⟨(hm.isAdmissible_image_iff hS).2 hco.isAdmissible, fun c hc hdef ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := hm.bijOn.surjOn hc
    exact mem_image_of_mem m (hco.mem_of_defends a ha ((hm.defends_image_iff hS ha).1 hdef))

/-- `m '' S` is the grounded extension of `G` iff `S` is the grounded extension of `F`. -/
theorem isGrounded_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsGrounded (m '' S) ↔ F.IsGrounded S := by
  -- Let `E` and `m '' T` be the grounded extensions of `F` and `G`.
  obtain ⟨E, hE⟩ := F.exists_isGrounded
  obtain ⟨E', hE'⟩ := G.exists_isGrounded
  have hEargs := hE.isComplete.isAdmissible.isConflictFree.subset_args
  obtain ⟨T, hT, rfl⟩ :=
    hm.exists_image_eq hE'.isComplete.isAdmissible.isConflictFree.subset_args
  -- Both are least complete extensions and isomorphisms preserve completeness, so `T = E`.
  have hET := hE.subset_of_isComplete ((hm.isComplete_image_iff hT).1 hE'.isComplete)
  have hTE := hE'.subset_of_isComplete ((hm.isComplete_image_iff hEargs).2 hE.isComplete)
  obtain rfl : T = E := ((hm.image_subset_image_iff hT hEargs).1 hTE).antisymm hET
  constructor
  · -- `m '' S = m '' T` by uniqueness, hence `S = T`.
    intro hgr
    rwa [(hm.bijOn.injOn.image_eq_image_iff hS hT).1 (hgr.unique hE')]
  · -- `S = T` by uniqueness, hence `m '' S = m '' T`.
    intro hgr
    rwa [hgr.unique hE]

/-- `m '' S` is preferred in `G` iff `S` is preferred in `F`. -/
theorem isPreferred_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsPreferred (m '' S) ↔ F.IsPreferred S := by
  constructor
  · refine fun hpr ↦ ⟨(hm.isAdmissible_image_iff hS).1 hpr.isAdmissible, fun T hT hST ↦ ?_⟩
    have hTargs := hT.isConflictFree.subset_args
    exact (hm.image_subset_image_iff hTargs hS).1
      (hpr.le_of_ge ((hm.isAdmissible_image_iff hTargs).2 hT) (image_mono hST))
  · refine fun hpr ↦ ⟨(hm.isAdmissible_image_iff hS).2 hpr.isAdmissible, fun T hT hST ↦ ?_⟩
    obtain ⟨T, hTargs, rfl⟩ := hm.exists_image_eq hT.isConflictFree.subset_args
    exact image_mono (hpr.le_of_ge ((hm.isAdmissible_image_iff hTargs).1 hT)
      ((hm.image_subset_image_iff hS hTargs).1 hST))

/-! ### Stable and semi-stable extensions -/

/-- `m '' S` is stable in `G` iff `S` is stable in `F`. -/
theorem isStable_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsStable (m '' S) ↔ F.IsStable S := by
  constructor
  · exact fun hst ↦ ⟨(hm.isConflictFree_image_iff hS).1 hst.isConflictFree, fun a ha haS ↦
      (hm.mem_attacked_image_iff hS ha).1
        (hst.mem_attacked _ (hm.bijOn.mapsTo ha) (mt (hm.mem_image_iff hS ha).1 haS))⟩
  · refine fun hst ↦ ⟨(hm.isConflictFree_image_iff hS).2 hst.isConflictFree, fun c hc hcS ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := hm.bijOn.surjOn hc
    exact (hm.mem_attacked_image_iff hS ha).2
      (hst.mem_attacked a ha (mt (hm.mem_image_iff hS ha).2 hcS))

/-- `m '' S` is semi-stable in `G` iff `S` is semi-stable in `F`. -/
theorem isSemiStable_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsSemiStable (m '' S) ↔ F.IsSemiStable S := by
  constructor
  · refine fun hss ↦ ⟨(hm.isComplete_image_iff hS).1 hss.isComplete, fun T hT hST ↦ ?_⟩
    have hTargs := hT.isAdmissible.isConflictFree.subset_args
    have hTS := hss.2 ((hm.isComplete_image_iff hTargs).2 hT)
      (by rw [hm.range_image hS, hm.range_image hTargs]; exact image_mono hST)
    rw [hm.range_image hS, hm.range_image hTargs] at hTS
    exact (hm.image_subset_image_iff (range_subset_args hTargs) (range_subset_args hS)).1 hTS
  · refine fun hss ↦ ⟨(hm.isComplete_image_iff hS).2 hss.isComplete, fun T hT hST ↦ ?_⟩
    obtain ⟨T, hTargs, rfl⟩ := hm.exists_image_eq hT.isAdmissible.isConflictFree.subset_args
    rw [hm.range_image hS, hm.range_image hTargs] at hST ⊢
    exact image_mono (hss.2 ((hm.isComplete_image_iff hTargs).1 hT)
      ((hm.image_subset_image_iff (range_subset_args hS) (range_subset_args hTargs)).1 hST))

/-! ### Naive and stage extensions -/

/-- `m '' S` is naive in `G` iff `S` is naive in `F`. -/
theorem isNaive_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsNaive (m '' S) ↔ F.IsNaive S := by
  constructor
  · -- "⇒": the image of a conflict-free `T ⊇ S` is conflict-free, so it is contained in `m '' S`.
    refine fun hna ↦ ⟨(hm.isConflictFree_image_iff hS).1 hna.isConflictFree, fun T hT hST ↦ ?_⟩
    exact (hm.image_subset_image_iff hT.subset_args hS).1
      (hna.le_of_ge ((hm.isConflictFree_image_iff hT.subset_args).2 hT) (image_mono hST))
  · -- "⇐": a conflict-free set `T ⊇ m '' S` is itself the image of a conflict-free set.
    refine fun hna ↦ ⟨(hm.isConflictFree_image_iff hS).2 hna.isConflictFree, fun T hT hST ↦ ?_⟩
    obtain ⟨T, hTargs, rfl⟩ := hm.exists_image_eq hT.subset_args
    exact image_mono (hna.le_of_ge ((hm.isConflictFree_image_iff hTargs).1 hT)
      ((hm.image_subset_image_iff hS hTargs).1 hST))

/-- `m '' S` is a stage extension of `G` iff `S` is a stage extension of `F`. -/
theorem isStage_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsStage (m '' S) ↔ F.IsStage S := by
  constructor
  · -- "⇒": let `T` be conflict-free with a larger range. The range of its image is the image of its
    -- range, so it is contained in the range of `m '' S`.
    refine fun hstg ↦ ⟨(hm.isConflictFree_image_iff hS).1 hstg.isConflictFree, fun T hT hST ↦ ?_⟩
    have hTargs := hT.subset_args
    have hTS := hstg.2 ((hm.isConflictFree_image_iff hTargs).2 hT)
      (by rw [hm.range_image hS, hm.range_image hTargs]; exact image_mono hST)
    rw [hm.range_image hS, hm.range_image hTargs] at hTS
    exact (hm.image_subset_image_iff (range_subset_args hTargs) (range_subset_args hS)).1 hTS
  · -- "⇐": every conflict-free set of `G` is the image of a conflict-free set of `F`.
    refine fun hstg ↦ ⟨(hm.isConflictFree_image_iff hS).2 hstg.isConflictFree, fun T hT hST ↦ ?_⟩
    obtain ⟨T, hTargs, rfl⟩ := hm.exists_image_eq hT.subset_args
    rw [hm.range_image hS, hm.range_image hTargs] at hST ⊢
    exact image_mono (hstg.2 ((hm.isConflictFree_image_iff hTargs).1 hT)
      ((hm.image_subset_image_iff (range_subset_args hS) (range_subset_args hTargs)).1 hST))

/-! ### Ideal and eager extensions -/

/-- Let `C` and `D` be families of sets of arguments of `F` and `G` that correspond to each other
under `m`. Then `m '' S` is a maximal admissible set of `G` contained in every member of `D` iff `S`
is a maximal admissible set of `F` contained in every member of `C`. This is used for ideal and
eager extensions. -/
theorem maximal_forall_subset_image_iff (hm : IsIsomorphism m F G) {C : Set (Set U)}
    {D : Set (Set V)} (hC : ∀ P ∈ C, P ⊆ F.args) (hD : ∀ P ∈ D, P ⊆ G.args)
    (hCD : ∀ P ⊆ F.args, m '' P ∈ D ↔ P ∈ C) (hS : S ⊆ F.args) :
    Maximal (fun T ↦ G.IsAdmissible T ∧ ∀ P ∈ D, T ⊆ P) (m '' S) ↔
      Maximal (fun T ↦ F.IsAdmissible T ∧ ∀ P ∈ C, T ⊆ P) S := by
  -- `m` preserves and reflects the property of which `S` is maximal.
  have hiff : ∀ T ⊆ F.args, (G.IsAdmissible (m '' T) ∧ ∀ P ∈ D, m '' T ⊆ P) ↔
      (F.IsAdmissible T ∧ ∀ P ∈ C, T ⊆ P) := by
    refine fun T hT ↦ and_congr (hm.isAdmissible_image_iff hT) ⟨fun h P hP ↦ ?_, fun h P hP ↦ ?_⟩
    · -- "⇒": the image of `P ∈ C` belongs to `D`, so it contains `m '' T`.
      exact (hm.image_subset_image_iff hT (hC P hP)).1 (h _ ((hCD P (hC P hP)).2 hP))
    · -- "⇐": every `P ∈ D` is the image of a member of `C`, which contains `T`.
      obtain ⟨P, hPargs, rfl⟩ := hm.exists_image_eq (hD P hP)
      exact image_mono (h P ((hCD P hPargs).1 hP))
  constructor
  · -- "⇒": the image of a set `T ⊇ S` with the property has it too, so it is contained in `m '' S`.
    refine fun hmax ↦ ⟨(hiff S hS).1 hmax.prop, fun T hT hST ↦ ?_⟩
    have hTargs := hT.1.isConflictFree.subset_args
    exact (hm.image_subset_image_iff hTargs hS).1
      (hmax.le_of_ge ((hiff T hTargs).2 hT) (image_mono hST))
  · -- "⇐": a set `T ⊇ m '' S` with the property is itself the image of a set with the property.
    refine fun hmax ↦ ⟨(hiff S hS).2 hmax.prop, fun T hT hST ↦ ?_⟩
    obtain ⟨T, hTargs, rfl⟩ := hm.exists_image_eq hT.1.isConflictFree.subset_args
    exact image_mono (hmax.le_of_ge ((hiff T hTargs).1 hT)
      ((hm.image_subset_image_iff hS hTargs).1 hST))

/-- `m '' S` is the ideal extension of `G` iff `S` is the ideal extension of `F`. -/
theorem isIdeal_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsIdeal (m '' S) ↔ F.IsIdeal S := by
  -- Take the families of all preferred extensions, which correspond to each other under `m`.
  exact hm.maximal_forall_subset_image_iff (C := {P | F.IsPreferred P}) (D := {P | G.IsPreferred P})
    (fun _ hpr ↦ hpr.isAdmissible.isConflictFree.subset_args)
    (fun _ hpr ↦ hpr.isAdmissible.isConflictFree.subset_args)
    (fun _ hP ↦ hm.isPreferred_image_iff hP) hS

/-- `m '' S` is an eager extension of `G` iff `S` is an eager extension of `F`. -/
theorem isEager_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsEager (m '' S) ↔ F.IsEager S := by
  -- Take the families of all semi-stable extensions, which correspond to each other under `m`.
  exact hm.maximal_forall_subset_image_iff (C := {P | F.IsSemiStable P})
    (D := {P | G.IsSemiStable P})
    (fun _ hss ↦ hss.isComplete.isAdmissible.isConflictFree.subset_args)
    (fun _ hss ↦ hss.isComplete.isAdmissible.isConflictFree.subset_args)
    (fun _ hP ↦ hm.isSemiStable_image_iff hP) hS

/-! ### Strongly admissible sets -/

/-- `m '' S` strongly defends `m a` in `G` iff `S` strongly defends `a` in `F`. -/
theorem stronglyDefends_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args)
    (ha : a ∈ F.args) : G.StronglyDefends (m '' S) (m a) ↔ F.StronglyDefends S a := by
  -- Removing an argument commutes with taking images, since `m` is injective on the arguments.
  have hdiff : ∀ {S : Set U} {a : U}, S ⊆ F.args → a ∈ F.args →
      m '' (S \ {a}) = m '' S \ {m a} := by
    intro S a hS ha
    ext c
    constructor
    · rintro ⟨b, ⟨hb, hba⟩, rfl⟩
      exact ⟨mem_image_of_mem m hb, fun h ↦ hba (hm.bijOn.injOn (hS hb) ha h)⟩
    · rintro ⟨⟨b, hb, rfl⟩, hba⟩
      exact ⟨b, ⟨hb, fun h ↦ hba (h ▸ rfl)⟩, rfl⟩
  constructor
  · -- "⇒": induction on strong defense in `G`, for every set and argument of `F` mapped to them.
    intro h
    suffices key : ∀ {T b}, G.StronglyDefends T b → ∀ {S a}, S ⊆ F.args → a ∈ F.args →
        m '' S = T → m a = b → F.StronglyDefends S a from key h hS ha rfl rfl
    intro T b h
    induction h with
    | @intro T b D' hD' hdef' _ ih =>
      rintro S a hS ha rfl rfl
      -- The defenders `D'` of `m a` are the image of a set `D` of arguments of `F`.
      have hD'args : D' ⊆ G.args := hD'.trans (sdiff_subset.trans (hm.image_subset_args hS))
      obtain ⟨D, hDargs, rfl⟩ := hm.exists_image_eq hD'args
      have hsub : S \ {a} ⊆ F.args := sdiff_subset.trans hS
      rw [← hdiff hS ha] at hD' ih
      -- `D ⊆ S \ {a}` defends `a`, and its members are strongly defended by the induction
      -- hypothesis.
      refine ⟨D, (hm.image_subset_image_iff hDargs hsub).1 hD',
        (hm.defends_image_iff hDargs ha).1 hdef', fun c hc ↦ ?_⟩
      exact ih (m c) (mem_image_of_mem m hc) hsub (hDargs hc) rfl rfl
  · -- "⇐": induction on strong defense in `F`; the image of the defenders defends `m a`.
    intro h
    induction h with
    | @intro S a D hD hdef _ ih =>
      have hsub : S \ {a} ⊆ F.args := sdiff_subset.trans hS
      have hDargs : D ⊆ F.args := hD.trans hsub
      refine ⟨m '' D, (hdiff hS ha) ▸ image_mono hD, (hm.defends_image_iff hDargs ha).2 hdef, ?_⟩
      -- The image of each defender is strongly defended, by the induction hypothesis.
      rintro _ ⟨c, hc, rfl⟩
      exact hdiff hS ha ▸ ih c hc hsub (hDargs hc)

/-- `m '' S` is strongly admissible in `G` iff `S` is strongly admissible in `F`. -/
theorem isStronglyAdmissible_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsStronglyAdmissible (m '' S) ↔ F.IsStronglyAdmissible S := by
  constructor
  · -- "⇒": each `a ∈ S` is strongly defended, since `m a` is.
    exact fun h ↦ ⟨hS, fun a ha ↦
      (hm.stronglyDefends_image_iff hS (hS ha)).1 (h.stronglyDefends _ (mem_image_of_mem m ha))⟩
  · -- "⇐": each `m a ∈ m '' S` is strongly defended, since `a` is.
    refine fun h ↦ ⟨hm.image_subset_args hS, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (hm.stronglyDefends_image_iff hS (hS ha)).2 (h.stronglyDefends a ha)

end AF.IsIsomorphism

namespace AF.Semantics

variable {U : Type*} {σ : Semantics U}

/-! ### Semantics satisfying language independence -/

/-- A semantics satisfies language independence if isomorphisms preserve and reflect its
extensions. -/
theorem languageIndependence_of_image_iff
    (h : ∀ (F G : AF U) (m : U → U), IsIsomorphism m F G →
      ∀ S ⊆ F.args, (m '' S ∈ σ G ↔ S ∈ σ F)) :
    σ.LanguageIndependence := by
  intro F G m hm
  ext T
  constructor
  · intro hT
    obtain ⟨S, hS, rfl⟩ := hm.exists_image_eq (σ.subset_args G T hT)
    exact ⟨S, (h F G m hm S hS).1 hT, rfl⟩
  · rintro ⟨S, hS, rfl⟩
    exact (h F G m hm S (σ.subset_args F S hS)).2 hS

/-- Admissible semantics satisfies language independence.

van der Torre, Vesic (2018) do not consider admissible sets as a semantics. -/
theorem admissible_languageIndependence : (admissible : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isAdmissible_image_iff hS

/-- Complete semantics satisfies language independence. -/
theorem complete_languageIndependence : (complete : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isComplete_image_iff hS

/-- Grounded semantics satisfies language independence. -/
theorem grounded_languageIndependence : (grounded : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isGrounded_image_iff hS

/-- Preferred semantics satisfies language independence. -/
theorem preferred_languageIndependence : (preferred : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isPreferred_image_iff hS

/-- Stable semantics satisfies language independence. -/
theorem stable_languageIndependence : (stable : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isStable_image_iff hS

/-- Semi-stable semantics satisfies language independence. -/
theorem semiStable_languageIndependence : (semiStable : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isSemiStable_image_iff hS

/-- Naive semantics satisfies language independence. -/
theorem naive_languageIndependence : (naive : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isNaive_image_iff hS

/-- Stage semantics satisfies language independence. -/
theorem stage_languageIndependence : (stage : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isStage_image_iff hS

/-- Ideal semantics satisfies language independence. -/
theorem ideal_languageIndependence : (ideal : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isIdeal_image_iff hS

/-- Eager semantics satisfies language independence. -/
theorem eager_languageIndependence : (eager : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isEager_image_iff hS

/-- Strongly admissible semantics satisfies language independence. -/
theorem stronglyAdmissible_languageIndependence :
    (stronglyAdmissible : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isStronglyAdmissible_image_iff hS

end AF.Semantics

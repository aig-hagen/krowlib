/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Isomorphism
public import Krowlib.FormalArgumentation.AF.Semantics.Grounded
public import Krowlib.FormalArgumentation.AF.Semantics.Stable

/-!
# Semantics and isomorphisms

Let `m` be an isomorphism from `F` to `G` and `S` a set of arguments of `F`. For each semantics, the
image `m '' S` is an extension of `G` iff `S` is an extension of `F`. The frameworks may live in
different universes.

## Main results

* `AF.IsIsomorphism.isConflictFree_image_iff`, `AF.IsIsomorphism.defends_image_iff`,
  `AF.IsIsomorphism.isAdmissible_image_iff`, `AF.IsIsomorphism.isComplete_image_iff`,
  `AF.IsIsomorphism.isGrounded_image_iff`, `AF.IsIsomorphism.isPreferred_image_iff`,
  `AF.IsIsomorphism.isStable_image_iff`, `AF.IsIsomorphism.isSemiStable_image_iff`.

van der Torre, Vesic (2018), p. 808 call it immediate that semantics do not depend on the names of
the arguments.

## References

* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
-/

@[expose] public section

open Set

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

/-- The image of the grounded extension is the grounded extension. -/
theorem isGrounded_image (hm : IsIsomorphism m F G) (hgr : F.IsGrounded S) :
    G.IsGrounded (m '' S) := by
  have hS := hgr.isComplete.isAdmissible.isConflictFree.subset_args
  -- The grounded extension of `G` is the image of some complete extension `T` of `F`.
  obtain ⟨E, hE⟩ := G.exists_isGrounded
  obtain ⟨T, hT, rfl⟩ :=
    hm.exists_image_eq hE.isComplete.isAdmissible.isConflictFree.subset_args
  -- Both `S` and `m '' T` are least complete extensions, so they correspond to each other.
  have hST := hgr.subset_of_isComplete ((hm.isComplete_image_iff hT).1 hE.isComplete)
  have hTS := hE.subset_of_isComplete ((hm.isComplete_image_iff hS).2 hgr.isComplete)
  rwa [(image_mono hST).antisymm hTS]

/-- `m '' S` is the grounded extension of `G` iff `S` is the grounded extension of `F`. -/
theorem isGrounded_image_iff (hm : IsIsomorphism m F G) (hS : S ⊆ F.args) :
    G.IsGrounded (m '' S) ↔ F.IsGrounded S := by
  refine ⟨fun hgr ↦ ?_, hm.isGrounded_image⟩
  obtain ⟨E, hE⟩ := F.exists_isGrounded
  have hEargs := hE.isComplete.isAdmissible.isConflictFree.subset_args
  rwa [(hm.bijOn.injOn.image_eq_image_iff hS hEargs).1 (hgr.unique (hm.isGrounded_image hE))]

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

end AF.IsIsomorphism

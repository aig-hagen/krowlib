/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Ideal
public import Krowlib.FormalArgumentation.AF.Semantics.SemiStable
public import Mathlib.Order.Preorder.Finite

/-!
# The eager extension

## Main definitions

* `AF.IsEager F E`: `E` is a maximal admissible set that is contained in every semi-stable
  extension. Caminada (2007), Definition 5.

## Main results

* `AF.exists_isEager`, `AF.IsEager.unique`: an eager extension exists, and it is unique if there is
  a semi-stable extension. Caminada (2007), Theorem 3.
* `AF.isEager_iff_isPreferred`, `AF.infinite_setOf_isEager`: without a semi-stable extension, the
  eager extensions are the preferred extensions, and there are infinitely many.
  Baumann, Spanring (2015), Theorem 15.
* `AF.IsFinitary.existsUnique_isEager`: a finitary framework has exactly one eager extension.
  Baumann, Spanring (2015), Corollary 1.
* `AF.IsEager.isComplete`: every eager extension is complete. Caminada (2007), Theorem 4.
* `AF.IsIdeal.subset_of_isEager`: the ideal extension is contained in every eager extension.
  Caminada (2007), Theorem 5.

## References

* M. Caminada, *Comparing two unique extension semantics for formal argumentation: ideal and eager*,
  BNAIC 2007.
* R. Baumann, C. Spanring, *Infinite argumentation frameworks: on the existence and uniqueness of
  extensions*, in: Advances in Knowledge Representation, Logic Programming, and Abstract
  Argumentation, LNAI 9060 (2015).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {E E' : Set U}

/-- `E` is an eager extension of `F`: a maximal (with respect to set inclusion) admissible set that
is contained in every semi-stable extension. Caminada (2007), Definition 5. -/
def IsEager (E : Set U) : Prop :=
  Maximal (fun S ↦ F.IsAdmissible S ∧ ∀ P, F.IsSemiStable P → S ⊆ P) E

variable {F}

/-! ### Existence and uniqueness -/

/-- Every eager extension is admissible. This is part of the definition, as a lemma so that proofs
can refer to it by name. -/
theorem IsEager.isAdmissible (hea : F.IsEager E) : F.IsAdmissible E := hea.prop.1

/-- Every eager extension is contained in every semi-stable extension. This is part of the
definition, as a lemma so that proofs can refer to it by name. -/
theorem IsEager.subset_of_isSemiStable (hea : F.IsEager E) (hss : F.IsSemiStable E') : E ⊆ E' :=
  hea.prop.2 E' hss

/-- Every argumentation framework has an eager extension. Caminada (2007), Theorem 3. -/
theorem exists_isEager (F : AF U) : ∃ E, F.IsEager E := by
  -- Take the family of all semi-stable extensions.
  exact F.exists_maximal_isAdmissible_forall_subset {P | F.IsSemiStable P}

/-- If `F` has a semi-stable extension, then its eager extension is unique.
Caminada (2007), Theorem 3.

Deviation: the paper assumes `F` to be finite, so that a semi-stable extension always exists
(`AF.IsFinite.exists_isSemiStable`). -/
theorem IsEager.unique (h : ∃ S, F.IsSemiStable S) (h₁ : F.IsEager E) (h₂ : F.IsEager E') :
    E = E' := by
  -- The semi-stable extensions are a non-empty family of conflict-free sets.
  exact eq_of_maximal_forall_subset (C := {P | F.IsSemiStable P}) h
    (fun _ hss ↦ hss.isComplete.isAdmissible.isConflictFree) h₁ h₂

/-- If `F` has no semi-stable extension, then its eager extensions are its preferred extensions.
Baumann, Spanring (2015), Theorem 15(2). -/
theorem isEager_iff_isPreferred (h : ¬∃ S, F.IsSemiStable S) : F.IsEager E ↔ F.IsPreferred E := by
  -- Every set is contained in all of the (no) semi-stable extensions.
  have hP : (fun S ↦ F.IsAdmissible S ∧ ∀ P, F.IsSemiStable P → S ⊆ P) = F.IsAdmissible :=
    funext fun S ↦ propext ⟨And.left, fun hS ↦ ⟨hS, fun P hP ↦ (h ⟨P, hP⟩).elim⟩⟩
  rw [IsEager, IsPreferred, hP]

/-- If `F` has no semi-stable extension, then it has infinitely many eager extensions.
Baumann, Spanring (2015), Theorem 15(3). -/
theorem infinite_setOf_isEager (h : ¬∃ S, F.IsSemiStable S) : {E | F.IsEager E}.Infinite := by
  -- Otherwise there are finitely many preferred extensions, and one of them has a maximal range.
  intro hfin
  have hpr : {E | F.IsPreferred E}.Finite := by
    simpa only [isEager_iff_isPreferred h] using hfin
  obtain ⟨P, hP, hmax⟩ := hpr.exists_maximalFor (F.range) _ F.exists_isPreferred
  -- Then its range is also maximal among those of admissible sets, so it is semi-stable.
  refine h ⟨P, isSemiStable_iff_maximalFor_isAdmissible.2 ⟨hP.isAdmissible, fun T hT hPT ↦ ?_⟩⟩
  -- Extend an admissible `T` with a larger range to a preferred `Q ⊇ T`.
  obtain ⟨Q, hTQ, hQ⟩ := hT.exists_isPreferred_superset
  exact (range_mono hTQ).trans (hmax hQ (hPT.trans (range_mono hTQ)))

/-- Every finitary framework has exactly one eager extension. Baumann, Spanring (2015),
Corollary 1. -/
theorem IsFinitary.existsUnique_isEager (hfin : F.IsFinitary) : ∃! E, F.IsEager E := by
  -- An eager extension exists, and it is unique since a semi-stable extension exists.
  obtain ⟨E, hE⟩ := F.exists_isEager
  exact ⟨E, hE, fun _ hE' ↦ IsEager.unique hfin.exists_isSemiStable hE' hE⟩

/-! ### Relation to other semantics -/

/-- Every eager extension is a complete extension. Caminada (2007), Theorem 4. -/
theorem IsEager.isComplete (hea : F.IsEager E) : F.IsComplete E := by
  -- Semi-stable extensions are complete, so they contain what they defend.
  exact isComplete_of_maximal_forall_subset (C := {P | F.IsSemiStable P})
    (fun _ hss ↦ hss.isComplete.mem_of_defends) hea

/-- The ideal extension is contained in every eager extension. Caminada (2007), Theorem 5, second
part. The first part is `AF.IsGrounded.subset_of_isIdeal`. -/
theorem IsIdeal.subset_of_isEager (hid : F.IsIdeal E) (hea : F.IsEager E') : E ⊆ E' := by
  by_cases h : ∃ S, F.IsSemiStable S
  · -- `E` is contained in every semi-stable extension, since these are preferred (Caminada 2006,
    -- Theorem 2). So `E ∪ E'` is admissible and contained in every semi-stable extension as well.
    have hunion := isAdmissible_union_of_forall_subset (C := {P | F.IsSemiStable P}) h
      (fun _ hss ↦ hss.isComplete.isAdmissible.isConflictFree)
      ⟨hid.isAdmissible, fun _ hss ↦ hid.subset_of_isPreferred hss.isPreferred⟩ hea.prop
    -- By maximality `E ∪ E' ⊆ E'`.
    exact subset_union_left.trans (hea.le_of_ge hunion subset_union_right)
  · -- Otherwise every set is contained in all semi-stable extensions, so `E'` is maximal among all
    -- admissible sets, i.e. preferred.
    have hpr : F.IsPreferred E' := ⟨hea.isAdmissible, fun T hT hET ↦
      hea.le_of_ge ⟨hT, fun P hss ↦ absurd ⟨P, hss⟩ h⟩ hET⟩
    -- `E` is contained in every preferred extension.
    exact hid.subset_of_isPreferred hpr

end AF

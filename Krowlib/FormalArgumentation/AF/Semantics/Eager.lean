/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Ideal
public import Krowlib.FormalArgumentation.AF.Semantics.SemiStable

/-!
# The eager extension

## Main definitions

* `AF.IsEager F E`: `E` is a maximal admissible set that is contained in every semi-stable
  extension. Caminada (2007), Definition 5.

## Main results

* `AF.exists_isEager`, `AF.IsEager.unique`: an eager extension exists, and it is unique if there is
  a semi-stable extension. Caminada (2007), Theorem 3.
* `AF.IsEager.isComplete`: every eager extension is complete. Caminada (2007), Theorem 4.
* `AF.IsIdeal.subset_of_isEager`: the ideal extension is contained in every eager extension.
  Caminada (2007), Theorem 5.

## References

* M. Caminada, *Comparing two unique extension semantics for formal argumentation: ideal and eager*,
  BNAIC 2007.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {E E' : Set U}

/-- `E` is an eager extension of `F`: a maximal (with respect to set inclusion) admissible set that
is contained in every semi-stable extension. Caminada (2007), Definition 5.

If `F` has a semi-stable extension, the maximal set is unique (`AF.IsEager.unique`). The
paper calls it the greatest such set.

Deviation: the paper assumes `F` to be finite, so that a semi-stable extension always exists. If an
infinite framework has no semi-stable extension, then every set is trivially contained in all of
them, so its eager extensions are its preferred extensions, and there can be several. -/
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
(`AF.exists_isSemiStable_of_finite`). -/
theorem IsEager.unique (h : ∃ S, F.IsSemiStable S) (h₁ : F.IsEager E) (h₂ : F.IsEager E') :
    E = E' := by
  -- The semi-stable extensions are a non-empty family of conflict-free sets.
  exact eq_of_maximal_forall_subset (C := {P | F.IsSemiStable P}) h
    (fun _ hss ↦ hss.isComplete.isAdmissible.isConflictFree) h₁ h₂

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

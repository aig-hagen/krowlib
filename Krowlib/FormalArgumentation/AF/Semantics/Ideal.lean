/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Grounded

/-!
# The ideal extension

## Main definitions

* `AF.IsIdeal F E`: `E` is a maximal admissible set that is contained in every preferred extension.
  Caminada (2007), Definition 4.

## Main results

* `AF.exists_isIdeal`, `AF.IsIdeal.unique`: the ideal extension exists and is unique.
  Dung, Mancarella, Toni (2007), Theorem 2.1(i).
* `AF.IsIdeal.isComplete`: the ideal extension is complete.
  Dung, Mancarella, Toni (2007), Theorem 2.1(ii).
* `AF.IsGrounded.subset_of_isIdeal`: the ideal extension contains the grounded extension.
  Dung, Mancarella, Toni (2007), Theorem 2.1(iii).
* `AF.isIdeal_sInter`: if the intersection of all preferred extensions is admissible, it is the
  ideal extension. Dung, Mancarella, Toni (2007), Theorem 2.1(iv).
* `AF.IsAdmissible.forall_isPreferred_subset_iff`: an admissible set is contained in every preferred
  extension iff none of its attackers belongs to an admissible set.
  Dung, Mancarella, Toni (2007), Theorem 3.3.

## Implementation notes

The ideal and the eager extension (`AF.IsEager`) are defined separately, but their theory is the
same. The lemmas in the first section are therefore proved for an arbitrary family `C` of sets,
which is the set of all preferred or of all semi-stable extensions. This corresponds to the ideal
extension with respect to a base semantics in Dunne, Dvořák, Woltran (2013), Definition 2.

## References

* P. M. Dung, P. Mancarella, F. Toni, *Computing ideal sceptical argumentation*, Artificial
  Intelligence 171 (2007).
* M. Caminada, *Comparing two unique extension semantics for formal argumentation: ideal and eager*,
  BNAIC 2007.
* P. E. Dunne, W. Dvořák, S. Woltran, *Parametric properties of ideal semantics*, Artificial
  Intelligence 202 (2013).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {S T E E' : Set U} {C : Set (Set U)}

/-- `E` is an ideal extension of `F`: a maximal (with respect to set inclusion) admissible set that
is contained in every preferred extension. Caminada (2007), Definition 4.

Dung, Mancarella, Toni (2007), Definition 2.2, call every admissible set that is contained in all
preferred extensions "ideal"; `IsIdeal` is their "maximal ideal set". -/
def IsIdeal (E : Set U) : Prop :=
  Maximal (fun S ↦ F.IsAdmissible S ∧ ∀ P, F.IsPreferred P → S ⊆ P) E

/-! ### Admissible sets contained in every member of a family -/

/-- There is a maximal admissible set that is contained in every member of `C`. This is used for the
existence of ideal and eager extensions. -/
theorem exists_maximal_isAdmissible_forall_subset (C : Set (Set U)) :
    ∃ E, Maximal (fun S ↦ F.IsAdmissible S ∧ ∀ P ∈ C, S ⊆ P) E := by
  -- Zorn's lemma, starting with `∅`: the union of a chain of such sets is admissible, and contained
  -- in every member of `C`, so it is an upper bound of the chain.
  obtain ⟨E, -, hE⟩ := zorn_subset_nonempty {S | F.IsAdmissible S ∧ ∀ P ∈ C, S ⊆ P}
    (fun D hD hchain _ ↦ ⟨⋃₀ D, ⟨isAdmissible_sUnion hchain.directedOn fun S hS ↦ (hD hS).1,
      fun P hP ↦ sUnion_subset fun S hS ↦ (hD hS).2 P hP⟩, fun _ ↦ subset_sUnion_of_mem⟩) ∅
    ⟨isAdmissible_empty, fun _ _ ↦ empty_subset _⟩
  exact ⟨E, hE⟩

variable {F}

/-- If `S` and `T` are admissible and contained in every member of a non-empty family `C` of
conflict-free sets, then so is `S ∪ T`. This is used for `AF.eq_of_maximal_forall_subset`,
`AF.isAdmissible_union_of_forall_isPreferred_subset` and `AF.IsIdeal.subset_of_isEager`. -/
theorem isAdmissible_union_of_forall_subset (hne : C.Nonempty) (hcf : ∀ P ∈ C, F.IsConflictFree P)
    (hS : F.IsAdmissible S ∧ ∀ P ∈ C, S ⊆ P) (hT : F.IsAdmissible T ∧ ∀ P ∈ C, T ⊆ P) :
    F.IsAdmissible (S ∪ T) ∧ ∀ P ∈ C, S ∪ T ⊆ P := by
  -- The union is contained in every member of `C`.
  have hsub : ∀ P ∈ C, S ∪ T ⊆ P := fun P hP ↦ union_subset (hS.2 P hP) (hT.2 P hP)
  -- So it is contained in some conflict-free `P`, and therefore conflict-free itself.
  obtain ⟨P, hP⟩ := hne
  refine ⟨⟨(hcf P hP).mono (hsub P hP), ?_⟩, hsub⟩
  rintro a (ha | ha)
  · -- Case `a ∈ S`: `S` defends `a`, hence so does the union.
    exact (hS.1.defends a ha).mono subset_union_left
  · -- Case `a ∈ T`: `T` defends `a`, hence so does the union.
    exact (hT.1.defends a ha).mono subset_union_right

/-- For a non-empty family `C` of conflict-free sets, there is at most one maximal admissible set
that is contained in every member of `C`. Dunne, Dvořák, Woltran (2013), Proposition 1.

Deviation: the paper considers the extensions of a semantics instead of a family `C`. -/
theorem eq_of_maximal_forall_subset (hne : C.Nonempty) (hcf : ∀ P ∈ C, F.IsConflictFree P)
    (hE : Maximal (fun S ↦ F.IsAdmissible S ∧ ∀ P ∈ C, S ⊆ P) E)
    (hE' : Maximal (fun S ↦ F.IsAdmissible S ∧ ∀ P ∈ C, S ⊆ P) E') : E = E' := by
  -- `E ∪ E'` is also admissible and contained in every member of `C`.
  have hunion := isAdmissible_union_of_forall_subset hne hcf hE.prop hE'.prop
  -- By maximality, both `E` and `E'` are equal to it.
  exact (hE.eq_of_subset hunion subset_union_left).trans
    (hE'.eq_of_subset hunion subset_union_right).symm

/-- If every member of `C` contains the arguments it defends, then every maximal admissible set that
is contained in all members of `C` is complete. Dunne, Dvořák, Woltran (2013), Proposition 2.

Deviation: the paper considers the extensions of a semantics instead of a family `C`. -/
theorem isComplete_of_maximal_forall_subset
    (hre : ∀ P ∈ C, ∀ a ∈ F.args, F.Defends P a → a ∈ P)
    (hE : Maximal (fun S ↦ F.IsAdmissible S ∧ ∀ P ∈ C, S ⊆ P) E) : F.IsComplete E := by
  -- `E` is admissible. It remains to show that `E` contains every argument `a` it defends.
  refine ⟨hE.prop.1, fun a ha hdef ↦ ?_⟩
  -- `E ∪ {a}` is admissible by the Fundamental Lemma.
  have hadm := (fundamental_lemma hE.prop.1 ha hdef hdef).1
  -- Every `P ∈ C` contains `E`, so it also defends `a` and therefore contains `a`.
  have hsub : ∀ P ∈ C, E ∪ {a} ⊆ P := fun P hP ↦
    union_subset (hE.prop.2 P hP)
      (singleton_subset_iff.2 (hre P hP a ha (hdef.mono (hE.prop.2 P hP))))
  -- By maximality `E ∪ {a} ⊆ E`, so `a ∈ E`.
  exact hE.le_of_ge ⟨hadm, hsub⟩ subset_union_left (Or.inr rfl)

/-- Let `C` be a family of preferred extensions. An admissible set `S` is contained in every member
of `C` iff no attacker of `S` belongs to a member of `C`.
Dunne, Dvořák, Woltran (2013), Proposition 3 (C1).

Deviation: the paper considers the extensions of a semantics instead of a family `C`. -/
theorem IsAdmissible.forall_subset_iff (hadm : F.IsAdmissible S) (hC : ∀ P ∈ C, F.IsPreferred P) :
    (∀ P ∈ C, S ⊆ P) ↔ ∀ a ∈ S⁻_F, ¬∃ P ∈ C, a ∈ P := by
  constructor
  · -- "⇒": if an attacker `a` of `b ∈ S` belongs to some `P ∈ C`, then `S ⊆ P` gives a conflict
    -- between `a` and `b` inside `P`.
    rintro hsub a ⟨b, hb, hab⟩ ⟨P, hP, haP⟩
    exact (hC P hP).isAdmissible.isConflictFree.not_attacks a haP b (hsub P hP hb) hab
  · -- "⇐": let `P ∈ C`. We show that `S ∪ P` is admissible.
    intro hatt P hP
    have hadmP := (hC P hP).isAdmissible
    -- `P` does not attack `S`, by assumption.
    have hPS : ∀ a ∈ P, ∀ b ∈ S, ¬F.Attacks a b :=
      fun a ha b hb hab ↦ hatt a ⟨b, hb, hab⟩ ⟨P, hP, ha⟩
    -- `S` does not attack `P`: otherwise `P` would counterattack `S`.
    have hSP : ∀ a ∈ S, ∀ b ∈ P, ¬F.Attacks a b := fun a ha b hb hab ↦
      let ⟨c, hc, hca⟩ := hadmP.defends b hb a hab
      hPS c hc a ha hca
    have hadm' : F.IsAdmissible (S ∪ P) := by
      refine ⟨⟨union_subset hadm.isConflictFree.subset_args hadmP.isConflictFree.subset_args, ?_⟩,
        ?_⟩
      · -- Conflict-free: there are no attacks inside `S`, inside `P` or between the two.
        rintro a (ha | ha) b (hb | hb)
        · -- Case `a, b ∈ S`: `S` is conflict-free.
          exact hadm.isConflictFree.not_attacks a ha b hb
        · -- Case `a ∈ S`, `b ∈ P`: `S` does not attack `P`.
          exact hSP a ha b hb
        · -- Case `a ∈ P`, `b ∈ S`: `P` does not attack `S`.
          exact hPS a ha b hb
        · -- Case `a, b ∈ P`: `P` is conflict-free.
          exact hadmP.isConflictFree.not_attacks a ha b hb
      · -- Each member is defended by its own set, hence by the union.
        rintro a (ha | ha)
        · -- Case `a ∈ S`.
          exact (hadm.defends a ha).mono subset_union_left
        · -- Case `a ∈ P`.
          exact (hadmP.defends a ha).mono subset_union_right
    -- `P` is a maximal admissible set, so `S ∪ P ⊆ P`.
    exact subset_union_left.trans ((hC P hP).le_of_ge hadm' subset_union_right)

/-! ### Existence and uniqueness -/

/-- The ideal extension is admissible. This is part of the definition, as a lemma so that proofs can
refer to it by name. -/
theorem IsIdeal.isAdmissible (hid : F.IsIdeal E) : F.IsAdmissible E := hid.prop.1

/-- The ideal extension is contained in every preferred extension. This is part of the definition,
as a lemma so that proofs can refer to it by name. -/
theorem IsIdeal.subset_of_isPreferred (hid : F.IsIdeal E) (hpr : F.IsPreferred E') : E ⊆ E' :=
  hid.prop.2 E' hpr

/-- If `S` and `T` are admissible sets that are contained in every preferred extension, then so is
`S ∪ T`. Dung, Mancarella, Toni (2007), Lemma 2.1, where such sets are called ideal. -/
theorem isAdmissible_union_of_forall_isPreferred_subset
    (hS : F.IsAdmissible S ∧ ∀ P, F.IsPreferred P → S ⊆ P)
    (hT : F.IsAdmissible T ∧ ∀ P, F.IsPreferred P → T ⊆ P) :
    F.IsAdmissible (S ∪ T) ∧ ∀ P, F.IsPreferred P → S ∪ T ⊆ P := by
  -- The preferred extensions are a non-empty family of conflict-free sets (Dung 1995,
  -- Corollary 12).
  exact isAdmissible_union_of_forall_subset (C := {P | F.IsPreferred P}) F.exists_isPreferred
    (fun _ hpr ↦ hpr.isAdmissible.isConflictFree) hS hT

/-- Every argumentation framework has an ideal extension.
Dung, Mancarella, Toni (2007), Theorem 2.1(i). -/
theorem exists_isIdeal (F : AF U) : ∃ E, F.IsIdeal E := by
  -- Take the family of all preferred extensions.
  exact F.exists_maximal_isAdmissible_forall_subset {P | F.IsPreferred P}

/-- The ideal extension is unique. Dung, Mancarella, Toni (2007), Theorem 2.1(i). -/
theorem IsIdeal.unique (h₁ : F.IsIdeal E) (h₂ : F.IsIdeal E') : E = E' := by
  -- The preferred extensions are a non-empty family of conflict-free sets (Dung 1995,
  -- Corollary 12).
  exact eq_of_maximal_forall_subset (C := {P | F.IsPreferred P}) F.exists_isPreferred
    (fun _ hpr ↦ hpr.isAdmissible.isConflictFree) h₁ h₂

/-! ### Relation to other semantics -/

/-- The ideal extension is a complete extension. Dung, Mancarella, Toni (2007), Theorem 2.1(ii). -/
theorem IsIdeal.isComplete (hid : F.IsIdeal E) : F.IsComplete E := by
  -- Preferred extensions are complete (Dung 1995, Theorem 25(1)), so they contain what they defend.
  exact isComplete_of_maximal_forall_subset (C := {P | F.IsPreferred P})
    (fun _ hpr ↦ hpr.isComplete.mem_of_defends) hid

/-- The grounded extension is contained in the ideal extension.
Dung, Mancarella, Toni (2007), Theorem 2.1(iii). The second half of (iii) is
`AF.IsIdeal.subset_of_isPreferred`. -/
theorem IsGrounded.subset_of_isIdeal (hgr : F.IsGrounded E) (hid : F.IsIdeal E') : E ⊆ E' := by
  -- The grounded extension is contained in every complete extension (Dung 1995, Theorem 25(2)).
  exact hgr.subset_of_isComplete hid.isComplete

/-- If the intersection of all preferred extensions is admissible, then it is the ideal extension.
Dung, Mancarella, Toni (2007), Theorem 2.1(iv). -/
theorem isIdeal_sInter (hadm : F.IsAdmissible (⋂₀ {P | F.IsPreferred P})) :
    F.IsIdeal (⋂₀ {P | F.IsPreferred P}) := by
  -- The intersection is contained in every preferred extension, and contains every set that is.
  exact ⟨⟨hadm, fun _ hpr ↦ sInter_subset_of_mem hpr⟩, fun _ hS _ ↦ subset_sInter hS.2⟩

/-- An admissible set `S` is contained in every preferred extension iff no argument that attacks `S`
belongs to an admissible set. Dung, Mancarella, Toni (2007), Theorem 3.3, where admissible sets that
are contained in every preferred extension are called ideal. -/
theorem IsAdmissible.forall_isPreferred_subset_iff (hadm : F.IsAdmissible S) :
    (∀ P, F.IsPreferred P → S ⊆ P) ↔ ∀ a ∈ S⁻_F, ¬∃ T, F.IsAdmissible T ∧ a ∈ T := by
  -- An argument belongs to a preferred extension iff it belongs to an admissible set.
  have hpr : ∀ a, (∃ P ∈ {P | F.IsPreferred P}, a ∈ P) ↔ ∃ T, F.IsAdmissible T ∧ a ∈ T := by
    intro a
    constructor
    · -- "⇒": preferred extensions are admissible.
      rintro ⟨P, hP, haP⟩
      exact ⟨P, hP.isAdmissible, haP⟩
    · -- "⇐": every admissible set is contained in a preferred extension.
      rintro ⟨T, hT, haT⟩
      obtain ⟨P, hTP, hP⟩ := hT.exists_isPreferred_superset
      exact ⟨P, hP, hTP haT⟩
  -- With this, the claim is the general one for the family of all preferred extensions.
  exact (hadm.forall_subset_iff (C := {P | F.IsPreferred P}) fun _ hP ↦ hP).trans
    (forall₂_congr fun a _ ↦ not_congr (hpr a))

end AF

/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Basic
public import Krowlib.FormalArgumentation.AF.Semantics.Reduct

/-!
# The modularization and meaningless reduct principles

Modularization: an extension of `F` and an extension of the remaining framework, the reduct, can be
merged into an extension of `F`. Meaningless reduct: after accepting an extension, nothing is left
to accept.

## Main definitions

* `AF.Semantics.Modularization σ`: if `E` is an extension of `F` and `E'` is an extension of
  `F ^ E`, then `E ∪ E'` is an extension of `F`.
  Baumann, Brewka, Ulbricht (2022), Definition 6.1.
* `AF.Semantics.MeaninglessReduct σ`: if `E` is an extension of `F`, then `∅` is the only extension
  of `F ^ E`. Baumann, Brewka, Ulbricht (2022), Definition 6.6.

## Main results

* `AF.Semantics.MeaninglessReduct.modularization`: meaningless reduct implies modularization.
  Baumann, Brewka, Ulbricht (2020), Proposition 3.8.
* Admissible, complete, preferred, grounded and stable semantics satisfy modularization.
  Baumann, Brewka, Ulbricht (2022), Propositions 6.2 and 6.4.
* Preferred, grounded and stable semantics satisfy meaningless reduct.
  Baumann, Brewka, Ulbricht (2022), Proposition 6.7.
* `AF.Semantics.admissible_not_meaninglessReduct`: admissible semantics does not satisfy meaningless
  reduct. So modularization does not imply meaningless reduct.

## References

* R. Baumann, G. Brewka, M. Ulbricht, *Shedding new light on the foundations of abstract
  argumentation: Modularization and weak admissibility*, Artificial Intelligence 310 (2022).
* R. Baumann, G. Brewka, M. Ulbricht, *Comparing weak admissibility semantics to their
  Dung-style counterparts – reduct, modularization, and strong equivalence in abstract
  argumentation*, KR 2020.
-/

@[expose] public section

open Set

namespace AF.Semantics

variable {U : Type*} (σ : Semantics U)

/-! ### Definitions -/

/-- `σ` satisfies modularization: if `E` is an extension of `F` and `E'` is an extension of the
reduct `F ^ E`, then `E ∪ E'` is an extension of `F`.
Baumann, Brewka, Ulbricht (2022), Definition 6.1; Baumann, Brewka, Ulbricht (2020),
Definition 3.3. -/
def Modularization : Prop := ∀ F, ∀ E ∈ σ F, ∀ E' ∈ σ (F ^ E), E ∪ E' ∈ σ F

/-- `σ` satisfies meaningless reduct: if `E` is an extension of `F`, then the empty set is the only
extension of the reduct `F ^ E`.
Baumann, Brewka, Ulbricht (2022), Definition 6.6; Baumann, Brewka, Ulbricht (2020),
Definition 3.6. -/
def MeaninglessReduct : Prop := ∀ F, ∀ E ∈ σ F, σ (F ^ E) = {∅}

variable {σ}

/-! ### Relation between the principles -/

/-- Meaningless reduct implies modularization. Baumann, Brewka, Ulbricht (2020), Proposition 3.8. -/
theorem MeaninglessReduct.modularization (h : σ.MeaninglessReduct) : σ.Modularization := by
  intro F E hE E' hE'
  rw [h F E hE, mem_singleton_iff] at hE'
  rwa [hE', union_empty]

/-! ### Semantics satisfying meaningless reduct -/

/-- Preferred semantics satisfies meaningless reduct.
Baumann, Brewka, Ulbricht (2022), Proposition 6.7; Baumann, Brewka, Ulbricht (2020),
Proposition 3.7. -/
theorem preferred_meaninglessReduct : (preferred : Semantics U).MeaninglessReduct := by
  intro F E hpr
  -- `E` is preferred, so `∅` is the only admissible set of the reduct.
  have hcf := (IsPreferred.isAdmissible hpr).isConflictFree
  have hempty : ∀ S, (F ^ E).IsAdmissible S → S = ∅ :=
    sUnion_eq_empty.1 (hcf.isPreferred_iff_reduct.1 hpr).2
  refine Subset.antisymm (fun E' hpr' ↦ ?_) (singleton_subset_iff.2 ?_)
  · -- A preferred extension of the reduct is admissible, hence empty.
    exact hempty E' (IsPreferred.isAdmissible hpr')
  · -- `∅` is admissible, and maximal because there is no other admissible set.
    exact ⟨isAdmissible_empty, fun T hT _ ↦ (hempty T hT).subset⟩

/-- Grounded semantics satisfies meaningless reduct.
Baumann, Brewka, Ulbricht (2022), Proposition 6.7; Baumann, Brewka, Ulbricht (2020),
Proposition 3.7. -/
theorem grounded_meaninglessReduct : (grounded : Semantics U).MeaninglessReduct := by
  intro F E hgr
  -- `E` is complete, so the reduct has no unattacked arguments. Hence `∅` is complete there.
  have hcoE := IsGrounded.isComplete hgr
  have hatt := (hcoE.isAdmissible.isConflictFree.isComplete_iff_reduct.1 hcoE).2
  have hco : (F ^ E).IsComplete ∅ := ⟨isAdmissible_empty, fun a ha hdef ↦ by
    obtain ⟨b, hba⟩ := hatt a ha
    simpa using hdef b hba⟩
  -- The grounded extension of the reduct is contained in every complete extension.
  have hempty : ∀ E', (F ^ E).IsGrounded E' → E' = ∅ := fun E' hgr' ↦
    subset_empty_iff.1 (hgr'.subset_of_isComplete hco)
  obtain ⟨E', hgr'⟩ := (F ^ E).exists_isGrounded
  refine Subset.antisymm hempty (singleton_subset_iff.2 ?_)
  rwa [hempty E' hgr'] at hgr'

/-- Stable semantics satisfies meaningless reduct.
Baumann, Brewka, Ulbricht (2022), Proposition 6.7; Baumann, Brewka, Ulbricht (2020),
Proposition 3.7. -/
theorem stable_meaninglessReduct : (stable : Semantics U).MeaninglessReduct := by
  intro F E hst
  -- The reduct is the empty framework, whose only stable extension is `∅`.
  have hbot : F ^ E = ⊥ := (IsStable.isConflictFree hst).isStable_iff_reduct.1 hst
  rw [hbot]
  refine Subset.antisymm (fun E' hst' ↦ subset_empty_iff.1 (stable.subset_args ⊥ E' hst'))
    (singleton_subset_iff.2 ⟨isAdmissible_empty.isConflictFree, fun a ha ↦ ha.elim⟩)

/-- Admissible semantics does not satisfy meaningless reduct: for a single unattacked argument `a`,
`∅` is admissible, and its reduct still has the admissible set `{a}`.

The universe needs at least one element. -/
theorem admissible_not_meaninglessReduct [Nonempty U] :
    ¬(admissible : Semantics U).MeaninglessReduct := by
  obtain ⟨a⟩ := ‹Nonempty U›
  -- The framework with the single argument `a` and no attacks.
  let F : AF U := ⟨{a}, ∅, empty_subset _⟩
  intro h
  -- `{a}` is admissible in `F`, since there are no attacks.
  have ha : F.IsAdmissible {a} :=
    ⟨⟨subset_rfl, fun _ _ _ _ hab ↦ hab.elim⟩, fun _ _ _ hba ↦ hba.elim⟩
  -- `F ^ ∅ = F`, so meaningless reduct yields the contradiction `{a} = ∅`.
  have hF : admissible F = {∅} := by simpa using h F ∅ isAdmissible_empty
  have hmem : {a} ∈ admissible F := ha
  rw [hF] at hmem
  exact (singleton_nonempty a).ne_empty hmem

/-! ### Semantics satisfying modularization -/

/-- Admissible sets satisfy modularization. Baumann, Brewka, Ulbricht (2022), Proposition 6.2;
Baumann, Brewka, Ulbricht (2020), Proposition 3.4. -/
theorem admissible_modularization : (admissible : Semantics U).Modularization :=
  fun _ _ hadm _ hadm' ↦ IsAdmissible.union_reduct hadm hadm'

/-- Complete semantics satisfies modularization. Baumann, Brewka, Ulbricht (2022), Proposition 6.4;
Baumann, Brewka, Ulbricht (2020), Proposition 3.4. -/
theorem complete_modularization : (complete : Semantics U).Modularization := by
  intro F E hco E' hco'
  -- `E ∪ E'` is admissible, since admissible sets satisfy modularization.
  have hadm : F.IsAdmissible (E ∪ E') :=
    admissible_modularization F E hco.isAdmissible E' hco'.isAdmissible
  have hcf := hadm.isConflictFree
  -- No argument in `(F ^ E) ^ E' = F ^ (E ∪ E')` is unattacked, since `E'` is complete in `F ^ E`.
  have h := (hco'.isAdmissible.isConflictFree.isComplete_iff_reduct.1 hco').2
  rw [hcf.reduct_reduct] at h
  -- So `E ∪ E'` is complete by the characterization of complete extensions by the reduct.
  exact hcf.isComplete_iff_reduct.2 ⟨hcf.isAdmissible_iff_reduct.1 hadm, h⟩

/-- Preferred semantics satisfies modularization. Baumann, Brewka, Ulbricht (2022), Proposition 6.4;
Baumann, Brewka, Ulbricht (2020), Proposition 3.4. -/
theorem preferred_modularization : (preferred : Semantics U).Modularization :=
  preferred_meaninglessReduct.modularization

/-- Grounded semantics satisfies modularization. Baumann, Brewka, Ulbricht (2022), Proposition 6.4;
Baumann, Brewka, Ulbricht (2020), Proposition 3.4. -/
theorem grounded_modularization : (grounded : Semantics U).Modularization :=
  grounded_meaninglessReduct.modularization

/-- Stable semantics satisfies modularization. Baumann, Brewka, Ulbricht (2022), Proposition 6.4;
Baumann, Brewka, Ulbricht (2020), Proposition 3.4. -/
theorem stable_modularization : (stable : Semantics U).Modularization :=
  stable_meaninglessReduct.modularization

end AF.Semantics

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
Baumann, Brewka, Ulbricht (2022), Definition 6.1; Baumann, Brewka, Ulbricht (2020), Definition 3.3.

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
def Modularization : Prop := ∀ F, ∀ E ∈ σ F, ∀ E' ∈ σ (F ^ E), E ∪ E' ∈ σ F

/-- `σ` satisfies meaningless reduct: if `E` is an extension of `F`, then the empty set is the only
extension of the reduct `F ^ E`.
Baumann, Brewka, Ulbricht (2022), Definition 6.6; Baumann, Brewka, Ulbricht (2020), Definition 3.6.

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
def MeaninglessReduct : Prop := ∀ F, ∀ E ∈ σ F, σ (F ^ E) = {∅}

variable {σ}

/-! ### Relation between the principles -/

/-- Meaningless reduct implies modularization. Baumann, Brewka, Ulbricht (2020), Proposition 3.8;
stated without a number in Baumann, Brewka, Ulbricht (2022), p. 28. -/
theorem MeaninglessReduct.modularization (h : σ.MeaninglessReduct) : σ.Modularization := by
  intro F E hE E' hE'
  rw [h F E hE, mem_singleton_iff] at hE'
  rwa [hE', union_empty]

/-! ### Semantics satisfying meaningless reduct -/

/-- Preferred semantics satisfies meaningless reduct.
Baumann, Brewka, Ulbricht (2022), Proposition 6.7; Baumann, Brewka, Ulbricht (2020),
Proposition 3.7. -/
theorem preferred_meaninglessReduct : (preferred : Semantics U).MeaninglessReduct := by
  refine fun F E hpr ↦ Subset.antisymm (fun E' hpr' ↦ ?_) (singleton_subset_iff.2 ?_)
  · exact IsPreferred.eq_empty_of_reduct hpr (IsPreferred.isAdmissible hpr')
  · exact ⟨isAdmissible_empty, fun T hT _ ↦ (IsPreferred.eq_empty_of_reduct hpr hT).subset⟩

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

/-! ### Semantics satisfying modularization -/

/-- Admissible sets satisfy modularization. Baumann, Brewka, Ulbricht (2022), Proposition 6.2;
Baumann, Brewka, Ulbricht (2020), Proposition 3.4. -/
theorem admissible_modularization : (admissible : Semantics U).Modularization :=
  fun _ _ hadm _ hadm' ↦ IsAdmissible.union_reduct hadm hadm'

/-- Complete semantics satisfies modularization. Baumann, Brewka, Ulbricht (2022), Proposition 6.4;
Baumann, Brewka, Ulbricht (2020), Proposition 3.4. -/
theorem complete_modularization : (complete : Semantics U).Modularization :=
  fun _ _ hco _ hco' ↦ IsComplete.union_reduct (IsComplete.isAdmissible hco) hco'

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

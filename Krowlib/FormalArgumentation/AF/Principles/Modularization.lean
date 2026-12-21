/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Semantics.Basic
public import Krowlib.FormalArgumentation.AF.Semantics.Reduct
import Mathlib.Tactic.FinCases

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
* Admissible, complete, preferred, grounded, stable and strongly admissible semantics satisfy
  modularization. Baumann, Brewka, Ulbricht (2022), Propositions 6.2 and 6.4.
* Preferred, grounded and stable semantics satisfy meaningless reduct.
  Baumann, Brewka, Ulbricht (2022), Proposition 6.7.
* `AF.Semantics.naive_not_modularization`: naive semantics does not satisfy modularization.
  Baumann, Brewka, Ulbricht (2022), Example 6.5.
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

/-- Admissible semantics does not satisfy meaningless reduct: for a single unattacked argument `0`,
`∅` is admissible, and its reduct still has the admissible set `{0}`. -/
theorem admissible_not_meaninglessReduct :
    ¬(admissible : Semantics (Fin 1)).MeaninglessReduct := by
  intro h
  have hempty : (ofList 1 []).IsAdmissible ∅ := by decide
  have hzero : {0} ∈ admissible (ofList 1 []) := by
    rw [mem_admissible]
    decide
  -- `F ^ ∅ = F`, so meaningless reduct yields the contradiction `{0} = ∅`.
  have hF : admissible (ofList 1 []) = {∅} := by simpa using h _ ∅ hempty
  rw [hF] at hzero
  exact (singleton_nonempty 0).ne_empty hzero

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

/-- Strongly admissible semantics satisfies modularization. Baumann, Brewka, Ulbricht (2022),
Proposition 6.4.

Note: The paper uses a characterization by finitely many layers, which only holds for
finite sets. Here induction on strong defense is used instead. -/
theorem stronglyAdmissible_modularization :
    (stronglyAdmissible : Semantics U).Modularization := by
  intro F E hE E' hE'
  -- If `T` strongly defends `a` in the reduct, then `E ∪ T` strongly defends `a` in `F`.
  have key : ∀ {T a}, (F ^ E).StronglyDefends T a → a ∈ (F ^ E).args → T ⊆ (F ^ E).args →
      F.StronglyDefends (E ∪ T) a := by
    intro T a h
    induction h with
    | @intro T a D hD hdef _ ih =>
      intro ha hT
      have hsub : T \ {a} ⊆ (F ^ E).args := sdiff_subset.trans hT
      -- `a` is outside the range of `E`, in particular not in `E`.
      have haE : a ∉ E := fun h ↦ ha.2 (.inl h)
      refine ⟨E ∪ D, ?_, fun b hba ↦ ?_, ?_⟩
      · -- The defenders `E ∪ D` are in `(E ∪ T) \ {a}`.
        rintro c (hc | hc)
        · exact ⟨.inl hc, fun h ↦ haE (h ▸ hc)⟩
        · exact ⟨.inr (hD hc).1, (hD hc).2⟩
      · -- An attacker `b` of `a` is attacked by `E`, or it is in the reduct and attacked by `D`.
        by_cases hb : b ∈ E⊕_F
        · rcases hb with hbE | hbE
          · -- Case `b ∈ E`: impossible, since `a` is not attacked by `E`.
            exact (ha.2 (.inr ⟨b, hbE, hba⟩)).elim
          · -- Case `b` is attacked by `E`.
            obtain ⟨c, hc, hcb⟩ := hbE
            exact ⟨c, .inl hc, hcb⟩
        · -- Case `b` is in the reduct: the attack is in the reduct, where `D` defends `a`.
          obtain ⟨c, hc, hcb⟩ := hdef b ⟨hba, hb, ha.2⟩
          exact ⟨c, .inr hc, hcb.1⟩
      · -- Members of `E` are strongly defended by `E`, members of `D` by the induction hypothesis;
        -- both sets are contained in `(E ∪ T) \ {a}`.
        have hET : E ∪ T \ {a} ⊆ (E ∪ T) \ {a} := by
          rintro c (hc | hc)
          · exact ⟨.inl hc, fun h ↦ haE (h ▸ hc)⟩
          · exact ⟨.inr hc.1, hc.2⟩
        rintro c (hc | hc)
        · exact (hE.stronglyDefends c hc).mono (subset_union_left.trans hET)
        · exact (ih c hc (hsub (hD hc)) hsub).mono hET
  -- `E ∪ E'` consists of arguments of `F`, and it strongly defends the members of `E` and `E'`.
  refine ⟨union_subset hE.subset_args (hE'.subset_args.trans fun _ h ↦ h.1), ?_⟩
  rintro a (ha | ha)
  · exact (hE.stronglyDefends a ha).mono subset_union_left
  · exact key (hE'.stronglyDefends a ha) (hE'.subset_args ha) hE'.subset_args

/-! ### Naive semantics -/

/-- Naive semantics does not satisfy modularization: in the cycle `0 → 1 → 2 → 0`, `{0}` is naive
and `{2}` is naive in the `{0}`-reduct, but `2` attacks `0`.
Baumann, Brewka, Ulbricht (2022), Example 6.5, with the arguments `a₁, a₂, a₃` numbered
`0, 1, 2`. -/
theorem naive_not_modularization : ¬(naive : Semantics (Fin 3)).Modularization := by
  intro h
  have hzero : (ofList 3 [(0, 1), (1, 2), (2, 0)]).IsNaive {0} := by decide
  -- The only argument of the reduct is `2`, which does not attack itself.
  have hargs : (ofList 3 [(0, 1), (1, 2), (2, 0)] ^ ({0} : Set (Fin 3))).args = {2} := by
    ext x
    fin_cases x <;> simp
  have htwo : (ofList 3 [(0, 1), (1, 2), (2, 0)] ^ ({0} : Set (Fin 3))).IsNaive {2} :=
    ⟨⟨hargs.ge, by simp⟩, fun T hT _ ↦ hT.subset_args.trans hargs.le⟩
  -- Modularization yields that `{0, 2}` is naive, but it is not conflict-free.
  have hunion : (ofList 3 [(0, 1), (1, 2), (2, 0)]).IsNaive ({0} ∪ {2}) := h _ {0} hzero {2} htwo
  exact absurd hunion (by decide)

end AF.Semantics

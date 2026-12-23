/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Naive
public import Krowlib.FormalArgumentation.AF.Classes.Finitary
public import Krowlib.FormalArgumentation.AF.Semantics.Stable
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Stage extensions

## Main definitions

* `AF.IsStage F E`: `E` is a conflict-free set whose range `E ∪ E⁺` is maximal among the ranges of
  conflict-free sets. Verheij (1996), Definition 3(3).

## Main results

* `AF.IsStage.isNaive`: every stage extension is naive. Gaggl, Woltran (2011), Equation (1).
* `AF.IsStable.isStage`: every stable extension is a stage extension.
  Gaggl, Woltran (2011), Equation (1).
* `AF.isStable_iff_isStage_and_range_eq_args`: the stable extensions are the stage extensions whose
  range is the set of all arguments. Verheij (1996), Corollary 2.
* `AF.isStage_iff_isStable`: if some stable extension exists, the stage and the stable extensions
  coincide.
* `AF.exists_isStage`: a stage extension exists if there is no infinite sequence of naive extensions
  with strictly increasing ranges.
* `AF.IsFinitary.exists_isStage`: every finitary framework has a stage extension.
  Baumann, Spanring (2015), Theorem 14.
* `AF.IsFinite.exists_isStage`: every finite framework has a stage extension.

## References

* B. Verheij, *Two approaches to dialectical argumentation: admissible sets and argumentation
  stages*, NAIC 1996.
* S. A. Gaggl, S. Woltran, *Strong equivalence for argumentation semantics based on conflict-free
  sets*, ECSQARU 2011.
* R. Baumann, C. Spanring, *Infinite argumentation frameworks: on the existence and uniqueness of
  extensions*, in: Advances in Knowledge Representation, Logic Programming, and Abstract
  Argumentation, LNAI 9060 (2015).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {E : Set U}

/-- `E` is a stage extension of `F`: a conflict-free set whose range `E⊕_F = E ∪ E⁺_F` is maximal
(with respect to set inclusion) among the ranges of conflict-free sets.
Verheij (1996), Definition 3(3); in this form Gaggl, Woltran (2011), Definition 2.

Deviation: Verheij defines a stage as a pair of the undefeated arguments `E` and some of the
arguments `D ⊆ E⁺_F` that `E` attacks. In a stage with maximal range `D = E⁺_F`, so a stage
extension is given by `E`. -/
def IsStage (E : Set U) : Prop := MaximalFor F.IsConflictFree F.range E

variable {F}

/-- Every stage extension is conflict-free. This is the first part of the definition, as a lemma so
that proofs can refer to it by name. -/
theorem IsStage.isConflictFree (hstg : F.IsStage E) : F.IsConflictFree E := hstg.prop

/-- Every stage extension is a naive extension. Gaggl, Woltran (2011), Equation (1). -/
theorem IsStage.isNaive (hstg : F.IsStage E) : F.IsNaive E := by
  -- Let `T` be a conflict-free set with `E ⊆ T`, and let `a ∈ T`.
  refine ⟨hstg.isConflictFree, fun T hT hET a haT ↦ ?_⟩
  -- `a ∈ T ⊆ T⊕ ⊆ E⊕` by maximality of the range of `E`, so `a ∈ E` or `a ∈ E⁺`.
  rcases hstg.2 hT (range_mono hET) (Or.inl haT) with haE | ⟨b, hb, hba⟩
  · exact haE
  · -- `b ∈ E ⊆ T` attacks `a ∈ T`: a conflict inside `T`.
    exact absurd hba (hT.not_attacks b (hET hb) a haT)

/-! ### Relation to stable extensions -/

/-- Every stable extension is a stage extension. Gaggl, Woltran (2011), Equation (1). -/
theorem IsStable.isStage (hst : F.IsStable E) : F.IsStage E := by
  -- The range of `E` is the set of all arguments, so it contains every other range.
  refine ⟨hst.isConflictFree, fun T hT _ ↦ ?_⟩
  rw [hst.range_eq_args]
  exact range_subset_args hT.subset_args

/-- The stable extensions of `F` are the stage extensions whose range is the set of all arguments.
Verheij (1996), Corollary 2. -/
theorem isStable_iff_isStage_and_range_eq_args :
    F.IsStable E ↔ F.IsStage E ∧ E⊕_F = F.args := by
  constructor
  · -- "⇒": a stable extension is a stage extension, and its range is the set of all arguments.
    exact fun hst ↦ ⟨hst.isStage, hst.range_eq_args⟩
  · -- "⇐": an argument outside `E` is in the range of `E`, so `E` attacks it.
    rintro ⟨hstg, hrange⟩
    refine ⟨hstg.isConflictFree, fun a ha haE ↦ ?_⟩
    rw [← hrange] at ha
    exact ha.resolve_left haE

/-- If `F` has at least one stable extension, then the stage extensions of `F` are exactly its
stable extensions. This is the counterpart of `AF.isSemiStable_iff_isStable` for stage
extensions. -/
theorem isStage_iff_isStable (h : ∃ S, F.IsStable S) : F.IsStage E ↔ F.IsStable E := by
  constructor
  · -- "⇒": let `S` be a stable extension. Its range is the set of all arguments, so it contains the
    -- range of `E`.
    intro hstg
    obtain ⟨S, hS⟩ := h
    have hsub : E⊕_F ⊆ F.args := range_subset_args hstg.isConflictFree.subset_args
    have hES : E⊕_F ⊆ S⊕_F := by rwa [hS.range_eq_args]
    -- By maximality the range of `E` contains the range of `S`, so it is the set of all arguments.
    have hSE : S⊕_F ⊆ E⊕_F := hstg.2 hS.isConflictFree hES
    rw [hS.range_eq_args] at hSE
    exact isStable_iff_isStage_and_range_eq_args.2 ⟨hstg, hsub.antisymm hSE⟩
  · -- "⇐": every stable extension is a stage extension.
    exact IsStable.isStage

/-! ### Existence -/

/-- If `F` does not have an infinite sequence of naive extensions with strictly increasing ranges,
then it has at least one stage extension. The proof is the same as for semi-stable extensions, see
`AF.exists_isSemiStable`. -/
theorem exists_isStage
    (hseq : ¬∃ Q : ℕ → Set U, (∀ n, F.IsNaive (Q n)) ∧ StrictMono fun n ↦ (Q n)⊕_F) :
    ∃ E, F.IsStage E := by
  -- Suppose there is no stage extension; we construct a sequence contradicting `hseq`.
  by_contra hno
  apply hseq
  -- For every naive extension `P` there is a naive extension `P'` with a larger range.
  have hstep : ∀ P : {P // F.IsNaive P}, ∃ P' : {P // F.IsNaive P}, P.val⊕_F ⊂ P'.val⊕_F := by
    rintro ⟨P, hP⟩
    -- `P` is not a stage extension, so there is a conflict-free set `T` with a larger range.
    obtain ⟨T, hT, hPT, hTP⟩ : ∃ T, F.IsConflictFree T ∧ P⊕_F ⊆ T⊕_F ∧ ¬T⊕_F ⊆ P⊕_F := by
      by_contra h
      push Not at h
      exact hno ⟨P, hP.isConflictFree, h⟩
    -- A naive `P' ⊇ T` has at least the range of `T`, hence a larger range than `P`.
    obtain ⟨P', hTP', hP'⟩ := hT.exists_isNaive_superset
    have hrange : T⊕_F ⊆ P'⊕_F := range_mono hTP'
    exact ⟨⟨P', hP'⟩, hPT.trans hrange, fun h ↦ hTP (hrange.trans h)⟩
  -- Repeating this step, starting with an arbitrary naive extension, gives the sequence.
  choose next hnext using hstep
  obtain ⟨P, hP⟩ := F.exists_isNaive
  let Q : ℕ → {P // F.IsNaive P} := fun n ↦ next^[n] ⟨P, hP⟩
  refine ⟨fun n ↦ (Q n).val, fun n ↦ (Q n).property, strictMono_nat_of_lt_succ fun n ↦ ?_⟩
  -- The range grows from each member to the next, since `Q (n + 1) = next (Q n)`.
  simpa only [Q, Function.iterate_succ_apply'] using hnext (Q n)

/-- Every finitary framework has a stage extension. Baumann, Spanring (2015), Theorem 14, second
part. -/
theorem IsFinitary.exists_isStage (hfin : F.IsFinitary) : ∃ E, F.IsStage E :=
  -- Some conflict-free set has a maximal range among the conflict-free sets, by compactness; the
  -- empty set is conflict-free.
  hfin.exists_maximalFor_range isClosed_isConflictFree ⟨∅, isAdmissible_empty.isConflictFree⟩

/-- Every finite framework has at least one stage extension. -/
theorem IsFinite.exists_isStage (hfin : F.IsFinite) : ∃ E, F.IsStage E :=
  -- Finite frameworks are finitary.
  hfin.isFinitary.exists_isStage

end AF

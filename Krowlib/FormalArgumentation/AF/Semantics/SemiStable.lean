/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Klein
-/
module

public import Krowlib.FormalArgumentation.AF.Classes.Finitary
public import Krowlib.FormalArgumentation.AF.Semantics.Stable
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Semi-stable extensions

## Main definitions

* `AF.IsSemiStable F E`: `E` is a complete extension whose range `E ∪ E⁺` is maximal among the
  ranges of complete extensions. Caminada (2006), Definition 4.

## Main results

* `AF.IsSemiStable.isComplete`: every semi-stable extension is complete.
* `AF.IsSemiStable.isPreferred`: every semi-stable extension is preferred.
  Caminada (2006), Theorem 2.
* `AF.isSemiStable_iff_maximalFor_isAdmissible`: semi-stable extensions are also the admissible sets
  with maximal range. Caminada (2006), Proposition 3.
* `AF.IsStable.isSemiStable`: every stable extension is semi-stable. Caminada (2006), Theorem 1.
* `AF.isSemiStable_iff_isStable`: if some stable extension exists, the semi-stable and the stable
  extensions coincide. Caminada (2006), Theorem 3.
* `AF.exists_isSemiStable`: a semi-stable extension exists if there is no infinite sequence of
  preferred extensions with strictly increasing ranges. Caminada, Verheij (2010), Theorem 1.
* `AF.IsFinitary.exists_isSemiStable`: every finitary framework has a semi-stable extension.
  Weydert (2011), Theorem 5.1; Baumann, Spanring (2015), Theorem 14.
* `AF.IsFinite.exists_isSemiStable`: every finite framework has a semi-stable extension.

## References

* M. Caminada, *Semi-stable semantics*, COMMA 2006.
* M. Caminada, B. Verheij, *On the existence of semi-stable extensions*, BNAIC 2010.
* E. Weydert, *Semi-stable extensions for infinite frameworks*, BNAIC 2011.
* R. Baumann, C. Spanring, *Infinite argumentation frameworks: on the existence and uniqueness of
  extensions*, in: Advances in Knowledge Representation, Logic Programming, and Abstract
  Argumentation, LNAI 9060 (2015).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {E : Set U}

/-- `E` is a semi-stable extension of `F`: a complete extension whose range `E⊕_F = E ∪ E⁺_F`
is maximal (with respect to set inclusion) among the ranges of complete extensions.
Caminada (2006), Definition 4.

Deviation: the paper assumes `F` to be finite; here it is arbitrary. For infinite frameworks
semi-stable extensions need not exist. -/
def IsSemiStable (E : Set U) : Prop := MaximalFor F.IsComplete F.range E

variable {F}

/-- Every semi-stable extension is complete. This is the first part of the definition, as a lemma so
that proofs can refer to it by name. -/
theorem IsSemiStable.isComplete (hss : F.IsSemiStable E) : F.IsComplete E := hss.prop

/-- Every semi-stable extension is a preferred extension. Caminada (2006), Theorem 2.

Deviation: the paper defines preferred extensions as maximal complete extensions and compares `E`
with a larger complete extension. Here preferred means maximal admissible (Dung (1995),
Definition 7), so a larger admissible set `T` is first extended to a preferred, hence complete,
extension `P ⊇ T` (Dung (1995), Theorem 11(2) and Theorem 25(1)). -/
theorem IsSemiStable.isPreferred (hss : F.IsSemiStable E) : F.IsPreferred E := by
  refine ⟨hss.isComplete.isAdmissible, fun T hT hET a haT ↦ ?_⟩
  -- Extend the admissible `T ⊇ E` to a preferred, hence complete, extension `P ⊇ T`.
  obtain ⟨P, hTP, hP⟩ := hT.exists_isPreferred_superset
  have hEP := hET.trans hTP
  -- `a ∈ P ⊆ P⊕ ⊆ E⊕` by maximality of the range of `E`, so `a ∈ E` or `a ∈ E⁺`.
  rcases hss.2 hP.isComplete (range_mono hEP) (Or.inl (hTP haT)) with haE | ⟨b, hb, hba⟩
  · exact haE
  · -- `b ∈ E ⊆ P` attacks `a ∈ P`: a conflict inside `P`.
    exact absurd hba (hP.isAdmissible.isConflictFree.not_attacks b (hEP hb) a (hTP haT))

/-- The semi-stable extensions are the admissible sets whose range is maximal among the ranges of
admissible sets. Caminada (2006), Proposition 3.

The paper's proof of "⇒" has a gap: it treats any admissible set `T` with a larger range as
complete, although this is only shown for sets with maximal range. We extend `T` to a preferred,
hence complete, extension instead, which also works for infinite frameworks. -/
theorem isSemiStable_iff_maximalFor_isAdmissible :
    F.IsSemiStable E ↔ MaximalFor F.IsAdmissible F.range E := by
  constructor
  · -- "⇒": let `T` be admissible with a larger range than `E`, and extend it to a preferred, hence
    -- complete, extension `P ⊇ T`.
    refine fun hss ↦ ⟨hss.isComplete.isAdmissible, fun T hT hET ↦ ?_⟩
    obtain ⟨P, hTP, hP⟩ := hT.exists_isPreferred_superset
    -- Then `T⊕ ⊆ P⊕ ⊆ E⊕` by maximality of the range of `E`.
    exact (range_mono hTP).trans (hss.2 hP.isComplete (hET.trans (range_mono hTP)))
  · -- "⇐": complete extensions are admissible, so the range of `E` is also maximal among theirs. It
    -- remains to show that `E` contains every argument `a` it defends.
    intro hmax
    refine ⟨⟨hmax.1, fun a ha hdef ↦ ?_⟩, fun T hT hET ↦ hmax.2 hT.isAdmissible hET⟩
    -- `E ∪ {a}` is admissible by the Fundamental Lemma.
    have hadm := (fundamental_lemma hmax.1 ha hdef hdef).1
    -- So `a` is in the range of `E` by maximality, i.e. `a ∈ E` or `a ∈ E⁺`.
    rcases hmax.2 hadm (range_mono subset_union_left) (Or.inl (Or.inr rfl)) with haE | ⟨b, hb, hba⟩
    · exact haE
    · -- `b ∈ E` attacks `a`: a conflict inside `E ∪ {a}`.
      exact absurd hba (hadm.isConflictFree.not_attacks b (Or.inl hb) a (Or.inr rfl))

/-! ### Relation to stable extensions -/

/-- Every stable extension is a semi-stable extension. Caminada (2006), Theorem 1. -/
theorem IsStable.isSemiStable (hst : F.IsStable E) : F.IsSemiStable E := by
  -- Unfold the definition. The goal becomes: `E` is complete, and for every complete `E'`,
  -- `E⊕ ⊆ E'⊕` implies `E'⊕ ⊆ E⊕`.
  unfold IsSemiStable MaximalFor
  constructor
  -- Part 1: `E` is a preferred and therefore a complete extension.
  · exact hst.isPreferred.isComplete
  -- Part 2: the range of `E` is maximal.
  · intro E' hco' _hsub
    -- The assumption `_hsub : E⊕ ⊆ E'⊕` is not needed: the range of `E` is all of `F.args`,
    -- so it contains the range of every complete extension.
    rw [hst.range_eq_args]
    show E'⊕_F ⊆ F.args
    -- Take an arbitrary `a` in the range of `E'` and show that `a` is an argument.
    intro a ha
    -- The range of `E'` is `E' ∪ E'⁺`, so `a ∈ E'` or `a` is attacked by `E'`.
    unfold AF.range at ha
    rw [Set.mem_union] at ha
    cases ha with
    | inl haE' =>
      -- Case `a ∈ E'`: `E'` is complete, hence conflict-free, hence a subset of `F.args`.
      have hadm' : F.IsAdmissible E' := hco'.isAdmissible
      have hcf' : F.IsConflictFree E' := hadm'.isConflictFree
      have hsubArgs : E' ⊆ F.args := hcf'.subset_args
      exact hsubArgs haE'
    | inr haAtt =>
      -- Case `a ∈ E'⁺`: some `b ∈ E'` attacks `a`.
      -- (`AF.mem_attacked` is the lemma from `Krowlib.FormalArgumentation.AF.Basic`,
      -- not the field of `IsStable`.)
      rw [AF.mem_attacked] at haAtt
      obtain ⟨b, hbE', hba⟩ := haAtt
      -- `b` attacks `a` means `(b, a) ∈ F.att`.
      have hatt : (b, a) ∈ F.att := hba
      -- Attacks only hold between arguments: `F.att ⊆ F.args ×ˢ F.args`.
      have hpair : (b, a) ∈ F.args ×ˢ F.args := F.att_subset hatt
      -- The second component of the pair is `a`.
      exact hpair.2

/-- If `F` has at least one stable extension, then the semi-stable extensions of `F` are exactly
its stable extensions. Caminada (2006), Theorem 3. -/
theorem isSemiStable_iff_isStable (h : ∃ S, F.IsStable S) :
    F.IsSemiStable E ↔ F.IsStable E := by
  constructor
  -- "⇒": semi-stable extensions are stable, using the given stable extension `S`.
  · intro hss
    obtain ⟨S, hS⟩ := h
    -- Unfold semi-stability: `E` is complete, and its range is maximal among complete extensions.
    unfold IsSemiStable MaximalFor at hss
    obtain ⟨hco, hmax⟩ := hss
    -- `E` is conflict-free, since it is complete.
    have hadm : F.IsAdmissible E := hco.isAdmissible
    have hcf : F.IsConflictFree E := hadm.isConflictFree
    -- The stable extension `S` is complete, and its range is the set of all arguments.
    have hcoS : F.IsComplete S := hS.isPreferred.isComplete
    have hrangeS : S⊕_F = F.args := hS.range_eq_args
    -- The range of `E` is contained in the range of `S`, because the latter is all of `F.args`.
    have hES : E⊕_F ⊆ S⊕_F := by
      rw [hrangeS]
      exact range_subset_args hcf.subset_args
    -- By maximality of the range of `E`, also the range of `S` is contained in the range of `E`.
    have hSE : S⊕_F ⊆ E⊕_F := hmax hcoS hES
    -- So every argument lies in the range of `E`.
    have hargs : F.args ⊆ E⊕_F := by
      rw [← hrangeS]
      exact hSE
    -- Now we show that `E` is stable.
    constructor
    -- Part 1: `E` is conflict-free.
    · exact hcf
    -- Part 2: `E` attacks every argument outside `E`.
    · intro a ha haE
      -- `a` is an argument, so it lies in the range `E ∪ E⁺` of `E`.
      have haRange : a ∈ E⊕_F := hargs ha
      unfold AF.range at haRange
      rw [Set.mem_union] at haRange
      cases haRange with
      | inl haE' =>
        -- Case `a ∈ E`: impossible, since `a ∉ E`.
        exact absurd haE' haE
      | inr haAtt =>
        -- Case `a ∈ E⁺`: this is what we want.
        exact haAtt
  -- "⇐": stable extensions are semi-stable (Theorem 1).
  · intro hst
    exact hst.isSemiStable

/-! ### Existence -/

/-- If `F` does not have an infinite sequence of preferred extensions with strictly increasing
ranges, then it has at least one semi-stable extension. Caminada, Verheij (2010), Theorem 1. -/
theorem exists_isSemiStable
    (hseq : ¬∃ Q : ℕ → Set U, (∀ n, F.IsPreferred (Q n)) ∧ StrictMono fun n ↦ (Q n)⊕_F) :
    ∃ E, F.IsSemiStable E := by
  -- Suppose there is no semi-stable extension; we construct a sequence contradicting `hseq`.
  by_contra hno
  apply hseq
  -- For every preferred extension `P` there is a preferred extension `P'` with a larger range.
  have hstep : ∀ P : {P // F.IsPreferred P}, ∃ P' : {P // F.IsPreferred P},
      P.val⊕_F ⊂ P'.val⊕_F := by
    rintro ⟨P, hP⟩
    -- `P` is not semi-stable, so there is an admissible set `T` with a larger range.
    obtain ⟨T, hT, hPT, hTP⟩ : ∃ T, F.IsAdmissible T ∧ P⊕_F ⊆ T⊕_F ∧ ¬T⊕_F ⊆ P⊕_F := by
      by_contra h
      push Not at h
      exact hno ⟨P, isSemiStable_iff_maximalFor_isAdmissible.2 ⟨hP.isAdmissible, h⟩⟩
    -- A preferred `P' ⊇ T` has at least the range of `T`, hence a larger range than `P`.
    obtain ⟨P', hTP', hP'⟩ := hT.exists_isPreferred_superset
    have hrange : T⊕_F ⊆ P'⊕_F := range_mono hTP'
    exact ⟨⟨P', hP'⟩, hPT.trans hrange, fun h ↦ hTP (hrange.trans h)⟩
  -- Repeating this step, starting with an arbitrary preferred extension, gives the sequence.
  choose next hnext using hstep
  obtain ⟨P, hP⟩ := F.exists_isPreferred
  let Q : ℕ → {P // F.IsPreferred P} := fun n ↦ next^[n] ⟨P, hP⟩
  refine ⟨fun n ↦ (Q n).val, fun n ↦ (Q n).property, strictMono_nat_of_lt_succ fun n ↦ ?_⟩
  -- The range grows from each member to the next, since `Q (n + 1) = next (Q n)`.
  simpa only [Q, Function.iterate_succ_apply'] using hnext (Q n)

/-- Every finitary framework has a semi-stable extension. Weydert (2011), Theorem 5.1;
Baumann, Spanring (2015), Theorem 14, first part. -/
theorem IsFinitary.exists_isSemiStable (hfin : F.IsFinitary) : ∃ E, F.IsSemiStable E := by
  -- Some admissible set has a maximal range among the admissible sets, by compactness; the empty
  -- set is admissible.
  obtain ⟨E, hE⟩ := hfin.exists_maximalFor_range hfin.isClosed_isAdmissible ⟨∅, isAdmissible_empty⟩
  -- These are the semi-stable extensions.
  exact ⟨E, isSemiStable_iff_maximalFor_isAdmissible.2 hE⟩

/-- Every finite framework has at least one semi-stable extension. -/
theorem IsFinite.exists_isSemiStable (hfin : F.IsFinite) : ∃ E, F.IsSemiStable E :=
  -- Finite frameworks are finitary.
  hfin.isFinitary.exists_isSemiStable

end AF

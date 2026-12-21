/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Preferred
public import Krowlib.FormalArgumentation.AF.Semantics.SemiStable

/-!
# Stable extensions

## Main definitions

* `AF.IsStable F E`: `E` is conflict-free and attacks every argument outside `E`.
  Dung (1995), Definition 13.

## Main results

* `AF.isStable_iff`: `E` is stable iff `E` is the set of arguments not attacked by `E`.
  Dung (1995), Lemma 14.
* `AF.IsStable.isPreferred`: every stable extension is preferred. Dung (1995), Lemma 15.
* `AF.IsStable.isComplete`: every stable extension is complete.
* `AF.IsStable.range_eq_args`: the range of a stable extension is the set of all arguments.
* `AF.IsStable.isSemiStable`: every stable extension is semi-stable. Caminada (2006), Theorem 1.
* `AF.IsSemiStable.isStable`: if some stable extension exists, every semi-stable extension is
  stable.
* `AF.isSemiStable_iff_isStable`: if some stable extension exists, the semi-stable and the stable
  extensions coincide. Caminada (2006), Theorem 3.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
* M. Caminada, *Semi-stable semantics*, COMMA 2006.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {E : Set U}

/-- `E` is a stable extension of `F`: conflict-free, and it attacks each argument which does not
belong to it. Dung (1995), Definition 13. -/
structure IsStable (E : Set U) : Prop where
  /-- `E` is conflict-free. -/
  isConflictFree : F.IsConflictFree E
  /-- `E` attacks each argument which does not belong to `E`. -/
  mem_attacked : ∀ a ∈ F.args, a ∉ E → a ∈ E⁺_F

variable {F}

/-- `E` is a stable extension iff `E = {a | a is not attacked by E}`, with `a` ranging over the
arguments of `F`. Dung (1995), Lemma 14.

The paper states this without proof. -/
theorem isStable_iff : F.IsStable E ↔ E = {a ∈ F.args | a ∉ E⁺_F} := by
  constructor
  · intro hst
    ext a
    constructor
    · -- Members are arguments, and not attacked since `E` is conflict-free.
      intro haE
      refine ⟨hst.isConflictFree.subset_args haE, ?_⟩
      rintro ⟨b, hbE, hba⟩
      exact hst.isConflictFree.not_attacks b hbE a haE hba
    · -- An argument outside `E` would be attacked by `E`.
      rintro ⟨ha, hna⟩
      by_contra haE
      exact hna (hst.mem_attacked a ha haE)
  · intro h
    have mem : ∀ a, a ∈ E ↔ a ∈ F.args ∧ a ∉ E⁺_F := Set.ext_iff.1 h
    refine ⟨⟨fun a ha ↦ ((mem a).1 ha).1, ?_⟩, ?_⟩
    · -- If `a ∈ E` attacked `b ∈ E`, then `b` would be attacked by `E`.
      intro a ha b hb hab
      exact ((mem b).1 hb).2 ⟨a, ha, hab⟩
    · -- An argument outside `E` is attacked by `E`, otherwise it would belong to `E`.
      intro a ha haE
      by_contra hna
      exact haE ((mem a).2 ⟨ha, hna⟩)

/-- Every stable extension is a preferred extension. Dung (1995), Lemma 15.

The paper only calls this clear. -/
theorem IsStable.isPreferred (hst : F.IsStable E) : F.IsPreferred E := by
  have hcf := hst.isConflictFree
  -- `E` is admissible: every attacker `b` of a member lies outside `E`, so `E` attacks it.
  have hadm : F.IsAdmissible E := ⟨hcf, fun a ha b hba ↦
    hst.mem_attacked b (F.att_subset hba).1 fun hb ↦ hcf.not_attacks b hb a ha hba⟩
  -- `E` is maximal: a member of a larger admissible `T` outside `E` is attacked from `E ⊆ T`.
  refine ⟨hadm, fun T hT hET a haT ↦ ?_⟩
  by_contra haE
  obtain ⟨b, hb, hba⟩ := hst.mem_attacked a (hT.isConflictFree.subset_args haT) haE
  exact hT.isConflictFree.not_attacks b (hET hb) a haT hba

/-- Every stable extension is a complete extension: it is preferred (Dung (1995), Lemma 15), and
preferred extensions are complete (Dung (1995), Theorem 25(1)). -/
theorem IsStable.isComplete (hst : F.IsStable E) : F.IsComplete E :=
  hst.isPreferred.isComplete

/-- The range of a stable extension is the set of all arguments of `F`. This is used to compare
stable with semi-stable extensions, and for the reduct. -/
theorem IsStable.range_eq_args (hst : F.IsStable E) : E⊕_F = F.args := by
  -- Members of `E` are arguments, and only arguments are attacked.
  have h₁ : E⊕_F ⊆ F.args := by
    rintro a (haE | ⟨b, -, hba⟩)
    · exact hst.isConflictFree.subset_args haE
    · exact (F.att_subset hba).2
  -- An argument is in `E` or, by stability, attacked by `E`.
  have h₂ : F.args ⊆ E⊕_F := by
    intro a ha
    unfold AF.range
    unfold AF.attacked
    by_cases haE : a ∈ E
    · exact Or.inl haE
    · exact Or.inr (hst.mem_attacked a ha haE)
  exact Subset.antisymm h₁ h₂


/-- Every stable extension is a semi-stable extension. Caminada (2006), Theorem 1. -/
theorem IsStable.isSemiStable (hst : F.IsStable E) : F.IsSemiStable E := by
  -- Unfold the definition. The goal becomes: `E` is complete, and for every complete `E'`,
  -- `E⊕ ⊆ E'⊕` implies `E'⊕ ⊆ E⊕`.
  unfold IsSemiStable MaximalFor
  constructor
  -- Part 1: `E` is a complete extension.
  · exact hst.isComplete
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

/-- If `F` has a stable extension `S`, then every semi-stable extension `E` of `F` is stable.
This is used for `AF.isSemiStable_iff_isStable`. -/
theorem IsSemiStable.isStable {S : Set U} (hss : F.IsSemiStable E) (hS : F.IsStable S) :
    F.IsStable E := by
  -- Unfold semi-stability: `E` is complete, and its range is maximal among complete extensions.
  unfold IsSemiStable MaximalFor at hss
  obtain ⟨hco, hmax⟩ := hss
  -- `E` is conflict-free, since it is complete.
  have hadm : F.IsAdmissible E := hco.isAdmissible
  have hcf : F.IsConflictFree E := hadm.isConflictFree
  -- The stable extension `S` is complete, and its range is the set of all arguments.
  have hcoS : F.IsComplete S := hS.isComplete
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

/-- If `F` has at least one stable extension, then the semi-stable extensions of `F` are exactly
its stable extensions. Caminada (2006), Theorem 3.

Deviation: the paper states this as an equality `SE = SSE` of (finite) sets of extensions; here it
is stated for each set `E`, and no finiteness is needed. -/
theorem isSemiStable_iff_isStable (h : ∃ S, F.IsStable S) :
    F.IsSemiStable E ↔ F.IsStable E := by
  constructor
  -- "⇒": semi-stable extensions are stable, using the given stable extension `S`.
  · intro hss
    obtain ⟨S, hS⟩ := h
    exact hss.isStable hS
  -- "⇐": stable extensions are semi-stable (Theorem 1).
  · intro hst
    exact hst.isSemiStable

end AF

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Preferred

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

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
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

end AF

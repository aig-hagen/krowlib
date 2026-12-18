/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Reduct
public import Krowlib.FormalArgumentation.AF.Semantics.Grounded
public import Krowlib.FormalArgumentation.AF.Semantics.Stable

/-!
# Semantics and the reduct

How conflict-freeness, defense and the classical semantics relate to the reduct `F ^ E`. Two
questions are answered for a set `E`: which property of the reduct makes `E` an extension of `F`,
and how do extensions of the reduct combine with `E` to extensions of `F`.

## Main results

* `AF.defends_iff_reduct`, `AF.IsConflictFree.union_reduct`, `AF.IsConflictFree.reduct_reduct`:
  basic properties of the reduct. Baumann, Brewka, Ulbricht (2022), Proposition 3.3(2)–(4).
* `AF.IsConflictFree.isStable_iff_reduct`, `AF.IsConflictFree.isAdmissible_iff_reduct`,
  `AF.IsConflictFree.isPreferred_iff_reduct`, `AF.IsConflictFree.isComplete_iff_reduct`:
  characterizations of the semantics by the reduct.
  Baumann, Brewka, Ulbricht (2022), Proposition 6.3(1)–(4).
* `AF.IsAdmissible.union_reduct`, `AF.IsComplete.union_reduct`: an admissible set and an admissible
  (complete) set of its reduct together are admissible (complete).
* `AF.IsAdmissible.of_union`: the converse for admissible sets.

## References

* R. Baumann, G. Brewka, M. Ulbricht, *Shedding new light on the foundations of abstract
  argumentation: Modularization and weak admissibility*, Artificial Intelligence 310 (2022).
* R. Baumann, G. Brewka, M. Ulbricht, *Comparing weak admissibility semantics to their
  Dung-style counterparts – reduct, modularization, and strong equivalence in abstract
  argumentation*, KR 2020.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} {F : AF U} {E E' : Set U}

/-! ### Conflict-freeness and defense -/

/-- If `E` does not attack `E'`, then `E` defends `E'` iff no attacker of `E'` occurs in `F ^ E`.
Baumann, Brewka, Ulbricht (2022), Proposition 3.3(2).

Deviation: the paper also assumes `E'` to be conflict-free, which is not needed, and `F` to be
finite; here it is arbitrary. Baumann, Brewka, Ulbricht (2020), Proposition 3.1(2) assumes `E ∪ E'`
to be conflict-free instead. -/
theorem defends_iff_reduct (hEE' : ∀ b ∈ E', b ∉ E⁺_F) :
    (∀ a ∈ E', F.Defends E a) ↔ ∀ b ∈ E'⁻_F, b ∉ (F ^ E).args := by
  constructor
  · rintro hdef b ⟨a, ha, hba⟩ hb
    exact hb.2 (.inr (hdef a ha b hba))
  · intro h a ha b hba
    by_contra hb
    refine h b ⟨a, ha, hba⟩ ⟨(F.att_subset hba).1, ?_⟩
    rintro (hbE | hbE)
    · exact hEE' a ha ⟨b, hbE, hba⟩
    · exact hb hbE

/-- If `E` and `E'` are conflict-free, `E'` does not attack `E`, and `E'` is a set of arguments of
`F ^ E`, then `E ∪ E'` is conflict-free. Baumann, Brewka, Ulbricht (2022), Proposition 3.3(3);
Baumann, Brewka, Ulbricht (2020), Proposition 3.1(3).

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
theorem IsConflictFree.union_reduct (hcf : F.IsConflictFree E) (hcf' : F.IsConflictFree E')
    (hE'E : ∀ a ∈ E, a ∉ E'⁺_F) (hE' : E' ⊆ (F ^ E).args) : F.IsConflictFree (E ∪ E') := by
  refine ⟨union_subset hcf.subset_args hcf'.subset_args, ?_⟩
  rintro a (ha | ha) b (hb | hb) hab
  · exact hcf.not_attacks a ha b hb hab
  · exact (hE' hb).2 (.inr ⟨a, ha, hab⟩)
  · exact hE'E b hb ⟨a, ha, hab⟩
  · exact hcf'.not_attacks a ha b hb hab

/-- If `E ∪ E'` is conflict-free, then the iterated reduct by `E` and `E'` is the reduct by
`E ∪ E'`.
Baumann, Brewka, Ulbricht (2022), Proposition 3.3(4), second part; Baumann, Brewka, Ulbricht (2020),
Proposition 3.1(4), second part. The first part is `AF.reduct_union_le`.

Deviation: the papers assume `E` and `E'` to be disjoint, which is not needed, and `F` to be finite;
here it is arbitrary. -/
theorem IsConflictFree.reduct_reduct (hcf : F.IsConflictFree (E ∪ E')) :
    (F ^ E) ^ E' = F ^ (E ∪ E') := by
  -- Arguments outside both ranges on the left are outside the range of `E ∪ E'`.
  have key : ∀ a, a ∉ E⊕_F → a ∉ E'⊕_(F ^ E) → a ∉ (E ∪ E')⊕_F := by
    rintro a haE haE' ((h | h) | ⟨b, hb | hb, hba⟩)
    · exact haE (.inl h)
    · exact haE' (.inl h)
    · exact haE (.inr ⟨b, hb, hba⟩)
    · -- `b ∈ E'` attacks `a`. As `E ∪ E'` is conflict-free, `b` occurs in `F ^ E`, or `b ∈ E`.
      refine haE' (.inr ⟨b, hb, hba, ?_, haE⟩)
      rintro (hbE | ⟨c, hc, hcb⟩)
      · exact haE (.inr ⟨b, hbE, hba⟩)
      · exact hcf.not_attacks c (.inl hc) b (.inr hb) hcb
  have hle : (F ^ E) ^ E' ≤ F ^ (E ∪ E') := by
    refine ⟨fun a ha ↦ ⟨ha.1.1, key a ha.1.2 ha.2⟩, fun ⟨a, b⟩ hab ↦ ?_⟩
    exact ⟨hab.1.1, key a hab.1.2.1 hab.2.1, key b hab.1.2.2 hab.2.2⟩
  exact hle.antisymm reduct_union_le

/-! ### Stable, admissible and complete extensions in terms of the reduct -/

/-- A conflict-free set `E` is stable iff `F ^ E` is the empty framework.
Baumann, Brewka, Ulbricht (2022), Proposition 6.3(1); Baumann, Brewka, Ulbricht (2020),
Proposition 3.2(1).

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
theorem IsConflictFree.isStable_iff_reduct (hcf : F.IsConflictFree E) :
    F.IsStable E ↔ F ^ E = ⊥ := by
  constructor
  · intro hst
    have hargs : (F ^ E).args = ∅ := by simp [hst.range_eq_args]
    refine AF.ext hargs (subset_empty_iff.1 fun p hp ↦ ?_)
    have hp1 := ((F ^ E).att_subset hp).1
    rwa [hargs] at hp1
  · refine fun h ↦ ⟨hcf, fun a ha haE ↦ ?_⟩
    by_contra haE'
    have hmem : a ∈ (F ^ E).args := ⟨ha, fun h ↦ h.elim haE haE'⟩
    rwa [h] at hmem

/-- A conflict-free set `E` is admissible iff no attacker of `E` occurs in `F ^ E`.
Baumann, Brewka, Ulbricht (2022), Proposition 6.3(2); Baumann, Brewka, Ulbricht (2020),
Proposition 3.2(2).

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
theorem IsConflictFree.isAdmissible_iff_reduct (hcf : F.IsConflictFree E) :
    F.IsAdmissible E ↔ ∀ a ∈ E⁻_F, a ∉ (F ^ E).args := by
  rw [← defends_iff_reduct fun b hb ⟨a, ha, hab⟩ ↦ hcf.not_attacks a ha b hb hab]
  exact ⟨fun hadm ↦ hadm.defends, fun hdef ↦ ⟨hcf, hdef⟩⟩

/-- A conflict-free set `E` is complete iff no attacker of `E` occurs in `F ^ E` and no argument in
`F ^ E` is unattacked.
Baumann, Brewka, Ulbricht (2022), Proposition 6.3(4); Baumann, Brewka, Ulbricht (2020),
Proposition 3.2(4).

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
theorem IsConflictFree.isComplete_iff_reduct (hcf : F.IsConflictFree E) :
    F.IsComplete E ↔
      (∀ a ∈ E⁻_F, a ∉ (F ^ E).args) ∧ ∀ a ∈ (F ^ E).args, ∃ b, (F ^ E).Attacks b a := by
  rw [← hcf.isAdmissible_iff_reduct]
  -- If `E` does not attack `a`, then `E` defends `a` iff no attacker of `a` occurs in the reduct.
  have hdefends : ∀ a ∉ E⁺_F, (F.Defends E a ↔ ∀ b, F.Attacks b a → b ∉ (F ^ E).args) :=
    fun a ha ↦ by simpa using defends_iff_reduct (E' := {a}) (by simpa using ha)
  constructor
  · refine fun hco ↦ ⟨hco.isAdmissible, fun a ha ↦ ?_⟩
    by_contra! h
    -- `a` is unattacked in the reduct, so `E` defends it. Hence `a ∈ E`, a contradiction.
    have hdef := (hdefends a fun h ↦ ha.2 (.inr h)).2 fun b hba hb ↦ h b ⟨hba, hb.2, ha.2⟩
    exact ha.2 (.inl (hco.mem_of_defends a ha.1 hdef))
  · refine fun ⟨hadm, h⟩ ↦ ⟨hadm, fun a ha hdef ↦ ?_⟩
    by_contra haE
    -- `E` does not attack `a`, since `E ∪ {a}` is admissible. So `a` occurs in the reduct.
    have hcf' := (fundamental_lemma hadm ha hdef hdef).1.isConflictFree
    have haE' : a ∉ E⁺_F := fun ⟨b, hb, hba⟩ ↦ hcf'.not_attacks b (.inl hb) a (.inr rfl) hba
    -- Its attacker in the reduct contradicts that `E` defends `a`.
    obtain ⟨b, hba⟩ := h a ⟨ha, fun h ↦ h.elim haE haE'⟩
    exact (hdefends a haE').1 hdef b hba.1 ⟨(F.att_subset hba.1).1, hba.2.1⟩

/-! ### Combining extensions of `F` and of the reduct -/

/-- If `E` is admissible in `F` and `E'` is admissible in `F ^ E`, then `E ∪ E'` is admissible
in `F`. Baumann, Brewka, Ulbricht (2022), Proposition 6.2; Baumann, Brewka, Ulbricht (2020),
Proposition 3.4.

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
theorem IsAdmissible.union_reduct (hadm : F.IsAdmissible E) (hadm' : (F ^ E).IsAdmissible E') :
    F.IsAdmissible (E ∪ E') := by
  have hE' := hadm'.isConflictFree.subset_args
  -- `E'` is conflict-free in `F`, since `F ^ E` has all attacks between its arguments.
  have hcf' : F.IsConflictFree E' := ⟨hE'.trans fun _ h ↦ h.1, fun a ha b hb hab ↦
    hadm'.isConflictFree.not_attacks a ha b hb ⟨hab, (hE' ha).2, (hE' hb).2⟩⟩
  -- `E'` does not attack `E`: `E` would attack it back, so it would not occur in the reduct.
  have hcf : F.IsConflictFree (E ∪ E') := hadm.isConflictFree.union_reduct hcf'
    (fun a ha ⟨b, hb, hba⟩ ↦ (hE' hb).2 (.inr (hadm.defends a ha b hba))) hE'
  -- It remains to show that no attacker `b` of `E ∪ E'` occurs in `F ^ (E ∪ E') = (F ^ E) ^ E'`.
  rw [hcf.isAdmissible_iff_reduct, ← hcf.reduct_reduct]
  rintro b ⟨a, ha | ha, hba⟩ hb
  · -- No attacker of `E` occurs in `F ^ E`.
    exact hadm.isConflictFree.isAdmissible_iff_reduct.1 hadm b ⟨a, ha, hba⟩ hb.1
  · -- No attacker of `E'` occurs in `(F ^ E) ^ E'`.
    exact hadm'.isConflictFree.isAdmissible_iff_reduct.1 hadm' b
      ⟨a, ha, hba, hb.1.2, (hE' ha).2⟩ hb

/-- If `E` is admissible in `F` and `E'` is complete in `F ^ E`, then `E ∪ E'` is complete in `F`.

For complete `E` this is Baumann, Brewka, Ulbricht (2022), Proposition 6.4 for complete semantics;
the proof only uses that `E` is admissible. -/
theorem IsComplete.union_reduct (hadm : F.IsAdmissible E) (hco' : (F ^ E).IsComplete E') :
    F.IsComplete (E ∪ E') := by
  have hadm' := hadm.union_reduct hco'.isAdmissible
  have hcf := hadm'.isConflictFree
  -- No argument in `(F ^ E) ^ E' = F ^ (E ∪ E')` is unattacked, since `E'` is complete in `F ^ E`.
  have h := (hco'.isAdmissible.isConflictFree.isComplete_iff_reduct.1 hco').2
  rw [hcf.reduct_reduct] at h
  exact hcf.isComplete_iff_reduct.2 ⟨hcf.isAdmissible_iff_reduct.1 hadm', h⟩

/-- If `E` and `E'` are disjoint and `E ∪ E'` is admissible in `F`, then `E'` is admissible
in `F ^ E`. Used without a separate statement in Baumann, Brewka, Ulbricht (2022), proof of
Proposition 6.3(3). -/
theorem IsAdmissible.of_union (hEE' : Disjoint E E') (hadm : F.IsAdmissible (E ∪ E')) :
    (F ^ E).IsAdmissible E' := by
  have hcf := hadm.isConflictFree
  -- The members of `E'` are neither in `E` nor attacked by `E`.
  have hE' : E' ⊆ (F ^ E).args := by
    refine fun a ha ↦ ⟨hcf.subset_args (.inr ha), ?_⟩
    rintro (h | ⟨b, hb, hba⟩)
    · exact disjoint_left.1 hEE' h ha
    · exact hcf.not_attacks b (.inl hb) a (.inr ha) hba
  have hcf' : (F ^ E).IsConflictFree E' :=
    ⟨hE', fun a ha b hb hab ↦ hcf.not_attacks a (.inr ha) b (.inr hb) hab.1⟩
  -- No attacker of `E ∪ E'` occurs in `F ^ (E ∪ E') = (F ^ E) ^ E'`, so no attacker of `E'` does.
  rw [hcf'.isAdmissible_iff_reduct, hcf.reduct_reduct]
  exact fun b ⟨a, ha, hba⟩ ↦ hcf.isAdmissible_iff_reduct.1 hadm b ⟨a, .inr ha, hba.1⟩

/-! ### Preferred extensions in terms of the reduct -/

/-- The reduct of a preferred extension has no non-empty admissible set. -/
theorem IsPreferred.eq_empty_of_reduct (hpr : F.IsPreferred E) (hadm' : (F ^ E).IsAdmissible E') :
    E' = ∅ := by
  refine eq_empty_of_forall_notMem fun a ha ↦ ?_
  -- `E ∪ E'` is admissible, so `a ∈ E` by maximality. But `E` does not occur in the reduct.
  have haE := hpr.le_of_ge (hpr.isAdmissible.union_reduct hadm') subset_union_left (.inr ha)
  exact (hadm'.isConflictFree.subset_args ha).2 (.inl haE)

/-- A conflict-free set `E` is preferred iff no attacker of `E` occurs in `F ^ E` and no argument
belongs to an admissible set of `F ^ E`.
Baumann, Brewka, Ulbricht (2020), Proposition 3.2(3); Baumann, Brewka, Ulbricht (2022),
Proposition 6.3(3).

Deviation: the 2022 paper writes `{∅}` instead of `∅` for the union of the admissible sets of
`F ^ E`. This is a misprint, since the union is a set of arguments; the 2020 paper has `∅`. The
papers also assume `F` to be finite; here it is arbitrary. -/
theorem IsConflictFree.isPreferred_iff_reduct (hcf : F.IsConflictFree E) :
    F.IsPreferred E ↔
      (∀ a ∈ E⁻_F, a ∉ (F ^ E).args) ∧ ⋃₀ {S | (F ^ E).IsAdmissible S} = ∅ := by
  rw [← hcf.isAdmissible_iff_reduct, sUnion_eq_empty]
  constructor
  · exact fun hpr ↦ ⟨hpr.isAdmissible, fun S hS ↦ hpr.eq_empty_of_reduct hS⟩
  · rintro ⟨hadm, h⟩
    refine ⟨hadm, fun T hT hET ↦ ?_⟩
    -- If `T ⊇ E` is admissible, then `T \ E` is admissible in the reduct, hence empty.
    have hT' : F.IsAdmissible (E ∪ T \ E) := by rwa [union_sdiff_cancel hET]
    exact sdiff_eq_empty.1 (h _ (hT'.of_union disjoint_sdiff_right))

end AF

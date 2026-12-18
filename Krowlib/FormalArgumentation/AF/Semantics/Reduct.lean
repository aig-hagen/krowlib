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
    (F ^ E) ^ E' = F ^ (E ∪ E') :=
  AF.reduct_reduct fun b hb ⟨a, ha, hab⟩ ↦ hcf.not_attacks a (.inl ha) b (.inr hb) hab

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
  refine ⟨hcf, ?_⟩
  rintro a (ha | ha) b hba
  · exact attacked_mono subset_union_left (hadm.defends a ha b hba)
  · -- The attacker `b` of `a ∈ E'` is attacked by `E`, or it occurs in the reduct.
    by_cases hb : b ∈ E⁺_F
    · exact attacked_mono subset_union_left hb
    · have hbE : b ∉ E⊕_F := by
        rintro (h | h)
        · exact hcf.not_attacks b (.inl h) a (.inr ha) hba
        · exact hb h
      obtain ⟨c, hc, hcb⟩ := hadm'.defends a ha b ⟨hba, hbE, (hE' ha).2⟩
      exact ⟨c, .inr hc, hcb.1⟩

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
  refine ⟨⟨hE', fun a ha b hb hab ↦ hcf.not_attacks a (.inr ha) b (.inr hb) hab.1⟩, ?_⟩
  rintro a ha b ⟨hba, hb, -⟩
  -- `E` does not attack `b`, as `b` occurs in the reduct, so it is `E'` that does.
  obtain ⟨c, hc | hc, hcb⟩ := hadm.defends a (.inr ha) b hba
  · exact absurd (.inr ⟨c, hc, hcb⟩) hb
  · exact ⟨c, hc, hcb, (hE' hc).2, hb⟩

/-- If `E ∪ E'` defends an argument `a` of `F ^ E` in `F`, then `E'` defends `a` in `F ^ E`. -/
theorem Defends.of_union {a : U} (hE' : E' ⊆ (F ^ E).args) (hdef : F.Defends (E ∪ E') a) :
    (F ^ E).Defends E' a := by
  rintro b ⟨hba, hb, -⟩
  obtain ⟨c, hc | hc, hcb⟩ := hdef b hba
  · exact absurd (.inr ⟨c, hc, hcb⟩) hb
  · exact ⟨c, hc, hcb, (hE' hc).2, hb⟩

/-- If `E'` defends an argument `a` of `F ^ E` in `F ^ E`, then `E ∪ E'` defends `a` in `F`. -/
theorem Defends.union_reduct {a : U} (ha : a ∈ (F ^ E).args) (hdef : (F ^ E).Defends E' a) :
    F.Defends (E ∪ E') a := by
  intro b hba
  by_cases hb : b ∈ E⁺_F
  · exact attacked_mono subset_union_left hb
  · have hbE : b ∉ E⊕_F := by
      rintro (h | h)
      · exact ha.2 (.inr ⟨b, h, hba⟩)
      · exact hb h
    obtain ⟨c, hc, hcb⟩ := hdef b ⟨hba, hbE, ha.2⟩
    exact ⟨c, .inr hc, hcb.1⟩

/-- If `E` is admissible in `F` and `E'` is complete in `F ^ E`, then `E ∪ E'` is complete in `F`.

For complete `E` this is Baumann, Brewka, Ulbricht (2022), Proposition 6.4 for complete semantics;
the proof only uses that `E` is admissible. -/
theorem IsComplete.union_reduct (hadm : F.IsAdmissible E) (hco' : (F ^ E).IsComplete E') :
    F.IsComplete (E ∪ E') := by
  have hadm' := hadm.union_reduct hco'.isAdmissible
  refine ⟨hadm', fun a ha hdef ↦ ?_⟩
  by_cases haE : a ∈ E
  · exact .inl haE
  -- `E` does not attack `a`, since `(E ∪ E') ∪ {a}` is admissible. So `a` occurs in the reduct.
  have hcf := (fundamental_lemma hadm' ha hdef hdef).1.isConflictFree
  refine .inr (hco'.mem_of_defends a ⟨ha, ?_⟩
    (hdef.of_union hco'.isAdmissible.isConflictFree.subset_args))
  rintro (h | ⟨b, hb, hba⟩)
  · exact haE h
  · exact hcf.not_attacks b (.inl (.inl hb)) a (.inr rfl) hba

/-! ### Extensions whose reduct has no non-empty extension -/

/-- The reduct of a preferred extension has no non-empty admissible set. -/
theorem IsPreferred.eq_empty_of_reduct (hpr : F.IsPreferred E) (hadm' : (F ^ E).IsAdmissible E') :
    E' = ∅ := by
  refine eq_empty_of_forall_notMem fun a ha ↦ ?_
  -- `E ∪ E'` is admissible, so `a ∈ E` by maximality. But `E` does not occur in the reduct.
  have haE := hpr.le_of_ge (hpr.isAdmissible.union_reduct hadm') subset_union_left (.inr ha)
  exact (hadm'.isConflictFree.subset_args ha).2 (.inl haE)

/-- The empty set is complete in the reduct of a complete extension. -/
theorem IsComplete.isComplete_empty_reduct (hco : F.IsComplete E) : (F ^ E).IsComplete ∅ :=
  ⟨isAdmissible_empty, fun a ha hdef ↦ by
    -- If `∅` defends `a` in the reduct, then `E` defends `a` in `F`, so `a ∈ E`.
    have hdef' := hdef.union_reduct ha
    rw [union_empty] at hdef'
    exact (ha.2 (.inl (hco.mem_of_defends a ha.1 hdef'))).elim⟩

/-! ### Characterizations of the semantics by the reduct -/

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

/-- A conflict-free set `E` is complete iff no attacker of `E` occurs in `F ^ E` and no argument in
`F ^ E` is unattacked.
Baumann, Brewka, Ulbricht (2022), Proposition 6.3(4); Baumann, Brewka, Ulbricht (2020),
Proposition 3.2(4).

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
theorem IsConflictFree.isComplete_iff_reduct (hcf : F.IsConflictFree E) :
    F.IsComplete E ↔
      (∀ a ∈ E⁻_F, a ∉ (F ^ E).args) ∧ ∀ a ∈ (F ^ E).args, ∃ b, (F ^ E).Attacks b a := by
  rw [← hcf.isAdmissible_iff_reduct]
  constructor
  · refine fun hco ↦ ⟨hco.isAdmissible, fun a ha ↦ ?_⟩
    -- An unattacked argument of the reduct would be defended by `∅`, which is complete there.
    by_contra h
    exact hco.isComplete_empty_reduct.mem_of_defends a ha fun b hba ↦ (h ⟨b, hba⟩).elim
  · refine fun ⟨hadm, h⟩ ↦ ⟨hadm, fun a ha hdef ↦ ?_⟩
    by_contra haE
    -- `E` does not attack `a`, since `E ∪ {a}` is admissible. So `a` occurs in the reduct.
    have hcf' := (fundamental_lemma hadm ha hdef hdef).1.isConflictFree
    have ha' : a ∈ (F ^ E).args := by
      refine ⟨ha, ?_⟩
      rintro (h | ⟨b, hb, hba⟩)
      · exact haE h
      · exact hcf'.not_attacks b (.inl hb) a (.inr rfl) hba
    -- Its attacker in the reduct is attacked by `E`, a contradiction.
    obtain ⟨b, hba, hb, -⟩ := h a ha'
    exact hb (.inr (hdef b hba))

end AF

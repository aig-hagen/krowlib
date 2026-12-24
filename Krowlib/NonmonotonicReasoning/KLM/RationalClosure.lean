/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.NonmonotonicReasoning.KLM.Preference
public import Krowlib.NonmonotonicReasoning.KLM.Rank
public import Krowlib.NonmonotonicReasoning.KLM.RankedEntailment

/-!
# Rational closure

The rational closure of a conditional knowledge base by Lehmann, Magidor (1992), Section 5. It is
defined as the rational extension of the knowledge base that is preferable to all others, and for
admissible knowledge bases, in particular for finite ones, it is characterized by ranks.

## Main definitions

* `KLM.IsRationalClosure C K R`: `R` is the rational closure of `K`.
* `KLM.RationalClosure C K`: the consequence relation defined by the ranks for `K`.
* `KLM.IsRanking C ρ`: `ρ` assigns ranks to formulas such that a disjunction has the smaller of the
  ranks of its disjuncts.

## Main results

* `KLM.IsRanking.isRational`: rankings define rational consequence relations.
* `KLM.isRationalClosure_rationalClosure`: the relation defined by the ranks is the rational closure
  of an admissible knowledge base. Lehmann, Magidor (1992), Theorem 5.17.
* `KLM.isRationalClosure_iff_of_finite`: every finite knowledge base has exactly one rational
  closure, the one defined by the ranks.
* `KLM.IsRationalClosure.eq_of_loop`: knowledge bases that are contained in the rational closures of
  each other in a circle have the same rational closure. Lehmann, Magidor (1992), Lemma 5.12.
* `KLM.IsRationalClosure.eq_of_subset_of_subset`: adding assertions of the rational closure does not
  change it. Lehmann, Magidor (1992), Corollary 5.14.
* `KLM.IsRationalClosure.bot_iff`, `KLM.IsRationalClosure.top_iff`: for assertions `α |~ ⊥` and
  `⊤ |~ α`, the rational closure is the preferential closure. Lehmann, Magidor (1992), Lemmas 5.15
  and 5.16.

## Implementation notes

* **Two notions.** `IsRationalClosure` is the definition of the paper; a knowledge base need not
  have a rational closure in this sense. `RationalClosure` is the relation given by the ranks, which
  exists for every knowledge base, but is only shown to be the rational closure of admissible ones.
* **The proof of Theorem 5.17** uses ranked models in the paper, whose states are moved to other
  levels. Here the same steps are carried out with the rules of rational relations.

## References

* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

namespace KLM

open Tarskian ConsequenceSystem

universe v

variable {L : Type v} [Connectives L] (C : ConsequenceSystem L) (K : Set (L × L))

/-! ### Rational relations from rankings -/

/-- `ρ` is a ranking of formulas: equivalent formulas have the same rank, a disjunction has the
smaller of the ranks of its disjuncts, and `⊥` has the largest rank. -/
structure IsRanking {Λ : Type*} [LinearOrder Λ] [OrderTop Λ] (ρ : L → Λ) : Prop where
  /-- Equivalent formulas have the same rank. -/
  congr : ∀ {α β}, C {α} = C {β} → ρ α = ρ β
  /-- A disjunction has the smaller of the ranks of its disjuncts. -/
  or : ∀ α β, ρ (α ⊔ β) = min (ρ α) (ρ β)
  /-- `⊥` has the largest rank. -/
  bot : ρ ⊥ = ⊤

/-- The rational closure in terms of ranks: `α |~ β` holds if the rank of `α` is smaller than the
rank of `α ⊓ ∼β`, or if `α` has no rank. Lehmann, Magidor (1992), Theorem 5.17. -/
def RationalClosure (α β : L) : Prop := rank C K α < rank C K (α ⊓ ∼β) ∨ rank C K α = ⊤

variable {C K} [C.IsClassical] {R R₀ R₁ : L → L → Prop} {α β γ δ : L}

namespace IsRanking

variable {Λ : Type*} [LinearOrder Λ] [OrderTop Λ] {ρ : L → Λ}

/-- A formula that implies `α` has at least the rank of `α`. -/
theorem le_of_taut (hρ : IsRanking C ρ) (himp : ∀ v : Valuation L, v.Holds β → v.Holds α) :
    ρ α ≤ ρ β := by
  -- `α` is equivalent to `β ⊔ α`.
  rw [hρ.congr (β := β ⊔ α) (singleton_eq_of_taut fun v ↦ by have := himp v; simp; tauto), hρ.or]
  exact min_le_left _ _

/-- The rank of `α` is the smaller of the ranks of `α ⊓ β` and `α ⊓ ∼β`. -/
theorem eq_min (hρ : IsRanking C ρ) (α β : L) : ρ α = min (ρ (α ⊓ β)) (ρ (α ⊓ ∼β)) := by
  -- `α` is equivalent to the disjunction of both formulas.
  rw [← hρ.or]
  exact hρ.congr (singleton_eq_of_taut fun v ↦ by simp; tauto)

/-- A ranking defines a rational consequence relation: `α |~ β` if `α ⊓ ∼β` has a larger rank than
`α`, or if `α` has the largest rank. Lehmann, Magidor (1992), proof of Theorem 5.17. -/
theorem isRational (hρ : IsRanking C ρ) :
    IsRational C fun α β ↦ ρ α < ρ (α ⊓ ∼β) ∨ ρ α = ⊤ where
  reflexivity α := by
    -- `α ⊓ ∼α` is equivalent to `⊥`, which has the largest rank.
    change ρ α < ρ (α ⊓ ∼α) ∨ ρ α = ⊤
    rw [hρ.congr (α := α ⊓ ∼α) (β := ⊥) (singleton_eq_of_taut fun v ↦ by simp), hρ.bot]
    exact (le_top (a := ρ α)).lt_or_eq
  leftLogicalEquivalence α β γ hαβ hγ := by
    -- Equivalent formulas have the same rank, and so have their conjunctions with `∼γ`.
    have h₁ : ρ α = ρ β := hρ.congr (singleton_eq_iff_iff_mem.2 hαβ)
    have h₂ : ρ (α ⊓ ∼γ) = ρ (β ⊓ ∼γ) := hρ.congr (singleton_eq_iff_iff_mem.2
      (mem_of_taut₁ hαβ fun v ↦ by simp; tauto))
    change ρ β < ρ (β ⊓ ∼γ) ∨ ρ β = ⊤
    rwa [← h₁, ← h₂]
  rightWeakening α β γ hαβ hα := by
    -- `γ ⊓ ∼β` implies `γ ⊓ ∼α`, up to the tautology `α ⟹ β`.
    have h : ρ (γ ⊓ ∼α) = ρ ((γ ⊓ ∼α) ⊔ (γ ⊓ ∼β)) := hρ.congr (singleton_eq_iff_iff_mem.2
      (mem_of_taut₁ hαβ fun v ↦ by simp; tauto))
    rw [hρ.or] at h
    exact hα.imp_left fun hlt ↦ hlt.trans_le (h ▸ min_le_right _ _)
  cut α β γ hγ hβ := by
    -- If `α ⊓ ∼β` has a larger rank than `α`, then `α ⊓ β` has the rank of `α`. Both parts of
    -- `α ⊓ ∼γ`, those with `β` and with `∼β`, have a larger rank.
    refine or_iff_not_imp_right.2 fun htop ↦ ?_
    have hβ' := hβ.resolve_right htop
    have hαβ : ρ α = ρ (α ⊓ β) := by
      have := hρ.eq_min α β
      rcases min_choice (ρ (α ⊓ β)) (ρ (α ⊓ ∼β)) with h | h
      · rw [this, h]
      · exact absurd (this.trans h) hβ'.ne
    have hγ' := hγ.resolve_right (hαβ ▸ htop)
    rw [hρ.eq_min (α ⊓ ∼γ) β]
    refine lt_min (hαβ ▸ hγ'.trans_le (hρ.le_of_taut fun v ↦ by simp; tauto))
      (hβ'.trans_le (hρ.le_of_taut fun v ↦ by simp; tauto))
  cautiousMonotonicity α β γ hβ hγ := by
    -- Again `α ⊓ β` has the rank of `α`, and `α ⊓ β ⊓ ∼γ` implies `α ⊓ ∼γ`.
    rcases hβ with hβ | htop
    · have hαβ : ρ α = ρ (α ⊓ β) := by
        have := hρ.eq_min α β
        rcases min_choice (ρ (α ⊓ β)) (ρ (α ⊓ ∼β)) with h | h
        · rw [this, h]
        · exact absurd (this.trans h) hβ.ne
      rw [← hαβ]
      exact hγ.imp_left fun hlt ↦ hlt.trans_le (hρ.le_of_taut fun v ↦ by simp; tauto)
    · -- If `α` has the largest rank, then so has `α ⊓ β`.
      exact .inr (top_le_iff.1 (htop ▸ hρ.le_of_taut fun v ↦ by simp; tauto))
  or α β γ hα hβ := by
    -- `(α ⊔ β) ⊓ ∼γ` is equivalent to the disjunction of `α ⊓ ∼γ` and `β ⊓ ∼γ`.
    have h : ρ ((α ⊔ β) ⊓ ∼γ) = min (ρ (α ⊓ ∼γ)) (ρ (β ⊓ ∼γ)) := by
      rw [← hρ.or]
      exact hρ.congr (singleton_eq_of_taut fun v ↦ by simp; tauto)
    -- If `α` has the largest rank, then so has `α ⊓ ∼γ`; and the same for `β`.
    have hα' : ρ α ≤ ρ (α ⊓ ∼γ) := hρ.le_of_taut fun v ↦ by simp; tauto
    have hβ' : ρ β ≤ ρ (β ⊓ ∼γ) := hρ.le_of_taut fun v ↦ by simp; tauto
    refine or_iff_not_imp_right.2 fun htop ↦ ?_
    rw [hρ.or] at htop ⊢
    rw [h]
    -- The disjunct with the smaller rank does not have the largest one.
    rcases le_total (ρ α) (ρ β) with hle | hle
    · rw [min_eq_left hle] at htop ⊢
      have hlt := hα.resolve_right htop
      refine lt_min hlt (hβ.elim (fun hβ ↦ hle.trans_lt hβ) fun hβtop ↦ ?_)
      exact (lt_top_iff_ne_top.2 htop).trans_le (hβtop ▸ hβ')
    · rw [min_eq_right hle] at htop ⊢
      have hlt := hβ.resolve_right htop
      refine lt_min (hα.elim (fun hα ↦ hle.trans_lt hα) fun hαtop ↦ ?_) hlt
      exact (lt_top_iff_ne_top.2 htop).trans_le (hαtop ▸ hα')
  rationalMonotonicity α β γ hαβγ hβ hγ := by
    -- Since `∼β` is no consequence of `α`, `α ⊓ β` has the rank of `α`, which is not the largest.
    rw [not_or, not_lt] at hβ
    have hαβ : ρ (α ⊓ β) = ρ α := le_antisymm
      ((hρ.congr (singleton_eq_of_taut fun v ↦ by simp)).trans_le hβ.1)
      (hρ.le_of_taut fun v ↦ by simp; tauto)
    -- So `γ` is a consequence of `α ⊓ β`, since `α ⊓ β ⊓ ∼γ` implies `α ⊓ ∼γ`.
    refine hαβγ (.inl ?_)
    exact (hαβ.trans_lt (hγ.resolve_right hβ.2)).trans_le (hρ.le_of_taut fun v ↦ by simp; tauto)

end IsRanking

/-! ### Definition of rational closure -/

omit [C.IsClassical] in
variable (C K) in
/-- `R` is the rational closure of `K`: a rational relation that contains `K` and is preferable to
all other such relations. Lehmann, Magidor (1992), Definition 5.7. -/
structure IsRationalClosure (R : L → L → Prop) : Prop where
  /-- The rational closure is rational. -/
  isRational : IsRational C R
  /-- The rational closure contains the knowledge base. -/
  satisfies : Satisfies R K
  /-- It is preferable to all other rational extensions. -/
  isPreferableTo : ∀ R', IsRational C R' → Satisfies R' K → R' ≠ R → IsPreferableTo R R'

omit [C.IsClassical] in
/-- A knowledge base has at most one rational closure. Lehmann, Magidor (1992), remark after
Definition 5.7. -/
theorem IsRationalClosure.unique (h₀ : IsRationalClosure C K R₀) (h₁ : IsRationalClosure C K R₁) :
    R₀ = R₁ := by
  by_contra hne
  -- Otherwise each one is preferable to the other.
  exact (h₀.isPreferableTo R₁ h₁.isRational h₁.satisfies (Ne.symm hne)).asymm
    (h₁.isPreferableTo R₀ h₀.isRational h₀.satisfies hne)

omit [C.IsClassical] in
/-- Reciprocity: if two knowledge bases are contained in the rational closures of each other, then
these are equal. Lehmann, Magidor (1992), Corollary 5.13. -/
theorem IsRationalClosure.eq_of_satisfies {K₀ K₁ : Set (L × L)}
    (h₀ : IsRationalClosure C K₀ R₀) (h₁ : IsRationalClosure C K₁ R₁) (h₀₁ : Satisfies R₁ K₀)
    (h₁₀ : Satisfies R₀ K₁) : R₀ = R₁ := by
  by_contra hne
  -- Each closure is a rational extension of the other knowledge base, so each one is preferable to
  -- the other.
  exact (h₀.isPreferableTo R₁ h₁.isRational h₀₁ (Ne.symm hne)).asymm
    (h₁.isPreferableTo R₀ h₀.isRational h₁₀ hne)

/-- Loop property: if each of finitely many knowledge bases `K₀`, …, `Kₙ` contains only assertions
of the rational closure of the previous one, and `K₀` only those of the rational closure of `Kₙ`,
then all of them have the same rational closure. Addition in `Fin (n + 1)` is modulo `n + 1`.
Lehmann, Magidor (1992), Lemma 5.12. -/
theorem IsRationalClosure.eq_of_loop {n : ℕ} {K : Fin (n + 1) → Set (L × L)}
    {R : Fin (n + 1) → L → L → Prop} (h : ∀ i, IsRationalClosure C (K i) (R i))
    (hK : ∀ i, Satisfies (R i) (K (i + 1))) (i j : Fin (n + 1)) : R i = R j := by
  -- Each rational closure is a rational extension of the next knowledge base. So the next rational
  -- closure is preferable to it or equal, and by transitivity this holds for all later ones.
  have key : ∀ (i : Fin (n + 1)) (m : ℕ), IsPreferableTo (R (i + Fin.ofNat (n + 1) m)) (R i) ∨
      R (i + Fin.ofNat (n + 1) m) = R i := by
    intro i m
    induction m with
    | zero => exact .inr (congrArg R (by simp))
    | succ m ih =>
      -- One more step of the circle.
      have heq : i + Fin.ofNat (n + 1) (m + 1) = i + Fin.ofNat (n + 1) m + 1 := by
        ext
        simp [Fin.val_add, Nat.add_assoc]
      rw [heq]
      by_cases hne : R (i + Fin.ofNat (n + 1) m) = R (i + Fin.ofNat (n + 1) m + 1)
      · exact hne ▸ ih
      have hstep := (h (i + Fin.ofNat (n + 1) m + 1)).isPreferableTo _
        (h (i + Fin.ofNat (n + 1) m)).isRational (hK _) hne
      exact .inl (ih.elim (fun h' ↦ hstep.trans (h _).isRational (h _).isRational
        (h i).isRational h') fun h' ↦ h' ▸ hstep)
  -- Every index is reached from every other one. So each of two rational closures is preferable to
  -- the other or equal to it. Preference is asymmetric, so they are equal.
  have hreach : ∀ i j : Fin (n + 1), IsPreferableTo (R j) (R i) ∨ R j = R i := fun i j ↦ by
    have hij : i + Fin.ofNat (n + 1) (j - i).val = j := by simp
    exact hij ▸ key i (j - i).val
  rcases hreach i j with hij | hij
  · exact (hreach j i).elim (fun hji ↦ (hij.asymm hji).elim) id
  · exact hij.symm

omit [C.IsClassical] in
/-- Cumulativity: adding assertions of the rational closure to the knowledge base does not change
the rational closure. Lehmann, Magidor (1992), Corollary 5.14. -/
theorem IsRationalClosure.eq_of_subset_of_subset {K₀ K₁ : Set (L × L)}
    (h₀ : IsRationalClosure C K₀ R₀) (h₁ : IsRationalClosure C K₁ R₁) (hK : K₀ ⊆ K₁)
    (hK₁ : Satisfies R₀ K₁) : R₀ = R₁ :=
  -- This is a special case of reciprocity.
  h₀.eq_of_satisfies h₁ (fun p hp ↦ h₁.satisfies p (hK hp)) hK₁

/-! ### The rational closure of an admissible knowledge base -/

variable [C.IsCompact] {τ : Ordinal.{v}}

/-- The ranks of formulas for a knowledge base form a ranking. -/
theorem isRanking_rank : IsRanking C (rank C K) where
  congr := rank_congr
  or _ _ := rank_or
  bot := rank_bot

/-- The relation defined by the ranks is rational. Lehmann, Magidor (1992), proof of
Theorem 5.17. -/
theorem isRational_rationalClosure : IsRational C (RationalClosure C K) :=
  -- Rankings define rational relations.
  isRanking_rank.isRational

/-- The relation defined by the ranks contains the knowledge base. Lehmann, Magidor (1992), proof of
Theorem 5.17. -/
theorem satisfies_rationalClosure : Satisfies (RationalClosure C K) K := by
  intro p hp
  -- Let the rank of the antecedent be `τ`. Then the assertion is still in `level τ`.
  refine or_iff_not_imp_right.2 fun htop ↦ ?_
  obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.1 htop
  have hmem : p ∈ level C K τ := mem_level.2 ⟨hp, coe_le_rank_iff.1 hτ.le⟩
  -- So `p.1 ⊓ ∼p.2` contradicts the material counterpart of `level τ`, and has a larger rank.
  rw [← hτ, coe_lt_rank_iff, exceptional_iff]
  exact mem_of_taut₁ (mem_of_mem ⟨p, hmem, rfl⟩) fun v ↦ by simp

/-- Let `R` be a rational extension of `K`, and let `α` be most normal for `R` among the formulas of
rank at least `τ`. Then `α` is more normal than all formulas of rank larger than `τ`. Lehmann,
Magidor (1992), first claim in the proof of Theorem 5.17.

Deviation: the paper shows this with a ranked model of `R`, whose lower levels are removed. This
proof only uses the rules, and the disjunction of finitely many antecedents. -/
theorem IsRational.moreNormal_of_lt_rank (hR : IsRational C R) (hRK : Satisfies R K)
    (hα : (τ : WithTop Ordinal.{v}) ≤ rank C K α)
    (hmin : ∀ β, (τ : WithTop Ordinal.{v}) ≤ rank C K β → ¬MoreNormal R β α)
    (hβ : (τ : WithTop Ordinal.{v}) < rank C K β) : MoreNormal R α β := by
  -- `∼β` follows from the material counterpart of finitely many assertions `F` of `level τ`.
  have hnot : ∼β ∈ C (material (level C K τ)) := exceptional_iff.1 (coe_lt_rank_iff.1 hβ)
  obtain ⟨F, hF, hFfin, hβF⟩ :=
    Set.exists_subset_image_finite_and.1 (IsCompact.exists_finite_subset hnot)
  -- Let `θ` be the disjunction of `α`, `β` and the antecedents of these assertions.
  obtain ⟨θ, hθ⟩ := exists_finite_or (((hFfin.image Prod.fst).insert β).insert α)
  -- All of these formulas have at least the rank `τ`, and so has `θ`.
  have hrank : (τ : WithTop Ordinal.{v}) ≤ rank C K θ := by
    refine coe_le_rank_iff.2 fun σ hσ ↦ exceptional_of_forall ?_ fun v ↦ (hθ v).1
    rintro _ (rfl | rfl | ⟨p, hp, rfl⟩)
    · exact coe_le_rank_iff.1 hα σ hσ
    · exact coe_le_rank_iff.1 hβ.le σ hσ
    · exact (mem_level.1 (hF hp)).2 σ hσ
  -- Since `θ` is implied by the antecedents of `F`, it has the consequence `∼β`.
  have h₁ : R θ (∼β) := hR.of_mem_material (fun p hp ↦ hRK p (level_subset (hF hp)))
    (fun p hp v hv ↦ (hθ v).2 ⟨p.1, .inr (.inr ⟨p, hp, rfl⟩), hv⟩) hβF
  -- `∼(α ⊔ β)` is no consequence of `θ`, since otherwise `θ` would be more normal than `α`.
  have hαθ : ∀ v : Valuation L, v.Holds α → v.Holds θ := fun v hv ↦ (hθ v).2 ⟨α, .inl rfl, hv⟩
  have hβθ : ∀ v : Valuation L, v.Holds β → v.Holds θ := fun v hv ↦
    (hθ v).2 ⟨β, .inr (.inl rfl), hv⟩
  have h₂ : ¬R θ (∼(α ⊔ β)) := fun h ↦ hmin θ hrank (hR.congr_left
    (hR.weaken h fun v ↦ by simp; tauto) fun v ↦ by have := hαθ v; simp; tauto)
  -- So the premise can be strengthened to `α ⊔ β`, by rational monotonicity.
  exact hR.congr_left (hR.and_of_not h₁ h₂) fun v ↦ by
    have := hαθ v
    have := hβθ v
    simp
    tauto

omit [C.IsCompact] in
/-- If `K` is admissible, then all rational extensions of `K` contain the assertions about formulas
without a rank. Lehmann, Magidor (1992), proof of Theorem 5.17. -/
theorem IsAdmissible.of_rank_eq_top (hK : IsAdmissible C K) (hR : IsRational C R)
    (hRK : Satisfies R K) (hα : rank C K α = ⊤) (β : L) : R α β :=
  -- `K` preferentially entails `α |~ ⊥`, so `R` contains this assertion.
  hR.weaken (hK α hα R hR.toIsPreferential hRK) fun v hv ↦ (v.not_holds_bot hv).elim

/-- Let `γ` have the rank `τ`, and let `π` have at least this rank. Then `π ⊔ γ` has the rank `τ`,
and the relation defined by the ranks does not contain `π ⊔ γ |~ ∼γ`. Used to find assertions that
only another rational extension contains. -/
theorem rank_or_eq_and_not (hγ : rank C K γ = (τ : WithTop Ordinal.{v})) {π : L}
    (hπ : (τ : WithTop Ordinal.{v}) ≤ rank C K π) :
    rank C K (π ⊔ γ) = τ ∧ ¬RationalClosure C K (π ⊔ γ) (∼γ) := by
  have hrank : rank C K (π ⊔ γ) = τ := by rw [rank_or, hγ, min_eq_right hπ]
  -- `(π ⊔ γ) ⊓ ∼∼γ` is equivalent to `γ`, and so it has the same rank as `π ⊔ γ`.
  refine ⟨hrank, not_or.2 ⟨?_, hrank ▸ WithTop.coe_ne_top⟩⟩
  rw [hrank, rank_congr (β := γ) (singleton_eq_of_taut fun v ↦ by simp; tauto), hγ]
  exact lt_irrefl _

/-- The relation defined by the ranks is preferable to all other rational extensions of an
admissible knowledge base. Lehmann, Magidor (1992), Theorem 5.17.

Deviation: in the last case of the proof, the paper defends against all assertions about formulas of
rank larger than `τ` with a single assertion. Here the assertion is chosen for each formula. -/
theorem IsAdmissible.isPreferableTo_rationalClosure (hK : IsAdmissible C K) (hR : IsRational C R)
    (hRK : Satisfies R K) (hne : R ≠ RationalClosure C K) :
    IsPreferableTo (RationalClosure C K) R := by
  -- Let `τ` be the smallest rank of a formula `ξ₀` about which both relations differ. It exists,
  -- since both relations contain all assertions about formulas without a rank.
  have htop : ∀ γ δ, ¬(RationalClosure C K γ δ ↔ R γ δ) → rank C K γ ≠ ⊤ := fun γ δ hdiff h ↦
    hdiff (iff_of_true (.inr h) (hK.of_rank_eq_top hR hRK h δ))
  obtain ⟨τ, ⟨ξ₀, η₀, hξ₀, hdiff⟩, hτmin⟩ : ∃ τ ∈ {τ : Ordinal.{v} | ∃ ξ η, rank C K ξ = τ ∧
      ¬(RationalClosure C K ξ η ↔ R ξ η)}, ∀ σ ∈ {τ : Ordinal.{v} | ∃ ξ η, rank C K ξ = τ ∧
      ¬(RationalClosure C K ξ η ↔ R ξ η)}, ¬σ < τ := by
    refine Ordinal.lt_wf.has_min _ ?_
    by_contra hempty
    refine hne (funext₂ fun γ δ ↦ propext ?_)
    by_contra hdiff
    obtain ⟨σ, hσ⟩ := WithTop.ne_top_iff_exists.1 (htop γ δ fun h ↦ hdiff h.symm)
    exact hempty ⟨σ, γ, δ, hσ.symm, fun h ↦ hdiff h.symm⟩
  -- So they agree about formulas of smaller rank.
  have hagree : ∀ γ δ, rank C K γ < τ → (RationalClosure C K γ δ ↔ R γ δ) := by
    intro γ δ hlt
    by_contra hdiff
    obtain ⟨σ, hσ⟩ := WithTop.ne_top_iff_exists.1 hlt.ne_top
    exact hτmin σ ⟨γ, δ, hσ.symm, hdiff⟩ (WithTop.coe_lt_coe.1 (hσ ▸ hlt))
  -- It suffices to find an assertion about a formula `γ` of rank `τ` that only `R` contains, and to
  -- defend against the assertions that only the rational closure contains.
  suffices h : (∃ γ δ, rank C K γ = τ ∧ R γ δ ∧ ¬RationalClosure C K γ δ) ∧
      ∀ ξ η, RationalClosure C K ξ η → ¬R ξ η →
        ∃ ε ζ, R ε ζ ∧ ¬RationalClosure C K ε ζ ∧ MoreNormal R ε ξ by
    obtain ⟨⟨γ, δ, hγ, hγδ, hn⟩, hdefense⟩ := h
    refine ⟨⟨γ, δ, hγδ, hn, fun ε hε ζ hζ ↦ (hagree ε ζ ?_).1 hζ⟩, hdefense⟩
    -- A formula `ε` that is more normal than `γ` has a smaller rank: otherwise `ε ⊔ γ` would have
    -- the rank of `γ`.
    exact lt_of_not_ge fun hle ↦ (rank_or_eq_and_not hγ hle).2 hε
  -- The assertions that only the rational closure contains are about formulas of rank at least `τ`.
  have hge : ∀ ξ η, RationalClosure C K ξ η → ¬R ξ η → (τ : WithTop Ordinal.{v}) ≤ rank C K ξ :=
    fun ξ η h hn ↦ not_lt.1 fun hlt ↦ hn ((hagree ξ η hlt).1 h)
  by_cases hA : ∃ α, (τ : WithTop Ordinal.{v}) ≤ rank C K α ∧
      ∀ β, (τ : WithTop Ordinal.{v}) ≤ rank C K β → ¬MoreNormal R β α
  · -- First case: some `α` is most normal for `R` among the formulas of rank at least `τ`.
    obtain ⟨α, hα, hαmin⟩ := hA
    -- If only the rational closure contains `ξ |~ η`, then `α` is more normal than `ξ`, since
    -- `ξ ⊓ ∼η` has a rank larger than `τ`.
    have hmore : ∀ ξ η, RationalClosure C K ξ η → ¬R ξ η → MoreNormal R α ξ := fun ξ η h hn ↦
      hR.moreNormal_of_and_not (hR.moreNormal_of_lt_rank hRK hα hαmin ((hge ξ η h hn).trans_lt
        (h.resolve_right (htop ξ η fun hiff ↦ hn (hiff.1 h))))) hn
    -- There is an assertion about some `γ` of rank `τ` that only `R` contains, such that `α` is not
    -- more normal than `γ`.
    obtain ⟨γ, δ, hγ, hγδ, hn, hαγ⟩ : ∃ γ δ, rank C K γ = τ ∧ R γ δ ∧
        ¬RationalClosure C K γ δ ∧ ¬MoreNormal R α γ := by
      by_cases hlt : MoreNormal R α ξ₀
      · -- If `α` is more normal than `ξ₀`, take this assertion, i.e. `α ⊔ ξ₀ |~ ∼ξ₀`.
        obtain ⟨hrank, hn⟩ := rank_or_eq_and_not hξ₀ hα
        refine ⟨α ⊔ ξ₀, ∼ξ₀, hrank, hlt, hn, fun h ↦ hαmin ξ₀ hξ₀.ge ?_⟩
        -- If `α` were more normal than `α ⊔ ξ₀`, then `ξ₀` would be more normal than `α`.
        exact hR.congr_left (hR.weaken h fun v ↦ by simp; tauto) fun v ↦ by simp; tauto
      · -- Otherwise take the assertion about `ξ₀` on which the relations differ.
        have hS : ¬RationalClosure C K ξ₀ η₀ := fun h ↦
          hlt (hmore ξ₀ η₀ h fun hRξ ↦ hdiff (iff_of_true h hRξ))
        exact ⟨ξ₀, η₀, hξ₀, by_contra fun h ↦ hdiff (iff_of_false hS h), hS, hlt⟩
    refine ⟨⟨γ, δ, hγ, hγδ, hn⟩, fun ξ η h hnR ↦ ⟨γ, δ, hγδ, hn, ?_⟩⟩
    -- This assertion serves as a defense: `α` is more normal than `ξ`, but not than `γ`, so `γ` is
    -- more normal than `ξ`.
    exact hR.congr_left (hR.or_not_of_or_not (α := ξ) (β := γ) (γ := α)
      (hR.congr_left (hmore ξ η h hnR) fun v ↦ by simp; tauto)
      fun h' ↦ hαγ (hR.congr_left h' fun v ↦ by simp; tauto)) fun v ↦ by simp; tauto
  · -- Second case: for every formula of rank at least `τ` there is a more normal one of rank at
    -- least `τ`.
    push Not at hA
    -- For each `ξ` of rank at least `τ`, take such a formula `π` for `θ = ξ ⊔ ξ₀`, whose rank is
    -- `τ`. Then only `R` contains `π ⊔ θ |~ ∼θ`, and `π ⊔ θ` is more normal than `ξ`.
    have hdefense : ∀ ξ, (τ : WithTop Ordinal.{v}) ≤ rank C K ξ → ∃ ε ζ, rank C K ε = τ ∧ R ε ζ ∧
        ¬RationalClosure C K ε ζ ∧ MoreNormal R ε ξ := by
      intro ξ hξ
      obtain ⟨hθ, -⟩ := rank_or_eq_and_not hξ₀ hξ
      obtain ⟨π, hπ, hlt⟩ := hA (ξ ⊔ ξ₀) hθ.ge
      obtain ⟨hrank, hn⟩ := rank_or_eq_and_not hθ hπ
      exact ⟨π ⊔ (ξ ⊔ ξ₀), ∼(ξ ⊔ ξ₀), hrank, hlt, hn,
        hR.congr_left (hR.weaken hlt fun v ↦ by simp; tauto) fun v ↦ by simp; tauto⟩
    obtain ⟨γ, δ, hγ, hγδ, hn, -⟩ := hdefense ξ₀ hξ₀.ge
    refine ⟨⟨γ, δ, hγ, hγδ, hn⟩, fun ξ η h hnR ↦ ?_⟩
    obtain ⟨ε, ζ, -, hε⟩ := hdefense ξ (hge ξ η h hnR)
    exact ⟨ε, ζ, hε⟩

/-- **Characterization of rational closure by ranks**: an admissible knowledge base has a rational
closure, and this contains `α |~ β` iff the rank of `α` is smaller than that of `α ⊓ ∼β`, or `α` has
no rank. Lehmann, Magidor (1992), Theorem 5.17. -/
theorem isRationalClosure_rationalClosure (hK : IsAdmissible C K) :
    IsRationalClosure C K (RationalClosure C K) where
  isRational := isRational_rationalClosure
  satisfies := satisfies_rationalClosure
  isPreferableTo _ hR hRK hne := hK.isPreferableTo_rationalClosure hR hRK hne

/-- Every finite knowledge base has exactly one rational closure, the relation defined by the ranks.
Lehmann, Magidor (1992), Theorem 5.17 with Lemma 2.24. -/
theorem isRationalClosure_iff_of_finite (hK : K.Finite) :
    IsRationalClosure C K R ↔ R = RationalClosure C K := by
  -- Finite knowledge bases are admissible, and rational closures are unique.
  have h := isRationalClosure_rationalClosure (isAdmissible_of_finite (C := C) hK)
  exact ⟨fun hR ↦ hR.unique h, fun heq ↦ heq ▸ h⟩

/-! ### Assertions that the rational closure does not add -/

/-- The relation obtained by using `T` for the formulas that are inconsistent for `R`. In terms of
models, the states of a model of `T` are put on top of the states of a model of `R`. Lehmann,
Magidor (1992), proof of Lemma 5.16. -/
def Stack (R T : L → L → Prop) (α β : L) : Prop := (¬R α ⊥ ∧ R α β) ∨ (R α ⊥ ∧ T α β)

omit [C.IsCompact] in
/-- If both relations are rational, then so is the combined one. Lehmann, Magidor (1992), proof of
Lemma 5.16.

Deviation: the paper combines models; this is a direct proof of the rules. -/
theorem isRational_stack {T : L → L → Prop} (hR : IsRational C R) (hT : IsRational C T) :
    IsRational C (Stack R T) := by
  -- Inconsistent formulas have all consequences.
  have hbot : ∀ {α}, R α ⊥ → ∀ β, R α β := fun h _ ↦
    hR.weaken h fun v hv ↦ (v.not_holds_bot hv).elim
  -- If `α |~ β`, then `α ⊓ β` is inconsistent iff `α` is.
  have hand : ∀ {α β}, R α β → (R (α ⊓ β) ⊥ ↔ R α ⊥) := fun h ↦ (hR.iff_and_left h).symm
  refine ⟨⟨⟨fun α ↦ ?_, fun α β γ hαβ hγ ↦ ?_, fun α β γ hαβ hα ↦ ?_, fun α β γ hγ hβ ↦ ?_,
    fun α β γ hβ hγ ↦ ?_⟩, fun α β γ hα hβ ↦ ?_⟩, fun α β γ hn hβ hγ ↦ ?_⟩
  · -- Reflexivity holds in both relations.
    by_cases h : R α ⊥
    · exact .inr ⟨h, hT.reflexivity α⟩
    · exact .inl ⟨h, hR.reflexivity α⟩
  · -- Left logical equivalence: equivalent formulas are both consistent or both inconsistent.
    have h := hR.leftLogicalEquivalence α β
    have h' := hR.leftLogicalEquivalence β α ⊥ (mem_of_taut₁ hαβ fun v ↦ by simp; tauto)
    exact hγ.imp (fun hγ ↦ ⟨fun hb ↦ hγ.1 (h' hb), h γ hαβ hγ.2⟩)
      fun hγ ↦ ⟨h ⊥ hαβ hγ.1, hT.leftLogicalEquivalence α β γ hαβ hγ.2⟩
  · -- Right weakening holds in both relations.
    exact hα.imp (fun hα ↦ ⟨hα.1, hR.rightWeakening α β γ hαβ hα.2⟩)
      fun hα ↦ ⟨hα.1, hT.rightWeakening α β γ hαβ hα.2⟩
  · -- Cut: `α ⊓ β` is consistent iff `α` is.
    rcases hβ with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
    · exact .inl ⟨hα, hR.cut α β γ (hγ.resolve_right fun h ↦ hα ((hand hβ).1 h.1)).2 hβ⟩
    · exact .inr ⟨hα, hT.cut α β γ
        (hγ.resolve_left fun h ↦ h.1 ((hand (hbot hα β)).2 hα)).2 hβ⟩
  · -- Cautious monotonicity: the same.
    rcases hβ with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
    · exact .inl ⟨mt (hand hβ).1 hα, hR.cautiousMonotonicity α β γ hβ
        (hγ.resolve_right fun h ↦ hα h.1).2⟩
    · exact .inr ⟨(hand (hbot hα β)).2 hα, hT.cautiousMonotonicity α β γ hβ
        (hγ.resolve_left fun h ↦ h.1 hα).2⟩
  · -- Or: `α ⊔ β` is inconsistent iff both disjuncts are. Inconsistent disjuncts have the
    -- consequence `γ` for `R` as well.
    have hα' : R α γ := hα.elim And.right fun h ↦ hbot h.1 γ
    have hβ' : R β γ := hβ.elim And.right fun h ↦ hbot h.1 γ
    by_cases h : R (α ⊔ β) ⊥
    · have h₁ : R α ⊥ := h |> fun h ↦ hR.congr_left (hR.cautiousMonotonicity _ α ⊥ (hbot h α) h)
        fun v ↦ by simp; tauto
      have h₂ : R β ⊥ := h |> fun h ↦ hR.congr_left (hR.cautiousMonotonicity _ β ⊥ (hbot h β) h)
        fun v ↦ by simp; tauto
      exact .inr ⟨h, hT.or α β γ (hα.resolve_left fun h ↦ h.1 h₁).2
        (hβ.resolve_left fun h ↦ h.1 h₂).2⟩
    · exact .inl ⟨h, hR.or α β γ hα' hβ'⟩
  · -- Rational monotonicity: if `α` is consistent and `α |~ ∼β` fails, then `α ⊓ β` is consistent.
    rcases hγ with ⟨hα, hγ⟩ | ⟨hα, hγ⟩
    · have hβ' : ¬R α (∼β) := fun h ↦ hβ (.inl ⟨hα, h⟩)
      refine hn (.inl ⟨fun h ↦ hβ' ?_, hR.and_of_not hγ hβ'⟩)
      exact hR.weaken (hR.s _ _ _ h) fun v ↦ by simp
    · exact hn (.inr ⟨(hand (hbot hα β)).2 hα,
        hT.and_of_not hγ fun h ↦ hβ (.inr ⟨hα, h⟩)⟩)

/-- The rational closure, if it exists, only contains `α |~ ⊥` if this is preferentially entailed.
Lehmann, Magidor (1992), Lemma 5.16. -/
theorem IsRationalClosure.bot_iff (h : IsRationalClosure C K R) :
    R α ⊥ ↔ PreferentialClosure C K α ⊥ := by
  refine ⟨fun hα ↦ ?_, fun hα ↦ hα R h.isRational.toIsPreferential h.satisfies⟩
  -- Let `T` be a rational extension of the preferential closure with the same inconsistent
  -- formulas. Use it for the formulas that are inconsistent for `R`.
  obtain ⟨T, hT, hle, hbot⟩ :=
    (isPreferential_preferentialClosure (C := C) (K := K)).exists_isRational_extension
  have hstack := isRational_stack h.isRational hT
  have hsat : Satisfies (Stack R T) K := fun p hp ↦ by
    by_cases hp₁ : R p.1 ⊥
    · exact .inr ⟨hp₁, hle _ _ (satisfies_preferentialClosure p hp)⟩
    · exact .inl ⟨hp₁, h.satisfies p hp⟩
  -- The new relation only contains assertions of `R`. So `R` is not preferable to it, and both are
  -- equal.
  have heq : Stack R T = R := by
    by_contra hne
    obtain ⟨γ, δ, hγ, hγ', -⟩ := (h.isPreferableTo _ hstack hsat hne).exists_attack
    exact hγ' (hγ.elim And.right fun h' ↦
      h.isRational.weaken h'.1 fun v hv ↦ (v.not_holds_bot hv).elim)
  -- Hence `α |~ ⊥` is in `T`.
  have hα' : Stack R T α ⊥ := by rw [heq]; exact hα
  exact hbot α (hα'.resolve_left fun h' ↦ h'.1 hα).2

omit [C.IsCompact] in
/-- The rational closure, if it exists, only contains `⊤ |~ α` if this is preferentially entailed.
Lehmann, Magidor (1992), Lemma 5.15. -/
theorem IsRationalClosure.top_iff [C.IsCompact] (h : IsRationalClosure C K R) :
    R ⊤ α ↔ PreferentialClosure C K ⊤ α := by
  refine ⟨fun hα ↦ ?_, fun hα ↦ hα R h.isRational.toIsPreferential h.satisfies⟩
  -- By Theorem 4.2 it suffices that all rational extensions `R'` of `K` contain `⊤ |~ α`.
  refine forall_isRational_iff.1 fun R' hR' hK ↦ ?_
  by_contra hn
  -- Otherwise `R` is preferable to `R'`, so there is an assertion that only `R'` contains, about a
  -- formula that is more normal than `⊤` for `R'`. But then `⊤` is inconsistent for `R'`.
  obtain ⟨γ, δ, -, -, hlt⟩ := (h.isPreferableTo R' hR' hK fun heq ↦ hn (heq ▸ hα)).exists_defense
    ⊤ α hα hn
  exact hn (hR'.congr_left (hR'.weaken hlt fun v ↦ by simp) fun v ↦ by simp)

end KLM

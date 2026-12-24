/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.NonmonotonicReasoning.KLM.Basic
public import Mathlib.Tactic.TFAE

/-!
# Derived rules of the systems C, CM, P, M and R

Rules that hold for all consequence relations of a system, and the inclusions between systems. They
are used in the proofs of the representation theorems.

## Main results

* `KLM.IsCumulative.equivalence`, `and`, `mpc`: derived rules of the system C. Kraus, Lehmann,
  Magidor (1990), Lemma 3.3.
* `KLM.IsCumulative.monotonicity_tfae`: monotonicity, the easy half of the deduction theorem and
  transitivity are equivalent. Kraus, Lehmann, Magidor (1990), Lemma 3.4.
* `KLM.IsPreferential.s`, `d`: derived rules of the system P. Kraus, Lehmann, Magidor (1990),
  Lemmas 5.2 and 5.4.
* `KLM.IsCumulativeMonotonic.isLoopCumulative`: the system CM contains CL.
* `KLM.isMonotonic_iff`: the system M is given by reflexivity, right weakening, monotonicity, And
  and Or. Kraus, Lehmann, Magidor (1990), Lemma 7.3.
* `KLM.IsMonotonic.isCumulativeMonotonic`, `KLM.IsMonotonic.isRational`: the system M contains CM, R
  and hence P.
* `KLM.IsCumulative.isClosed_consequences`: in a compact logic, the consequences of a formula form a
  theory.
* `KLM.IsRational.disjunctiveRationality`, `KLM.IsRational.negationRationality`: rational
  monotonicity is the strongest of the three rationality rules. Lehmann, Magidor (1992), Lemmas 3.2
  and 3.5.

## Implementation notes

* Logical equivalences and implications between formulas are given as statements about valuations,
  which `simp` and `tauto` prove. The lemmas `congr_left`, `weaken` and `weaken₂` apply left logical
  equivalence and right weakening in this form.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990).
* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

namespace KLM

open Tarskian ConsequenceSystem

variable {L : Type*} [Connectives L] {C : ConsequenceSystem L} [C.IsClassical] {R : L → L → Prop}
  {α β γ δ : L}

/-! ### The system C -/

namespace IsCumulative

/-- Left logical equivalence, for formulas with the same truth value under all valuations. -/
theorem congr_left (h : IsCumulative C R) (hα : R α γ)
    (heq : ∀ v : Valuation L, v.Holds α ↔ v.Holds β) : R β γ :=
  -- The bi-implication is a tautology.
  h.leftLogicalEquivalence α β γ (mem_of_taut₀ fun v ↦ v.holds_iff.2 (heq v)) hα

/-- Right weakening, for tautological implications. -/
theorem weaken (h : IsCumulative C R) (hα : R α β)
    (himp : ∀ v : Valuation L, v.Holds β → v.Holds γ) : R α γ :=
  -- The implication is a tautology.
  h.rightWeakening β γ α (mem_of_taut₀ fun v ↦ (v.holds_imp β γ).2 (himp v)) hα

/-- Tautological implications are consequences. Kraus, Lehmann, Magidor (1990), remark after (3). -/
theorem of_taut (h : IsCumulative C R) (himp : ∀ v : Valuation L, v.Holds α → v.Holds β) :
    R α β :=
  -- By reflexivity and right weakening.
  h.weaken (h.reflexivity α) himp

/-- Equivalence is a derived rule of C. Kraus, Lehmann, Magidor (1990), Lemma 3.3. -/
theorem equivalence (h : IsCumulative C R) : Rule.Equivalence R := by
  intro α β γ hαβ hβα hαγ
  -- By cautious monotonicity `α ⊓ β |~ γ`. Exchange the conjuncts, and cut `α`.
  exact h.cut β α γ (h.congr_left (h.cautiousMonotonicity α β γ hαβ hαγ) fun v ↦ by simp; tauto)
    hβα

/-- And is a derived rule of C. Kraus, Lehmann, Magidor (1990), Lemma 3.3. -/
theorem and (h : IsCumulative C R) : Rule.And R := by
  intro α β γ hβ hγ
  -- `α ⊓ β ⊓ γ |~ β ⊓ γ` is a tautological implication. Cut `γ`, which follows from `α ⊓ β` by
  -- cautious monotonicity, and then `β`.
  exact h.cut α β _ (h.cut (α ⊓ β) γ _ (h.of_taut fun v ↦ by simp; tauto)
    (h.cautiousMonotonicity α β γ hβ hγ)) hβ

/-- Right weakening for two consequences: by And, they can be used together. -/
theorem weaken₂ (h : IsCumulative C R) (hβ : R α β) (hγ : R α γ)
    (himp : ∀ v : Valuation L, v.Holds β → v.Holds γ → v.Holds δ) : R α δ :=
  -- Weaken the conjunction of both consequences.
  h.weaken (h.and α β γ hβ hγ) fun v hv ↦ himp v ((v.holds_and β γ).1 hv).1
    ((v.holds_and β γ).1 hv).2

/-- Modus ponens in the consequent is a derived rule of C. Kraus, Lehmann, Magidor (1990),
Lemma 3.3. -/
theorem mpc (h : IsCumulative C R) : Rule.MPC R :=
  -- Use both consequences together.
  fun _ _ _ himp hβ ↦ h.weaken₂ himp hβ fun v ↦ by simp

/-- If `α ⊔ β |~ α`, then `α ⊔ β` has all consequences of `α`. Kraus, Lehmann, Magidor (1990),
Lemma 3.3, rule (9). -/
theorem or_of_or_left (h : IsCumulative C R) (hα : R (α ⊔ β) α) (hγ : R α γ) : R (α ⊔ β) γ :=
  -- `α` and `α ⊔ β` are consequences of each other.
  h.equivalence α (α ⊔ β) γ (h.of_taut fun v ↦ by simp; tauto) hα hγ

omit [C.IsClassical] in
/-- If `β` is a consequence of `α`, then `α` and `α ⊓ β` have the same consequences. Kraus, Lehmann,
Magidor (1990), Lemma 3.2. -/
theorem iff_and_left (h : IsCumulative C R) (hβ : R α β) : R α γ ↔ R (α ⊓ β) γ :=
  -- (→) is cautious monotonicity, (←) is cut.
  ⟨h.cautiousMonotonicity α β γ hβ, fun hγ ↦ h.cut α β γ hγ hβ⟩

/-- In the presence of the rules of C, monotonicity, the easy half of the deduction theorem and
transitivity are equivalent. Kraus, Lehmann, Magidor (1990), Lemma 3.4. -/
theorem monotonicity_tfae (h : IsCumulative C R) :
    [Rule.Monotonicity R C, Rule.EHD R, Rule.Transitivity R].TFAE := by
  tfae_have 1 → 2 := by
    -- By monotonicity `α ⊓ β |~ β ⟹ γ`, and also `α ⊓ β |~ β`.
    intro hM α β γ hγ
    exact h.mpc _ β γ (hM _ α _ (mem_of_taut₀ fun v ↦ by simp; tauto) hγ)
      (h.of_taut fun v ↦ by simp)
  tfae_have 2 → 1 := by
    -- If `⊨ α ⟹ β` and `β |~ γ`, then `β |~ α ⟹ γ`, so `β ⊓ α |~ γ`; and `β ⊓ α` is equivalent
    -- to `α`.
    intro hE α β γ hαβ hγ
    refine h.leftLogicalEquivalence (β ⊓ α) α γ (mem_of_taut₁ hαβ fun v ↦ by simp) ?_
    exact hE β α γ (h.weaken hγ fun v ↦ by simp; tauto)
  tfae_have 1 → 3 := by
    -- By monotonicity `α ⊓ β |~ γ`; cut `β`.
    exact fun hM α β γ hβ hγ ↦
      h.cut α β γ (hM _ β γ (mem_of_taut₀ fun v ↦ by simp) hγ) hβ
  tfae_have 3 → 1 := by
    -- `⊨ α ⟹ β` implies `α |~ β`.
    exact fun hT α β γ hαβ hγ ↦ hT α β γ (h.rightWeakening α β α hαβ (h.reflexivity α)) hγ
  tfae_finish

/-- In a compact logic, the consequences of a formula form a theory. This is the main step in the
proof of Kraus, Lehmann, Magidor (1990), Lemma 3.18. -/
theorem isClosed_consequences [hC : C.IsCompact] (h : IsCumulative C R) (α : L) :
    C.IsClosed {β | R α β} := by
  -- By compactness it suffices to consider finitely many consequences `Y` of `α`.
  have key : ∀ Y : Set L, Y.Finite → Y ⊆ {β | R α β} → ∀ β, β ∈ C Y → R α β := by
    intro Y hY
    induction Y, hY using Set.Finite.induction_on with
    | empty =>
      -- A tautology is a consequence of every formula, by right weakening.
      exact fun _ β hβ ↦ h.rightWeakening α β α (mem_of_taut₁ hβ fun v hv ↦ by simp [hv])
        (h.reflexivity α)
    | @insert γ Y _ _ ih =>
      -- If `β` follows from `Y` and `γ`, then `γ ⟹ β` follows from `Y`; use modus ponens.
      intro hsub β hβ
      exact h.mpc α γ β (ih ((Set.subset_insert _ _).trans hsub) _ (mem_insert_iff.1 hβ))
        (hsub (Set.mem_insert _ _))
  refine ClosureOperator.isClosed_iff_closure_le.2 fun β hβ ↦ ?_
  obtain ⟨Y, hY, hYfin, hβY⟩ := hC.exists_finite_subset hβ
  exact key Y hYfin hY β hβY

end IsCumulative

/-- In the presence of left logical equivalence and right weakening, contraposition implies
monotonicity. Kraus, Lehmann, Magidor (1990), Lemma 3.5. -/
theorem Rule.Contraposition.monotonicity (hC : Rule.Contraposition R)
    (hL : Rule.LeftLogicalEquivalence R C) (hW : Rule.RightWeakening R C) :
    Rule.Monotonicity R C := by
  intro α β γ hαβ hγ
  -- From `β |~ γ` get `∼γ |~ ∼β`, weaken this to `∼γ |~ ∼α`, and use contraposition again.
  have h := hC _ _ (hW (∼β) (∼α) _ (mem_of_taut₁ hαβ fun v ↦ by simp; tauto) (hC _ _ hγ))
  -- Remove the double negations.
  exact hW _ _ _ (mem_of_taut₀ fun v ↦ by simp)
    (hL _ _ _ (mem_of_taut₀ fun v ↦ by simp) h)

/-- In the presence of right weakening, the rules S and And imply Cut. So the system P is also given
by reflexivity, left logical equivalence, right weakening, And, Or and cautious monotonicity. Kraus,
Lehmann, Magidor (1990), Lemma 5.3. -/
theorem Rule.S.cut (hS : Rule.S R) (hA : Rule.And R) (hW : Rule.RightWeakening R C) :
    Rule.Cut R :=
  -- By S, `α |~ β ⟹ γ`. Combine this with `α |~ β`, and weaken.
  fun α β γ hγ hβ ↦ hW ((β ⟹ γ) ⊓ β) γ α (mem_of_taut₀ fun v ↦ by simp)
    (hA _ _ _ (hS α β γ hγ) hβ)

/-- In the presence of reflexivity, right weakening, left logical equivalence and And, proof by
cases implies Or. Kraus, Lehmann, Magidor (1990), Lemma 5.4(2). -/
theorem Rule.D.or (hD : Rule.D R) (hR : Rule.Reflexivity R) (hW : Rule.RightWeakening R C)
    (hL : Rule.LeftLogicalEquivalence R C) (hA : Rule.And R) : Rule.Or R := by
  -- First, the rule S: `β ⟹ γ` is a consequence of `α ⊓ β` if `γ` is, and always one of `α ⊓ ∼β`.
  have hS : Rule.S R := fun α β γ hγ ↦ hD α β _
    (hW (α ⊓ ∼β) _ _ (mem_of_taut₀ fun v ↦ by simp; tauto) (hR _))
    (hW γ _ _ (mem_of_taut₀ fun v ↦ by simp; tauto) hγ)
  intro α β γ hα hβ
  -- `α` is equivalent to `(α ⊔ β) ⊓ α`, so `α ⊔ β |~ α ⟹ γ`; and the same holds for `β`.
  have h₁ : R (α ⊔ β) (α ⟹ γ) :=
    hS _ _ _ (hL α _ γ (mem_of_taut₀ fun v ↦ by simp; tauto) hα)
  have h₂ : R (α ⊔ β) (β ⟹ γ) :=
    hS _ _ _ (hL β _ γ (mem_of_taut₀ fun v ↦ by simp; tauto) hβ)
  -- Together with `α ⊔ β` itself, both implications imply `γ`.
  exact hW ((α ⊔ β) ⊓ ((α ⟹ γ) ⊓ (β ⟹ γ))) _ _ (mem_of_taut₀ fun v ↦ by simp; tauto)
    (hA _ _ _ (hR _) (hA _ _ _ h₁ h₂))

/-! ### The system CM -/

namespace IsCumulativeMonotonic

/-- Transitivity is a derived rule of CM. Kraus, Lehmann, Magidor (1990), Section 6.1. -/
theorem transitivity (h : IsCumulativeMonotonic C R) : Rule.Transitivity R :=
  -- In the presence of the rules of C, monotonicity is equivalent to transitivity.
  (h.monotonicity_tfae.out 1 3).1 h.monotonicity

/-- The easy half of the deduction theorem is a derived rule of CM. Kraus, Lehmann, Magidor (1990),
Section 6.1. -/
theorem ehd (h : IsCumulativeMonotonic C R) : Rule.EHD R :=
  -- In the presence of the rules of C, monotonicity is equivalent to this rule.
  (h.monotonicity_tfae.out 1 2).1 h.monotonicity

/-- Loop is a derived rule of CM, so CM contains CL. Kraus, Lehmann, Magidor (1990), Section 6.1. -/
theorem isLoopCumulative (h : IsCumulativeMonotonic C R) : IsLoopCumulative C R where
  toIsCumulative := h.toIsCumulative
  loop k α hstep _ := by
    -- By transitivity, every formula of the chain is a consequence of the first one.
    have key : ∀ i ≤ k, R (α 0) (α i) := by
      intro i
      induction i with
      -- The first formula is a consequence of itself.
      | zero => exact fun _ ↦ h.reflexivity _
      -- One more step of the chain.
      | succ i ih => exact fun hi ↦ h.transitivity _ _ _ (ih (Nat.le_of_succ_le hi)) (hstep i hi)
    exact key k le_rfl

end IsCumulativeMonotonic

/-! ### The system P -/

namespace IsPreferential

/-- The hard half of the deduction theorem is a derived rule of P. Kraus, Lehmann, Magidor (1990),
Lemma 5.2. -/
theorem s (h : IsPreferential C R) : Rule.S R := by
  intro α β γ hγ
  -- `β ⟹ γ` is a consequence of `α ⊓ β` by weakening, and of `α ⊓ ∼β` tautologically.
  have h₁ : R (α ⊓ β) (β ⟹ γ) := h.weaken hγ fun v ↦ by simp; tauto
  have h₂ : R (α ⊓ ∼β) (β ⟹ γ) := h.of_taut fun v ↦ by simp; tauto
  -- The disjunction of both formulas is equivalent to `α`.
  exact h.congr_left (h.or _ _ _ h₁ h₂) fun v ↦ by simp; tauto

/-- Proof by cases is a derived rule of P. Kraus, Lehmann, Magidor (1990), Lemma 5.4. -/
theorem d (h : IsPreferential C R) : Rule.D R :=
  -- The disjunction of `α ⊓ ∼β` and `α ⊓ β` is equivalent to `α`.
  fun α β _ h₁ h₂ ↦ h.congr_left (h.or _ _ _ h₁ h₂) fun v ↦ by simp; tauto

/-- From `α |~ γ` and `β |~ δ` infer `α ⊔ β |~ γ ⊔ δ`. Kraus, Lehmann, Magidor (1990), Lemma 5.5,
rule (19). -/
theorem or_or (h : IsPreferential C R) (hα : R α γ) (hβ : R β δ) : R (α ⊔ β) (γ ⊔ δ) :=
  -- Weaken both consequences, and use Or.
  h.or _ _ _ (h.weaken hα fun v ↦ by simp; tauto) (h.weaken hβ fun v ↦ by simp; tauto)

/-- From `α ⊔ γ |~ γ` and `α |~ β` infer `γ |~ α ⟹ β`. Kraus, Lehmann, Magidor (1990), Lemma 5.5,
rule (20). -/
theorem imp_of_or (h : IsPreferential C R) (hγ : R (α ⊔ γ) γ) (hβ : R α β) : R γ (α ⟹ β) := by
  -- `α` is equivalent to `(α ⊔ γ) ⊓ α`, so `α ⊔ γ |~ α ⟹ β` by the previous rule S.
  have h₁ : R (α ⊔ γ) (α ⟹ β) := h.s _ _ _ (h.congr_left hβ fun v ↦ by simp; tauto)
  -- Add `γ` to the premise by cautious monotonicity; `(α ⊔ γ) ⊓ γ` is equivalent to `γ`.
  exact h.congr_left (h.cautiousMonotonicity _ _ _ hγ h₁) fun v ↦ by simp; tauto

/-- From `α ⊔ β |~ α` and `β ⊔ γ |~ β` infer `α ⊔ β ⊔ γ |~ α`. This is an intermediate step of the
next two rules. -/
theorem or_or_left (h : IsPreferential C R) (hα : R (α ⊔ β) α) (hβ : R (β ⊔ γ) β) :
    R (α ⊔ β ⊔ γ) α := by
  -- By (19), `α ⊔ β ⊔ γ |~ α ⊔ β`.
  have h₁ : R (α ⊔ β ⊔ γ) (α ⊔ β) := h.congr_left
    (h.or_or (h.reflexivity α) hβ) fun v ↦ by simp; tauto
  -- So `α ⊔ β ⊔ γ` has the consequences of `α ⊔ β`, by rule (9).
  exact h.or_of_or_left h₁ hα

/-- From `α ⊔ β |~ α` and `β ⊔ γ |~ β` infer `α ⊔ γ |~ α`. Kraus, Lehmann, Magidor (1990),
Lemma 5.5, rule (21). -/
theorem or_trans (h : IsPreferential C R) (hα : R (α ⊔ β) α) (hβ : R (β ⊔ γ) β) :
    R (α ⊔ γ) α := by
  -- `α ⊔ β ⊔ γ` has the consequence `α`, hence also `α ⊔ γ`. Add the latter to the premise.
  have h₁ := h.or_or_left hα hβ
  have h₂ : R (α ⊔ β ⊔ γ) (α ⊔ γ) := h.weaken h₁ fun v ↦ by simp; tauto
  exact h.congr_left (h.cautiousMonotonicity _ _ _ h₂ h₁) fun v ↦ by simp; tauto

/-- From `α ⊔ β |~ α` and `β ⊔ γ |~ β` infer `α |~ γ ⟹ β`. Kraus, Lehmann, Magidor (1990),
Lemma 5.5, rule (22). -/
theorem imp_of_or_of_or (h : IsPreferential C R) (hα : R (α ⊔ β) α) (hβ : R (β ⊔ γ) β) :
    R α (γ ⟹ β) := by
  -- `β ⊔ γ` is equivalent to `(α ⊔ β ⊔ γ) ⊓ (β ⊔ γ)`, so `α ⊔ β ⊔ γ |~ (β ⊔ γ) ⟹ β` by S.
  have h₁ : R (α ⊔ β ⊔ γ) (β ⊔ γ ⟹ β) := h.s _ _ _ (h.congr_left hβ fun v ↦ by simp; tauto)
  -- Weaken this to `γ ⟹ β`, and add the consequence `α` to the premise.
  have h₂ : R (α ⊔ β ⊔ γ) (γ ⟹ β) := h.weaken h₁ fun v ↦ by simp; tauto
  exact h.congr_left (h.cautiousMonotonicity _ _ _ (h.or_or_left hα hβ) h₂) fun v ↦ by
    simp; tauto

/-- From `α ⊔ β |~ ∼β` infer `α |~ ∼β`. Lehmann, Magidor (1992), Lemma 3.10, rule (15). -/
theorem not_of_or (h : IsPreferential C R) (hβ : R (α ⊔ β) (∼β)) : R α (∼β) := by
  -- `α ⊔ β` also has the consequence `α`. Add it to the premise.
  have hα : R (α ⊔ β) α :=
    h.weaken₂ (h.reflexivity (α ⊔ β)) hβ fun v ↦ by simp; tauto
  exact h.congr_left (h.cautiousMonotonicity _ _ _ hα hβ) fun v ↦ by simp; tauto

/-- From `α ⊔ β ⊔ γ |~ ∼α ⊓ ∼β` infer `β ⊔ γ |~ ∼β`. Lehmann, Magidor (1992), Lemma 3.10,
rule (16). -/
theorem not_of_or_or (h : IsPreferential C R) (hαβ : R (α ⊔ β ⊔ γ) (∼α ⊓ ∼β)) :
    R (β ⊔ γ) (∼β) := by
  -- `α ⊔ β ⊔ γ` also has the consequence `β ⊔ γ`. Add it to the premise.
  have hβγ : R (α ⊔ β ⊔ γ) (β ⊔ γ) :=
    h.weaken₂ (h.reflexivity (α ⊔ β ⊔ γ)) hαβ fun v ↦ by simp; tauto
  exact h.weaken (h.congr_left (h.cautiousMonotonicity _ _ _ hβγ hαβ) fun v ↦ by simp; tauto)
    fun v ↦ by simp

/-- From `α ⊔ β |~ ∼α` infer `α ⊔ β ⊔ γ |~ ∼α`. Lehmann, Magidor (1992), Lemma 3.10, rule (17). -/
theorem or_or_not (h : IsPreferential C R) (hα : R (α ⊔ β) (∼α)) : R (α ⊔ β ⊔ γ) (∼α) := by
  -- If neither `α` nor `β` holds, then `∼α` holds. Combine both cases with Or.
  have h₁ : R (∼α ⊓ ∼β ⊓ γ) (∼α) := h.of_taut fun v ↦ by simp; tauto
  exact h.congr_left (h.or _ _ _ hα h₁) fun v ↦ by simp; tauto

end IsPreferential

/-! ### The system R -/

/-- A preferential relation that satisfies disjunctive rationality satisfies negation rationality.
Lehmann, Magidor (1992), Lemma 3.2. -/
theorem IsPreferential.negationRationality (h : IsPreferential C R)
    (hD : Rule.DisjunctiveRationality R) : Rule.NegationRationality R :=
  -- `α` is equivalent to the disjunction of `α ⊓ γ` and `α ⊓ ∼γ`.
  fun _ _ _ h₁ h₂ hβ ↦ hD _ _ _ h₁ h₂ (h.congr_left hβ fun v ↦ by simp; tauto)

namespace IsRational

omit [C.IsClassical] in
/-- Rational monotonicity in positive form: from `α |~ γ` infer `α ⊓ β |~ γ`, unless `α |~ ∼β`. -/
theorem and_of_not (h : IsRational C R) (hγ : R α γ) (hβ : ¬R α (∼β)) : R (α ⊓ β) γ :=
  -- Otherwise the rule would exclude `α |~ γ`.
  by_contra fun hn ↦ h.rationalMonotonicity α β γ hn hβ hγ

/-- Rational relations satisfy disjunctive rationality. Lehmann, Magidor (1992), Lemma 3.5. -/
theorem disjunctiveRationality (h : IsRational C R) : Rule.DisjunctiveRationality R := by
  intro α β γ hα hβ hγ
  by_cases hn : R (α ⊔ β) (∼α)
  · -- If `α ⊔ β |~ ∼α`, then `α ⊔ β |~ β`. Add this consequence to the premise to get `β |~ γ`.
    have hβ' : R (α ⊔ β) β := h.weaken₂ (h.reflexivity (α ⊔ β)) hn fun v ↦ by simp; tauto
    exact hβ (h.congr_left (h.cautiousMonotonicity _ _ _ hβ' hγ) fun v ↦ by simp; tauto)
  · -- Otherwise `(α ⊔ β) ⊓ α |~ γ` by rational monotonicity, and this premise is equivalent to `α`.
    exact hα (h.congr_left (h.and_of_not hγ hn) fun v ↦ by simp; tauto)

/-- Rational relations satisfy negation rationality. Lehmann, Magidor (1992), Lemmas 3.2 and
3.5. -/
theorem negationRationality (h : IsRational C R) : Rule.NegationRationality R :=
  -- It follows from disjunctive rationality.
  h.toIsPreferential.negationRationality h.disjunctiveRationality

/-- From `α ⊔ γ |~ ∼α`, but not `β ⊔ γ |~ ∼β`, infer `α ⊔ β |~ ∼α`. Lehmann, Magidor (1992),
Lemma 3.11. -/
theorem or_not_of_or_not (h : IsRational C R) (hα : R (α ⊔ γ) (∼α)) (hβ : ¬R (β ⊔ γ) (∼β)) :
    R (α ⊔ β) (∼α) := by
  -- By rule (17), `α ⊔ β ⊔ γ |~ ∼α`.
  have h₁ : R (α ⊔ β ⊔ γ) (∼α) := h.congr_left (h.or_or_not (γ := β) hα) fun v ↦ by simp; tauto
  -- By rule (16), not `α ⊔ β ⊔ γ |~ ∼(α ⊔ β)`.
  have h₂ : ¬R (α ⊔ β ⊔ γ) (∼(α ⊔ β)) := fun hn ↦
    hβ (h.not_of_or_or (h.weaken hn fun v ↦ by simp))
  -- So `α ⊔ β` can be added to the premise, by rational monotonicity.
  exact h.congr_left (h.and_of_not h₁ h₂) fun v ↦ by simp; tauto

end IsRational

/-! ### The system M -/

namespace IsMonotonic

/-- Monotonicity is a derived rule of M, so M contains CM. Kraus, Lehmann, Magidor (1990),
Lemma 3.5. -/
theorem isCumulativeMonotonic (h : IsMonotonic C R) : IsCumulativeMonotonic C R where
  toIsCumulative := h.toIsCumulative
  -- Contraposition implies monotonicity.
  monotonicity := h.contraposition.monotonicity h.leftLogicalEquivalence h.rightWeakening

/-- Or is a derived rule of M, so M contains P. Kraus, Lehmann, Magidor (1990), Lemma 7.2. -/
theorem isPreferential (h : IsMonotonic C R) : IsPreferential C R where
  toIsCumulative := h.toIsCumulative
  or α β γ hα hβ := by
    -- By contraposition `∼γ |~ ∼α` and `∼γ |~ ∼β`, so `∼γ |~ ∼(α ⊔ β)`.
    have h₁ : R (∼γ) (∼(α ⊔ β)) := h.weaken₂ (h.contraposition _ _ hα) (h.contraposition _ _ hβ)
      fun v ↦ by simp; tauto
    -- Use contraposition again, and remove the double negations.
    exact h.weaken (h.congr_left (h.contraposition _ _ h₁) fun v ↦ by simp; tauto)
      fun v ↦ by simp

/-- Rational monotonicity is a derived rule of M, so M contains R. Kraus, Lehmann, Magidor (1990),
Section 5.4. -/
theorem isRational (h : IsMonotonic C R) : IsRational C R where
  toIsPreferential := h.isPreferential
  -- By monotonicity, a consequence of `α` is always one of `α ⊓ β`.
  rationalMonotonicity α β γ hαβ _ hα := hαβ (h.isCumulativeMonotonic.monotonicity _ α γ
    (mem_of_taut₀ fun v ↦ by simp; tauto) hα)

end IsMonotonic

/-- A consequence relation is monotonic iff it satisfies reflexivity, right weakening, monotonicity,
And and Or. Kraus, Lehmann, Magidor (1990), Lemma 7.3. -/
theorem isMonotonic_iff : IsMonotonic C R ↔ Rule.Reflexivity R ∧ Rule.RightWeakening R C ∧
    Rule.Monotonicity R C ∧ Rule.And R ∧ Rule.Or R := by
  constructor
  · -- (→) These are rules or derived rules of M.
    exact fun h ↦ ⟨h.reflexivity, h.rightWeakening, h.isCumulativeMonotonic.monotonicity, h.and,
      h.isPreferential.or⟩
  · -- (←) First, a deduction theorem: `α |~ β` implies `γ |~ α ⟹ β` for all `γ`. For, `α ⟹ β` is
    -- a consequence of `α` and of `∼α`, hence of their disjunction, which is a tautology.
    rintro ⟨hR, hW, hM, hA, hO⟩
    have key : ∀ α β γ, R α β → R γ (α ⟹ β) := by
      intro α β γ hβ
      have h₁ : R α (α ⟹ β) := hW _ _ _ (mem_of_taut₀ fun v ↦ by simp; tauto) hβ
      have h₂ : R (∼α) (α ⟹ β) := hW _ _ _ (mem_of_taut₀ fun v ↦ by simp; tauto) (hR _)
      exact hM γ (α ⊔ ∼α) _ (mem_of_taut₀ fun v ↦ by simp; tauto) (hO _ _ _ h₁ h₂)
    -- And in the consequent, followed by weakening.
    have weaken₂ : ∀ {α β γ δ}, R α β → R α γ →
        (∀ v : Valuation L, v.Holds β → v.Holds γ → v.Holds δ) → R α δ := fun hβ hγ himp ↦
      hW _ _ _ (mem_of_taut₀ fun v ↦ (v.holds_imp _ _).2 fun hv ↦
        himp v ((v.holds_and _ _).1 hv).1 ((v.holds_and _ _).1 hv).2) (hA _ _ _ hβ hγ)
    refine ⟨⟨hR, fun α β γ hαβ hγ ↦ ?_, hW, fun α β γ hγ hβ ↦ ?_, fun α β γ _ hγ ↦ ?_⟩,
      fun α β hβ ↦ ?_⟩
    · -- Left logical equivalence is a special case of monotonicity.
      exact hM β α γ (mem_of_taut₁ hαβ fun v ↦ by simp; tauto) hγ
    · -- Cut: `α |~ α ⊓ β ⟹ γ` by the deduction theorem. Combine this with `α |~ α ⊓ β`.
      exact weaken₂ (key _ _ α hγ) (hA _ _ _ (hR α) hβ) fun v ↦ by simp
    · -- Cautious monotonicity is a special case of monotonicity.
      exact hM _ α γ (mem_of_taut₀ fun v ↦ by simp; tauto) hγ
    · -- Contraposition: `∼β |~ α ⟹ β` by the deduction theorem. Combine this with `∼β |~ ∼β`.
      exact weaken₂ (key _ _ (∼β) hβ) (hR _) fun v ↦ by simp; tauto

end KLM

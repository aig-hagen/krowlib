/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.NonmonotonicReasoning.KLM.DerivedRules

/-!
# Preference between rational consequence relations

The strict partial order between rational consequence relations that defines rational closure.
Lehmann, Magidor (1992), Section 5.3.

## Main definitions

* `KLM.MoreNormal R α β` (`α < β` in the literature): `∼β` is a consequence of `α ⊔ β`.
* `KLM.IsPreferableTo R₀ R₁` (`R₀ ≺ R₁`): the preference between rational relations.

## Main results

* `KLM.IsRational.moreNormal_or`, `KLM.IsRational.moreNormal_trans`: for a rational relation, `<` is
  modular and transitive.
* `KLM.IsPreferableTo.asymm`, `KLM.IsPreferableTo.irrefl`, `KLM.IsPreferableTo.trans`: preference is
  a strict partial order on rational relations. Lehmann, Magidor (1992), Lemma 5.6.

## Implementation notes

* Formulas that are inconsistent for `R` satisfy `α < α`, so `<` is a strict order only on
  consistent formulas. The lemmas here hold for all formulas.

## References

* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

namespace KLM

open Tarskian ConsequenceSystem

variable {L : Type*} [Connectives L] {C : ConsequenceSystem L} [C.IsClassical]
  {R R₀ R₁ R₂ : L → L → Prop} {α β γ δ : L}

/-! ### Definitions -/

omit [C.IsClassical] in
/-- `α` is more normal than `β` for `R`, written `α < β`: `∼β` is a consequence of `α ⊔ β`. Lehmann,
Magidor (1992), Section 5.3. -/
def MoreNormal (R : L → L → Prop) (α β : L) : Prop := R (α ⊔ β) (∼β)

omit [C.IsClassical] in
/-- `R₀` is preferable to `R₁`, written `R₀ ≺ R₁`. First, `R₁` contains an assertion `α |~ β` that
`R₀` does not contain, but all assertions of `R₀` about formulas that `R₀` considers more normal
than `α` are also in `R₁`. Second, for every assertion `γ |~ δ` that only `R₀` contains, there is an
assertion that only `R₁` contains, about a formula that `R₁` considers more normal than `γ`.
Lehmann, Magidor (1992), Definition 5.5. -/
structure IsPreferableTo (R₀ R₁ : L → L → Prop) : Prop where
  /-- An unsupported assertion of `R₁`. -/
  exists_attack : ∃ α β, R₁ α β ∧ ¬R₀ α β ∧ ∀ γ, MoreNormal R₀ γ α → ∀ δ, R₀ γ δ → R₁ γ δ
  /-- `R₀` can be defended against each attack of the same kind. -/
  exists_defense : ∀ γ δ, R₀ γ δ → ¬R₁ γ δ → ∃ ε ζ, R₁ ε ζ ∧ ¬R₀ ε ζ ∧ MoreNormal R₁ ε γ

/-! ### Normality -/

namespace IsRational

/-- If `α` is more normal than `ξ ⊓ ∼η`, but `ξ |~ η` does not hold, then `α` is more normal than
`ξ`. Used in the proof of Lehmann, Magidor (1992), Theorem 5.17. -/
theorem moreNormal_of_and_not (h : IsRational C R) {ξ η : L}
    (hα : MoreNormal R α (ξ ⊓ ∼η)) (hξ : ¬R ξ η) : MoreNormal R α ξ := by
  by_contra hn
  -- `α ⊔ (ξ ⊓ ∼η)` has the consequence `ξ ⟹ η`, and so has `ξ ⊓ η`. Hence `α ⊔ ξ` has it, too.
  have h₁ : R (α ⊔ ξ) (ξ ⟹ η) := h.congr_left (h.or _ _ _
    (h.weaken hα fun v ↦ by simp) (h.of_taut (α := ξ ⊓ η) fun v ↦ by simp; tauto))
    fun v ↦ by simp; tauto
  -- If `α ⊔ ξ |~ ∼ξ` fails, then the premise can be strengthened to `ξ`, by rational monotonicity.
  have h₂ : R ξ (ξ ⟹ η) := h.congr_left (h.and_of_not h₁ hn) fun v ↦ by simp; tauto
  exact hξ (h.weaken₂ (h.reflexivity ξ) h₂ fun v ↦ by simp; tauto)

/-- The relation `<` is modular: if `α < γ`, then `α < β` or `β < γ` for every `β`. This is Lehmann,
Magidor (1992), Lemma 3.11. -/
theorem moreNormal_or (h : IsRational C R) (hαγ : MoreNormal R α γ) (β : L) :
    MoreNormal R α β ∨ MoreNormal R β γ := by
  refine or_iff_not_imp_left.2 fun hn ↦ ?_
  -- Lemma 3.11 with the disjunctions in the other order.
  exact h.congr_left (h.or_not_of_or_not (α := γ) (β := β) (γ := α)
    (h.congr_left hαγ fun v ↦ by simp; tauto)
    fun h' ↦ hn (h.congr_left h' fun v ↦ by simp; tauto)) fun v ↦ by simp; tauto

/-- `α < α` holds only if `α` is inconsistent, i.e. has all consequences. -/
theorem of_moreNormal_self (h : IsRational C R) (hα : MoreNormal R α α) (β : L) : R α β :=
  -- `α` is equivalent to `α ⊔ α`, and it has the consequences `α` and `∼α`.
  h.weaken₂ (h.reflexivity α) (h.congr_left hα fun v ↦ by simp) fun v ↦ by simp; tauto

/-- Inconsistent formulas are the least normal ones. -/
theorem moreNormal_of_self (h : IsRational C R) (hβ : MoreNormal R β β) (α : L) :
    MoreNormal R α β := by
  -- `α ⊔ β` is equivalent to the disjunction of `β`, which has all consequences, and `α ⊓ ∼β`,
  -- which implies `∼β`.
  exact h.congr_left (h.or _ _ _ (h.of_moreNormal_self hβ (∼β))
    (h.of_taut (α := α ⊓ ∼β) fun v ↦ by simp)) fun v ↦ by simp; tauto

/-- The relation `<` is transitive. -/
theorem moreNormal_trans (h : IsRational C R) (hαβ : MoreNormal R α β) (hβγ : MoreNormal R β γ) :
    MoreNormal R α γ := by
  -- By modularity `α < γ` or `γ < β`.
  refine (h.moreNormal_or hαβ γ).elim id fun hγβ ↦ h.moreNormal_of_self ?_ α
  -- In the second case `β ⊔ γ` has the consequences `∼β` and `∼γ`, so it is inconsistent, and so is
  -- `γ`.
  have h₁ : R (β ⊔ γ) ⊥ := h.weaken₂ (h.and _ _ _ hβγ
    (h.congr_left hγβ fun v ↦ by simp; tauto)) (h.reflexivity _) fun v ↦ by simp; tauto
  have h₂ : R (β ⊔ γ) γ := h.weaken h₁ fun v hv ↦ (v.not_holds_bot hv).elim
  exact h.congr_left (h.weaken (h.cautiousMonotonicity _ _ _ h₂ h₁)
    fun v hv ↦ (v.not_holds_bot hv).elim) fun v ↦ by simp; tauto

/-- A disjunction is more normal than `γ` iff one of the disjuncts is. -/
theorem or_moreNormal_iff (h : IsRational C R) :
    MoreNormal R (α ⊔ β) γ ↔ MoreNormal R α γ ∨ MoreNormal R β γ := by
  constructor
  · -- (→) `α ⊔ β ⊔ γ` is equivalent to the disjunction of `α ⊔ γ` and `β ⊔ γ`. Use disjunctive
    -- rationality.
    intro hlt
    by_contra hn
    rw [not_or] at hn
    exact h.disjunctiveRationality _ _ _ hn.1 hn.2 (h.congr_left hlt fun v ↦ by simp; tauto)
  · -- (←) If neither `α` nor `γ` holds, then `∼γ` holds. Use Or.
    rintro (hlt | hlt)
    · exact h.congr_left (h.or _ _ _ hlt (h.of_taut (α := β ⊓ ∼γ) fun v ↦ by simp))
        fun v ↦ by simp; tauto
    · exact h.congr_left (h.or _ _ _ hlt (h.of_taut (α := α ⊓ ∼γ) fun v ↦ by simp))
        fun v ↦ by simp; tauto

/-- A formula that is more normal than a disjunction is more normal than both disjuncts. -/
theorem moreNormal_of_or (h : IsRational C R) (hlt : MoreNormal R α (β ⊔ γ)) :
    MoreNormal R α β ∧ MoreNormal R α γ := by
  -- `α ⊔ β ⊔ γ` has the consequences `∼β` and `∼γ`, hence also `α`. Strengthen the premise by
  -- `α ⊔ β` and by `α ⊔ γ`.
  have key : ∀ {δ}, (∀ v : Valuation L, v.Holds δ → v.Holds (β ⊔ γ)) → MoreNormal R α δ := by
    intro δ hδ
    have h₁ : R (α ⊔ (β ⊔ γ)) (α ⊔ δ) := h.weaken₂ (h.reflexivity _) hlt fun v ↦ by simp; tauto
    refine h.weaken (h.congr_left (h.cautiousMonotonicity _ _ _ h₁ hlt) fun v ↦ ?_) fun v ↦ ?_
    · have := hδ v; simp at this ⊢; tauto
    · have := hδ v; simp at this ⊢; tauto
  exact ⟨key fun v ↦ by simp; tauto, key fun v ↦ by simp; tauto⟩

end IsRational

/-! ### Preference is a strict partial order -/

omit [C.IsClassical] in
/-- Preference is asymmetric. So there is at most one most preferable relation. This holds for all
relations, not only for rational ones. -/
theorem IsPreferableTo.asymm (h : IsPreferableTo R₀ R₁) : ¬IsPreferableTo R₁ R₀ := by
  intro h'
  -- Let `α |~ β` be the assertion of `R₁` that `R₀` does not contain. By preference of `R₁`, there
  -- is an assertion that only `R₀` contains, about a formula that is more normal than `α` for `R₀`.
  obtain ⟨α, β, h₁, h₀, hagree⟩ := h.exists_attack
  obtain ⟨ε, ζ, hε₀, hε₁, hlt⟩ := h'.exists_defense α β h₁ h₀
  -- But `R₁` contains the assertions of `R₀` about such formulas.
  exact hε₁ (hagree ε hlt ζ hε₀)

omit [C.IsClassical] in
/-- Preference is irreflexive. Lehmann, Magidor (1992), Lemma 5.6. -/
theorem IsPreferableTo.irrefl : ¬IsPreferableTo R R :=
  -- It is asymmetric.
  fun h ↦ h.asymm h

/-- Preference between rational relations is transitive. Lehmann, Magidor (1992), Lemma 5.6. The
case distinctions are those of the paper. -/
theorem IsPreferableTo.trans (h₀ : IsRational C R₀) (h₁ : IsRational C R₁) (h₂ : IsRational C R₂)
    (h₀₁ : IsPreferableTo R₀ R₁) (h₁₂ : IsPreferableTo R₁ R₂) : IsPreferableTo R₀ R₂ := by
  -- Let `α` and `γ` be the formulas of the first conditions. Let `W₀₂ ε` say that `R₂`, but not
  -- `R₀`, contains some assertion about `ε`.
  obtain ⟨α, β, hα₁, hα₀, hα⟩ := h₀₁.exists_attack
  obtain ⟨γ, δ, hγ₂, hγ₁, hγ⟩ := h₁₂.exists_attack
  let W₀₂ : L → Prop := fun ε ↦ ∃ ζ, R₂ ε ζ ∧ ¬R₀ ε ζ
  -- If `ε < ζ` only holds for `R₂`, then this is such an assertion about `ε ⊔ ζ`.
  have hnew : ∀ {ε ζ}, MoreNormal R₂ ε ζ → ¬MoreNormal R₀ ε ζ → W₀₂ (ε ⊔ ζ) :=
    fun h h' ↦ ⟨_, h, h'⟩
  -- `α` is consistent for `R₀`, and `γ` for `R₁`, since they do not have all consequences.
  have hαα : ¬MoreNormal R₀ α α := fun h ↦ hα₀ (h₀.of_moreNormal_self h β)
  have hγγ : ¬MoreNormal R₁ γ γ := fun h ↦ hγ₁ (h₁.of_moreNormal_self h δ)
  -- If `ε < α` for `R₀`, then an assertion about `ε` that only `R₂` and not `R₁` contains is not in
  -- `R₀` either.
  have hT₁ : ∀ {ε ζ}, R₂ ε ζ → ¬R₁ ε ζ → MoreNormal R₀ ε α → W₀₂ ε :=
    fun h₂ h₁ hlt ↦ ⟨_, h₂, fun h₀ ↦ h₁ (hα _ hlt _ h₀)⟩
  -- If `ε < γ` for `R₁`, then an assertion about `ε` that only `R₁` and not `R₀` contains is also
  -- in `R₂`.
  have hT₂ : ∀ {ε ζ}, R₁ ε ζ → ¬R₀ ε ζ → MoreNormal R₁ ε γ → W₀₂ ε :=
    fun h₁ h₀ hlt ↦ ⟨_, hγ _ hlt _ h₁, h₀⟩
  -- Comparisons with formulas below `α` or `γ` are preserved.
  have hα' : ∀ {ε ζ}, MoreNormal R₀ ε α → MoreNormal R₀ ε ζ → MoreNormal R₁ ε ζ :=
    fun h h' ↦ hα _ (h₀.or_moreNormal_iff.2 (.inl h)) _ h'
  have hγ' : ∀ {ε ζ}, MoreNormal R₁ ε γ → MoreNormal R₁ ε ζ → MoreNormal R₂ ε ζ :=
    fun h h' ↦ hγ _ (h₁.or_moreNormal_iff.2 (.inl h)) _ h'
  -- First step: there is such an assertion about some `ε` with `ε ≤ α` for `R₀` and `ε ≤ γ` for
  -- `R₁`.
  obtain ⟨ε, hε, hεα, hεγ⟩ : ∃ ε, W₀₂ ε ∧ ¬MoreNormal R₀ α ε ∧ ¬MoreNormal R₁ γ ε := by
    by_cases c₁ : MoreNormal R₂ γ α
    · by_cases c₂ : MoreNormal R₀ γ α
      · -- Case 1(2): take `γ`.
        exact ⟨γ, hT₁ hγ₂ hγ₁ c₂, fun h ↦ hαα (h₀.moreNormal_trans h c₂), hγγ⟩
      · -- Case 1(1): take `γ < α`.
        exact ⟨γ ⊔ α, hnew c₁ c₂, fun h ↦ hαα (h₀.moreNormal_of_or h).2,
          fun h ↦ hγγ (h₁.moreNormal_of_or h).1⟩
    by_cases c₂ : MoreNormal R₁ γ α
    · -- Case 2(1): `γ < α` is only in `R₁` and not in `R₂`, so there is an assertion about some `ξ`
      -- with `ξ < γ ⊔ α` for `R₂` that only `R₂` and not `R₁` contains.
      obtain ⟨ξ, η, hξ₂, hξ₁, hξ⟩ := h₁₂.exists_defense _ _ c₂ c₁
      by_cases c₃ : MoreNormal R₀ ξ (γ ⊔ α)
      · -- Take `ξ`.
        have hξα := (h₀.moreNormal_of_or c₃).2
        have hξγ := (h₁.moreNormal_of_or (hα' hξα c₃)).1
        exact ⟨ξ, hT₁ hξ₂ hξ₁ hξα, fun h ↦ hαα (h₀.moreNormal_trans h hξα),
          fun h ↦ hγγ (h₁.moreNormal_trans h hξγ)⟩
      · -- Take `ξ < γ ⊔ α`.
        exact ⟨ξ ⊔ (γ ⊔ α), hnew hξ c₃,
          fun h ↦ hαα (h₀.moreNormal_of_or (h₀.moreNormal_of_or h).2).2,
          fun h ↦ hγγ (h₁.moreNormal_of_or (h₁.moreNormal_of_or h).2).1⟩
    by_cases c₃ : R₂ α β
    · -- Case 2(2a): take `α`.
      exact ⟨α, ⟨β, c₃, hα₀⟩, hαα, c₂⟩
    -- Case 2(2b): `α |~ β` is only in `R₁` and not in `R₂`, so there is an assertion about some `ξ`
    -- with `ξ < α` for `R₂` that only `R₂` and not `R₁` contains.
    obtain ⟨ξ, η, hξ₂, hξ₁, hξ⟩ := h₁₂.exists_defense _ _ hα₁ c₃
    by_cases c₄ : MoreNormal R₀ ξ α
    · -- Take `ξ`.
      exact ⟨ξ, hT₁ hξ₂ hξ₁ c₄, fun h ↦ hαα (h₀.moreNormal_trans h c₄),
        fun h ↦ c₂ (h₁.moreNormal_trans h (hα' c₄ c₄))⟩
    · -- Take `ξ < α`.
      exact ⟨ξ ⊔ α, hnew hξ c₄, fun h ↦ hαα (h₀.moreNormal_of_or h).2,
        fun h ↦ c₂ (h₁.moreNormal_of_or h).2⟩
  -- Consequences: what is below `ε` for `R₀` is below `α`, and what is below `ε` for `R₁` is below
  -- `γ`.
  have hbelow₀ : ∀ {ξ}, MoreNormal R₀ ξ ε → MoreNormal R₀ ξ α :=
    fun h ↦ (h₀.moreNormal_or h α).resolve_right hεα
  have hbelow₁ : ∀ {ξ}, MoreNormal R₁ ξ ε → MoreNormal R₁ ξ γ :=
    fun h ↦ (h₁.moreNormal_or h γ).resolve_right hεγ
  obtain ⟨ζ, hε₂, hε₀⟩ := hε
  refine ⟨⟨ε, ζ, hε₂, hε₀, fun ξ hξ η hη ↦ ?_⟩, fun φ θ hφ₀ hφ₂ ↦ ?_⟩
  · -- The first condition: if `ξ < ε` for `R₀`, then also for `R₁`. So the assertions about `ξ` are
    -- preserved in both steps.
    exact hγ ξ (hbelow₁ (hα' (hbelow₀ hξ) hξ)) η (hα ξ (hbelow₀ hξ) η hη)
  -- The second condition: let `φ |~ θ` be only in `R₀` and not in `R₂`. We look for an assertion
  -- about some `ξ` with `ξ < φ` for `R₂` that only `R₂` and not `R₀` contains.
  suffices h : ∃ ξ, W₀₂ ξ ∧ MoreNormal R₂ ξ φ by
    obtain ⟨ξ, ⟨η, hη₂, hη₀⟩, hlt⟩ := h
    exact ⟨ξ, η, hη₂, hη₀, hlt⟩
  by_cases c₁ : MoreNormal R₂ ε φ
  · -- Case 1: take `ε`.
    exact ⟨ε, ⟨ζ, hε₂, hε₀⟩, c₁⟩
  by_cases c₂ : MoreNormal R₁ ε φ
  · -- Case 2(1): `ε < φ` is only in `R₁` and not in `R₂`.
    obtain ⟨ξ, η, hξ₂, hξ₁, hξ⟩ := h₁₂.exists_defense _ _ c₂ c₁
    have hξφ := (h₂.moreNormal_of_or hξ).2
    by_cases c₃ : MoreNormal R₀ ξ (ε ⊔ φ)
    · -- Take `ξ`.
      exact ⟨ξ, hT₁ hξ₂ hξ₁ (hbelow₀ (h₀.moreNormal_of_or c₃).1), hξφ⟩
    · -- Take `ξ < ε ⊔ φ`.
      exact ⟨ξ ⊔ (ε ⊔ φ), hnew hξ c₃, h₂.or_moreNormal_iff.2 (.inl hξφ)⟩
  by_cases c₃ : MoreNormal R₀ ε φ
  · -- Case 2(2a): `ε < φ` is only in `R₀` and not in `R₁`.
    obtain ⟨ξ, η, hξ₁, hξ₀, hξ⟩ := h₀₁.exists_defense _ _ c₃ c₂
    have hξγ := hbelow₁ (h₁.moreNormal_of_or hξ).1
    exact ⟨ξ, hT₂ hξ₁ hξ₀ hξγ, hγ' hξγ (h₁.moreNormal_of_or hξ).2⟩
  by_cases c₄ : R₁ φ θ
  · -- Case 2(2b)(i): `φ |~ θ` is only in `R₁` and not in `R₂`.
    obtain ⟨ξ, η, hξ₂, hξ₁, hξ⟩ := h₁₂.exists_defense _ _ c₄ hφ₂
    by_cases c₅ : MoreNormal R₀ ξ φ
    · -- Take `ξ`.
      exact ⟨ξ, hT₁ hξ₂ hξ₁ (hbelow₀ ((h₀.moreNormal_or c₅ ε).resolve_right c₃)), hξ⟩
    · -- Take `ξ < φ`.
      exact ⟨ξ ⊔ φ, hnew hξ c₅, h₂.or_moreNormal_iff.2 (.inl hξ)⟩
  · -- Case 2(2b)(ii): `φ |~ θ` is only in `R₀` and not in `R₁`.
    obtain ⟨ξ, η, hξ₁, hξ₀, hξ⟩ := h₀₁.exists_defense _ _ hφ₀ c₄
    have hξγ := hbelow₁ ((h₁.moreNormal_or hξ ε).resolve_right c₂)
    exact ⟨ξ, hT₂ hξ₁ hξ₀ hξγ, hγ' hξγ hξ⟩

end KLM

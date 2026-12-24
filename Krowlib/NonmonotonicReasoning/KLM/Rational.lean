/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.NonmonotonicReasoning.KLM.Preferential
public import Mathlib.Order.Antisymmetrization

/-!
# Ranked models

Ranked models, i.e. preferential models whose states can be arranged in linearly ordered levels, and
the representation theorem for rational consequence relations.

## Main definitions

* `KLM.IsModular prec`: incomparable elements are related to the same elements.
* `KLM.PreferentialModel.IsRanked W`: the preference relation of `W` is modular.

## Main results

* `KLM.isModular_iff_exists_rank`: a strict partial order is modular iff it compares ranks in a
  linear order. Lehmann, Magidor (1992), Lemma 3.7.
* `KLM.isRational_iff_exists_model`: a consequence relation is rational iff it is defined by a
  ranked model. Lehmann, Magidor (1992), Theorem 3.12.

## References

* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

namespace KLM

open Tarskian ConsequenceSystem SatisfactionSystem

universe u v

/-! ### Modular orders -/

/-- A relation is modular: if `s ≺ t`, then every `u` satisfies `u ≺ t` or `s ≺ u`. Lehmann, Magidor
(1992), Lemma 3.7(2). -/
def IsModular {St : Type*} (prec : St → St → Prop) : Prop :=
  ∀ s t u, prec s t → prec u t ∨ prec s u

/-- A strict partial order is modular iff there is a ranking of its elements in a linear order such
that `s ≺ t` iff the rank of `s` is smaller. Lehmann, Magidor (1992), Lemma 3.7, equivalence of (2)
and (3). -/
theorem isModular_iff_exists_rank {St : Type u} {prec : St → St → Prop}
    (hprec : IsStrictOrder St prec) : IsModular prec ↔
      ∃ (Λ : Type u) (_ : LinearOrder Λ) (rank : St → Λ), ∀ s t, prec s t ↔ rank s < rank t := by
  constructor
  · -- (→) Quotients of preorders have decidable relations only classically.
    intro h
    classical
    -- The relation "not `t ≺ s`" is a total preorder. Rank the elements by its equivalence
    -- classes.
    let _ : Preorder St :=
      { le := fun s t ↦ ¬prec t s
        le_refl := hprec.irrefl
        le_trans := fun s t u hst htu hus ↦ (h u s t hus).elim hst htu }
    have : Std.Total (α := St) (· ≤ ·) :=
      ⟨fun s t ↦ not_and_or.1 fun ⟨h₁, h₂⟩ ↦ hprec.irrefl _ (hprec.trans _ _ _ h₁ h₂)⟩
    refine ⟨Antisymmetrization St (· ≤ ·), inferInstance, toAntisymmetrization (· ≤ ·),
      fun s t ↦ ?_⟩
    -- `s ≺ t` is the strict part of the preorder, since not both `s ≺ t` and `t ≺ s` hold.
    rw [toAntisymmetrization_lt_toAntisymmetrization_iff, lt_iff_le_not_ge]
    exact ⟨fun hst ↦ ⟨fun hts ↦ hprec.irrefl _ (hprec.trans _ _ _ hst hts), not_not.2 hst⟩,
      fun hst ↦ not_not.1 hst.2⟩
  · -- (←) In a linear order, if `rank s < rank t`, then `rank u < rank t` or `rank s < rank u`.
    rintro ⟨Λ, _, rank, h⟩ s t u hst
    rw [h] at hst ⊢
    rw [h]
    exact (lt_or_ge (rank u) (rank t)).imp id hst.trans_le

/-! ### Models -/

variable {M : Type u} {L : Type v} {S : SatisfactionSystem M L} {St : Type*}

/-- A ranked model is a preferential model whose preference relation is modular. Lehmann, Magidor
(1992), Definition 3.8. -/
def PreferentialModel.IsRanked (W : PreferentialModel S St) : Prop := IsModular W.prec

variable [Connectives L] [S.IsClassical] {R : L → L → Prop} {α β γ : L} {m : M}

/-- Soundness: the consequence relation of a ranked model is rational. Lehmann, Magidor (1992),
Lemma 3.9. -/
theorem PreferentialModel.IsRanked.isRational_infers {W : PreferentialModel S St}
    (hW : W.IsRanked) : IsRational S.toConsequenceSystem W.Infers where
  toIsPreferential := W.isPreferential_infers
  rationalMonotonicity α β γ hαβ hβ hγ := by
    -- Since not `α |~ ∼β`, some minimal state `t` for `α` satisfies `β`.
    simp only [Infers, not_forall] at hβ
    obtain ⟨t, ht, htβ⟩ := hβ
    rw [IsClassical.sat_not, not_not] at htβ
    -- Every minimal state `s` for `α ⊓ β` is minimal for `α`: if `u ≺ s` and `u` satisfies `α`,
    -- then `t ≺ s` or `u ≺ t` by modularity. The first contradicts the minimality of `s`, the
    -- second that of `t`.
    refine hαβ fun s hs ↦ hγ s ⟨((IsClassical.sat_and _ α β).1 hs.1).1, fun u hu hus ↦ ?_⟩
    rcases hW u s t hus with hts | hut
    · exact hs.2 t ((IsClassical.sat_and _ α β).2 ⟨ht.1, htβ⟩) hts
    · exact ht.2 u hu hut

/-! ### Completeness -/

omit [S.IsClassical] in
/-- `α` is not more exceptional than `β`: `∼α` is not a consequence of `α ⊔ β`. Lehmann, Magidor
(1992), Definition A.3. -/
def ExceptionalLE (R : L → L → Prop) (α β : L) : Prop := ¬R (α ⊔ β) (∼α)

/-- The relation `ExceptionalLE` is transitive. Lehmann, Magidor (1992), Lemma A.4. -/
theorem IsRational.exceptionalLE_trans (h : IsRational S.toConsequenceSystem R)
    (hαβ : ExceptionalLE R α β) (hβγ : ExceptionalLE R β γ) : ExceptionalLE R α γ :=
  -- This is the contrapositive of Lemma 3.11.
  fun hαγ ↦ hαβ (h.or_not_of_or_not hαγ hβγ)

/-- Two formulas are comparable by `ExceptionalLE` if one of them is consistent, i.e. does not have
the consequence `⊥`. Lehmann, Magidor (1992), Lemma A.5. -/
theorem IsRational.exceptionalLE_total (h : IsRational S.toConsequenceSystem R) (hβ : ¬R β ⊥) :
    ExceptionalLE R α β ∨ ExceptionalLE R β α := by
  by_contra hn
  simp only [ExceptionalLE, not_or, not_not] at hn
  -- Otherwise `α ⊔ β` has the consequences `∼α` and `∼β`, hence `⊥`.
  have h₁ : R (α ⊔ β) (∼β) := h.congr_left hn.2 fun v ↦ by simp; tauto
  have h₂ : R (α ⊔ β) (∼α ⊓ ∼β) := h.and _ _ _ hn.1 h₁
  have h₃ : R (α ⊔ β) ⊥ := h.weaken₂ (h.reflexivity _) h₂ fun v ↦ by simp; tauto
  -- It then also has the consequence `β`; add this to the premise to get `β |~ ⊥`.
  have h₄ : R (α ⊔ β) β := h.weaken h₃ fun v ↦ by simp
  exact hβ (h.congr_left (h.cautiousMonotonicity _ _ _ h₄ h₃) fun v ↦ by simp; tauto)

/-- If `α` is not more exceptional than `β`, then a normal world for `α` that satisfies `β` is
normal for `β`. Lehmann, Magidor (1992), Lemma A.6. -/
theorem IsNormal.of_exceptionalLE (hm : IsNormal S R α m)
    (h : IsRational S.toConsequenceSystem R) (hαβ : ExceptionalLE R α β) (hβ : S.Sat m β) :
    IsNormal S R β m := by
  intro γ hγ
  -- Let `β |~ γ`. Then `α ⊔ β |~ β ⟹ γ` by the rule S.
  have h₁ : R (α ⊔ β) (β ⟹ γ) := h.s _ _ _ (h.congr_left hγ fun v ↦ by simp; tauto)
  -- Since not `α ⊔ β |~ ∼α`, the premise can be strengthened to `α`, by rational monotonicity.
  have h₂ : R α (β ⟹ γ) := h.congr_left (h.and_of_not h₁ hαβ) fun v ↦ by simp; tauto
  exact (IsClassical.sat_imp m β γ).1 (hm _ h₂) hβ

/-- If some normal world for `α` satisfies `β`, then `β` is not more exceptional than `α`. Lehmann,
Magidor (1992), Lemma A.9. -/
theorem IsNormal.exceptionalLE (hm : IsNormal S R α m) (h : IsRational S.toConsequenceSystem R)
    (hβ : S.Sat m β) : ExceptionalLE R β α := by
  intro hn
  -- Otherwise `α ⊔ β |~ ∼β`, and `α |~ ∼β` by rule (15). So `m` satisfies `∼β`.
  have h₁ : R α (∼β) := h.not_of_or (h.congr_left hn fun v ↦ by simp; tauto)
  exact (IsClassical.sat_not m β).1 (hm _ h₁) hβ

/-- If some normal world for `α` satisfies `β`, then `β` is consistent. Used to find normal worlds
for `β` in the completeness proof. -/
theorem IsNormal.not_bot (hm : IsNormal S R α m) (h : IsRational S.toConsequenceSystem R)
    (hβ : S.Sat m β) : ¬R β ⊥ := by
  intro hbot
  -- If `β |~ ⊥`, then `β ⊔ α |~ ∼β` by the rule S, i.e. `β` is more exceptional than `α`.
  have h₁ : R (β ⊔ α) (β ⟹ ⊥) := h.s _ _ _ (h.congr_left hbot fun v ↦ by simp; tauto)
  exact hm.exceptionalLE h hβ (h.weaken h₁ fun v ↦ by simp)

/-- The preference relation of the ranked canonical model: the state `(m, α)` is preferred to
`(n, β)` if `α` is less exceptional than `β`. Lehmann, Magidor (1992), Definition A.7 and the
construction after Lemma A.9. -/
def LessExceptional (R : L → L → Prop) (S : SatisfactionSystem M L)
    (s t : {p : M × L // IsNormal S R p.2 p.1}) : Prop :=
  ExceptionalLE R s.val.2 t.val.2 ∧ ¬ExceptionalLE R t.val.2 s.val.2

/-- A state `(m, β)` such that `β` is not more exceptional than `α` is minimal among the states
satisfying `α`, if `m` satisfies `α`. Lehmann, Magidor (1992), Lemma A.10, from right to left. -/
theorem IsRational.isMinimalIn_of_exceptionalLE (h : IsRational S.toConsequenceSystem R)
    {s : {p : M × L // IsNormal S R p.2 p.1}} (hs : S.Sat s.val.1 α)
    (hle : ExceptionalLE R s.val.2 α) :
    IsMinimalIn (LessExceptional R S) {s | S.Sat s.val.1 α} s :=
  -- If `(n, γ)` satisfies `α`, then `α` is not more exceptional than `γ`, so neither is `β`.
  ⟨hs, fun t ht hts ↦ hts.2 (h.exceptionalLE_trans hle (t.property.exceptionalLE h ht))⟩

variable [S.toConsequenceSystem.IsCompact]

/-- If a state `(m, β)` satisfies `α`, then `β` is not more exceptional than `α`, or some state
`(n, α)` is preferred to `(m, β)` and minimal among the states satisfying `α`. Lehmann, Magidor
(1992), Lemma A.10, from left to right, and Lemma A.12. -/
theorem IsRational.exceptionalLE_or_exists (h : IsRational S.toConsequenceSystem R)
    {s : {p : M × L // IsNormal S R p.2 p.1}} (hs : S.Sat s.val.1 α) :
    ExceptionalLE R s.val.2 α ∨
      ∃ t, IsMinimalIn (LessExceptional R S) {s | S.Sat s.val.1 α} t ∧ LessExceptional R S t s := by
  refine or_iff_not_imp_left.2 fun hle ↦ ?_
  -- `α` is consistent, so it has a normal world `n`.
  have hα : ¬R α ⊥ := s.property.not_bot h hs
  obtain ⟨n, hn⟩ := h.not_bot_iff.1 hα
  -- `α` is not more exceptional than itself, so the state `(n, α)` is minimal.
  have hrefl : ExceptionalLE R α α := (h.exceptionalLE_total hα).elim id id
  exact ⟨⟨(n, α), hn⟩, h.isMinimalIn_of_exceptionalLE (hn.sat h.toIsCumulative) hrefl,
    s.property.exceptionalLE h hs, hle⟩

/-- The canonical model of a rational consequence relation. Lehmann, Magidor (1992), Appendix A. -/
def IsRational.model (h : IsRational S.toConsequenceSystem R) :
    PreferentialModel S {p : M × L // IsNormal S R p.2 p.1} where
  label s := s.val.1
  prec := LessExceptional R S
  -- The strict part of a transitive relation is a strict partial order.
  isStrictOrder :=
    { irrefl := fun _ hs ↦ hs.2 hs.1
      trans := fun _ _ _ hst htu ↦ ⟨h.exceptionalLE_trans hst.1 htu.1, fun hus ↦
        hst.2 (h.exceptionalLE_trans htu.1 hus)⟩ }
  -- Lehmann, Magidor (1992), Lemma A.12.
  smooth _ _ hs := (h.exceptionalLE_or_exists hs).imp (h.isMinimalIn_of_exceptionalLE hs) id

/-- The canonical model of a rational consequence relation is ranked. Lehmann, Magidor (1992),
Appendix A. -/
theorem IsRational.isRanked_model (h : IsRational S.toConsequenceSystem R) :
    h.model.IsRanked := by
  intro s t u hst
  -- The formulas of all states are consistent, so they are comparable.
  have hcon : ∀ p : {p : M × L // IsNormal S R p.2 p.1}, ¬R p.val.2 ⊥ :=
    fun p ↦ h.not_bot_iff.2 ⟨_, p.property⟩
  by_cases hut : ExceptionalLE R t.val.2 u.val.2
  · -- If the formula of `t` is not more exceptional than that of `u`, then `s ≺ u`.
    exact .inr ⟨h.exceptionalLE_trans hst.1 hut, fun hus ↦
      hst.2 (h.exceptionalLE_trans hut hus)⟩
  · -- Otherwise `u ≺ t`.
    exact .inl ⟨(h.exceptionalLE_total (hcon t)).resolve_right hut, hut⟩

/-- The canonical model defines the relation it is built from. Lehmann, Magidor (1992), proof of
Theorem 3.12. -/
theorem IsRational.infers_model (h : IsRational S.toConsequenceSystem R) :
    R α β ↔ h.model.Infers α β := by
  constructor
  · -- (→) A minimal state `(m, γ)` for `α` is such that `γ` is not more exceptional than `α`. So
    -- `m` is normal for `α`.
    intro hβ s hs
    have hle : ExceptionalLE R s.val.2 α := (h.exceptionalLE_or_exists hs.1).resolve_right
      fun ⟨t, ht, hts⟩ ↦ hs.2 t ht.1 hts
    exact s.property.of_exceptionalLE h hle hs.1 β hβ
  · -- (←) If `m` is normal for `α`, then `(m, α)` is minimal for `α`, so `m` satisfies `β`.
    intro hβ
    refine h.iff_forall_isNormal.2 fun m hm ↦ hβ ⟨(m, α), hm⟩ ?_
    have hα : ¬R α ⊥ := h.not_bot_iff.2 ⟨m, hm⟩
    exact h.isMinimalIn_of_exceptionalLE (hm.sat h.toIsCumulative)
      ((h.exceptionalLE_total hα).elim id id)

/-- **Representation theorem for rational relations**: a consequence relation is rational iff it is
defined by some ranked model. Lehmann, Magidor (1992), Theorem 3.12. -/
theorem isRational_iff_exists_model : IsRational S.toConsequenceSystem R ↔
    ∃ (St : Type (max u v)) (W : PreferentialModel S St),
      W.IsRanked ∧ ∀ α β, R α β ↔ W.Infers α β := by
  constructor
  · -- (→) Take the canonical model.
    exact fun h ↦ ⟨_, h.model, h.isRanked_model, fun _ _ ↦ h.infers_model⟩
  · -- (←) Soundness.
    rintro ⟨St, W, hranked, hW⟩
    obtain rfl : R = W.Infers := funext₂ fun α β ↦ propext (hW α β)
    exact hranked.isRational_infers

end KLM

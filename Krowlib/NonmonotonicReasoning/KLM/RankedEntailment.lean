/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.Lindenbaum
public import Krowlib.NonmonotonicReasoning.KLM.KnowledgeBase
public import Krowlib.NonmonotonicReasoning.KLM.Rational

/-!
# Ranked entailment is preferential entailment

Every preferential consequence relation has a rational extension with the same inconsistent
formulas. It follows that a knowledge base entails the same assertions in all ranked models as in
all preferential models. Lehmann, Magidor (1992), Sections 2.5 and 4.2.

## Main definitions

* `KLM.PreferentialModel.promote`: the model obtained by making a minimal state for `α` the minimum
  of the states for `α`.

## Main results

* `KLM.IsPreferential.exists_extension_not`: if `α |~ β` is not in a preferential relation, then
  `α |~ ∼β` can be added without making formulas inconsistent. Lehmann, Magidor (1992),
  Theorem 2.18.
* `KLM.preferentialClosure_iff_insert_bot`: preferential entailment reduces to inconsistency.
  Lehmann, Magidor (1992), Corollary 2.19.
* `KLM.IsPreferential.exists_isRational_extension`: every preferential relation has a rational
  extension with the same inconsistent formulas. Lehmann, Magidor (1992), Lemma 4.1.
* `KLM.forall_isRational_iff`: the assertions in all rational extensions of a knowledge base are
  those that are preferentially entailed. Lehmann, Magidor (1992), Theorem 4.2.

## References

* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

namespace KLM

open Tarskian ConsequenceSystem SatisfactionSystem

universe u v

/-! ### Making a state the minimum -/

section Promote

variable {M L St : Type*} {S : SatisfactionSystem M L} (W : PreferentialModel S St) {α β : L}
  {u : St}

/-- The model `W` in which the state `u`, which is minimal among the states satisfying `α`, is made
the minimum of these states: in addition to the old preferences, `u` and all states below it are
preferred to all other states satisfying `α` and to all states above these. Lehmann, Magidor (1992),
construction before Lemma 2.17, and Lemma 2.17.

Deviation: in the definition of the paper, `s` is preferred to `t` if `s ≤ u` and `w ≤ t` for some
state `w` that satisfies `α`. For `s = t = w = u` this says that `u` is preferred to itself, so the
relation would not be irreflexive. Here `w ≠ u` is required. -/
def PreferentialModel.promote (hu : IsMinimalIn W.prec {s | S.Sat (W.label s) α} u) :
    PreferentialModel S St where
  label := W.label
  prec s t := W.prec s t ∨
    ((s = u ∨ W.prec s u) ∧ ∃ w, S.Sat (W.label w) α ∧ w ≠ u ∧ (w = t ∨ W.prec w t))
  isStrictOrder := by
    have hirr := W.isStrictOrder.irrefl
    have htrans : ∀ {a b c}, W.prec a b → W.prec b c → W.prec a c := W.isStrictOrder.trans _ _ _
    refine { irrefl := fun s hs ↦ ?_, trans := fun s t r hst htr ↦ ?_ }
    · -- If `s ≤ u` and `w ≤ s` for some `w ≠ u` that satisfies `α`, then `w < u`. But `u` is
      -- minimal.
      rcases hs with hs | ⟨hsu, w, hw, hne, hws⟩
      · exact hirr s hs
      · refine hu.2 w hw ?_
        rcases hsu with rfl | hsu <;> rcases hws with rfl | hws
        · exact absurd rfl hne
        · exact hws
        · exact hsu
        · exact htrans hws hsu
    · -- Go through the cases; the old relation is transitive.
      rcases hst with hst | ⟨hsu, w, hw, hne, hwt⟩ <;>
        rcases htr with htr | ⟨htu, w', hw', hne', hw'r⟩
      · exact .inl (htrans hst htr)
      · exact .inr ⟨.inr (htu.elim (fun h ↦ h ▸ hst) (htrans hst)), w', hw', hne', hw'r⟩
      · exact .inr ⟨hsu, w, hw, hne, .inr (hwt.elim (fun h ↦ h ▸ htr) (htrans · htr))⟩
      · exact .inr ⟨hsu, w', hw', hne', hw'r⟩
  smooth β := by
    have htrans : ∀ {a b c}, W.prec a b → W.prec b c → W.prec a c := W.isStrictOrder.trans _ _ _
    -- Below every state for `β` there is an old minimal one.
    have hold : ∀ s ∈ {s | S.Sat (W.label s) β}, ∃ t,
        IsMinimalIn W.prec {s | S.Sat (W.label s) β} t ∧ (t = s ∨ W.prec t s) := fun s hs ↦
      (W.smooth β s hs).elim (fun h ↦ ⟨s, h, .inl rfl⟩) fun ⟨t, ht, hts⟩ ↦ ⟨t, ht, .inr hts⟩
    intro s hs
    obtain ⟨t, ht, hts⟩ := hold s hs
    by_cases hmin : ∃ x, S.Sat (W.label x) β ∧ (x = u ∨ W.prec x u) ∧
        ∃ w, S.Sat (W.label w) α ∧ w ≠ u ∧ (w = t ∨ W.prec w t)
    · -- If `t` is not minimal any more, then some state for `β` is `u` or below `u`. Take an old
      -- minimal state `y` below it.
      obtain ⟨x, hx, hxu, w, hw, hne, hwt⟩ := hmin
      obtain ⟨y, hy, hyx⟩ := hold x hx
      have hyu : y = u ∨ W.prec y u := by
        rcases hyx with rfl | hyx
        · exact hxu
        · exact .inr (hxu.elim (fun h ↦ h ▸ hyx) (htrans hyx))
      refine .inr ⟨y, ⟨hy.1, fun z hz hzy ↦ ?_⟩, .inr ⟨hyu, w, hw, hne, ?_⟩⟩
      · -- `y` is still minimal: otherwise some state `w' ≠ u` for `α` is below `y`, and hence below
        -- `u`.
        rcases hzy with hzy | ⟨-, w', hw', hne', hw'y⟩
        · exact hy.2 z hz hzy
        · refine hu.2 w' hw' ?_
          rcases hw'y with rfl | hw'y <;> rcases hyu with rfl | hyu
          · exact absurd rfl hne'
          · exact hyu
          · exact hw'y
          · exact htrans hw'y hyu
      · -- `w` is below `t`, hence below `s`.
        rcases hts with rfl | hts
        · exact hwt
        · exact .inr (hwt.elim (fun h ↦ h ▸ hts) (htrans · hts))
    · -- Otherwise `t` is still minimal.
      have ht' : IsMinimalIn (fun s t ↦ W.prec s t ∨ ((s = u ∨ W.prec s u) ∧
          ∃ w, S.Sat (W.label w) α ∧ w ≠ u ∧ (w = t ∨ W.prec w t)))
          {s | S.Sat (W.label s) β} t :=
        ⟨ht.1, fun x hx hxt ↦ hxt.elim (ht.2 x hx) fun h ↦ hmin ⟨x, hx, h⟩⟩
      rcases hts with rfl | hts
      · exact .inl ht'
      · exact .inr ⟨t, ht', .inl hts⟩

variable {W} (hu : IsMinimalIn W.prec {s | S.Sat (W.label s) α} u)

/-- The new model satisfies all assertions of the old one. Lehmann, Magidor (1992), Lemma 2.17. -/
theorem PreferentialModel.infers_promote_of_infers {γ δ : L} (h : W.Infers γ δ) :
    (W.promote hu).Infers γ δ :=
  -- There are more preferences, so a minimal state of the new model is minimal in the old one.
  fun s hs ↦ h s ⟨hs.1, fun t ht hts ↦ hs.2 t ht (.inl hts)⟩

/-- In the new model, the consequences of `α` are the formulas satisfied in the state `u`. Lehmann,
Magidor (1992), Lemma 2.17. -/
theorem PreferentialModel.infers_promote_iff :
    (W.promote hu).Infers α β ↔ S.Sat (W.label u) β := by
  constructor
  · -- (→) `u` is minimal in the new model: `w ≠ u` with `w ≤ u` would contradict its minimality.
    refine fun h ↦ h u ⟨hu.1, fun t ht htu ↦ ?_⟩
    rcases htu with htu | ⟨-, w, hw, hne, hwu⟩
    · exact hu.2 t ht htu
    · exact hwu.elim hne (hu.2 w hw)
  · -- (←) `u` is preferred to all other states for `α`, so it is the only minimal one.
    intro hβ s hs
    by_cases heq : s = u
    · exact heq ▸ hβ
    · exact absurd (.inr ⟨.inl rfl, s, hs.1, heq, .inl rfl⟩) (hs.2 u hu.1)

/-- A formula is inconsistent for a model iff no state satisfies it. Lehmann, Magidor (1992),
Definition 2.16. -/
theorem PreferentialModel.infers_bot_iff [Connectives L] [S.IsClassical]
    {W : PreferentialModel S St} : W.Infers α ⊥ ↔ ∀ s, ¬S.Sat (W.label s) α := by
  constructor
  · -- (→) If some state satisfies `α`, then there is a minimal one, and it would satisfy `⊥`.
    intro h s hs
    rcases W.smooth α s hs with hmin | ⟨t, ht, -⟩
    · exact IsClassical.not_sat_bot _ (h s hmin)
    · exact IsClassical.not_sat_bot _ (h t ht)
  · -- (←) There are no minimal states.
    exact fun h s hs ↦ absurd hs.1 (h s)

end Promote

/-! ### Extensions of preferential relations -/

variable {L : Type v} [Connectives L] {C : ConsequenceSystem L} [C.IsClassical] [C.IsCompact]
  {K : Set (L × L)} {P : L → L → Prop} {α β γ δ : L}

/-- If a preferential relation does not contain `α |~ β`, then it has a preferential extension that
contains `α |~ ∼β` and has the same inconsistent formulas. Lehmann, Magidor (1992), Theorem 2.18. -/
theorem IsPreferential.exists_extension_not (hP : IsPreferential C P) (h : ¬P α β) :
    ∃ P', IsPreferential C P' ∧ (∀ γ δ, P γ δ → P' γ δ) ∧ P' α (∼β) ∧
      ∀ γ, P' γ ⊥ → P γ ⊥ := by
  -- The logic is the entailment of its complete theories, so `P` is defined by a model.
  obtain ⟨M, S, hS, rfl⟩ : ∃ (M : Type v) (S : SatisfactionSystem M L), S.IsClassical ∧
      S.toConsequenceSystem = C :=
    ⟨_, C.completeTheories, inferInstance, toConsequenceSystem_completeTheories⟩
  obtain ⟨St, W, hW⟩ := isPreferential_iff_exists_model.1 hP
  obtain rfl : P = W.Infers := funext₂ fun α β ↦ propext (hW α β)
  -- Some minimal state `u` for `α` does not satisfy `β`. Make it the minimum.
  simp only [PreferentialModel.Infers, not_forall] at h
  obtain ⟨u, hu, hβ⟩ := h
  refine ⟨(W.promote hu).Infers, PreferentialModel.isPreferential_infers _,
    fun _ _ ↦ PreferentialModel.infers_promote_of_infers hu,
    (PreferentialModel.infers_promote_iff hu).2 ((IsClassical.sat_not _ β).2 hβ), fun γ hγ ↦ ?_⟩
  -- Both models have the same states with the same worlds.
  exact PreferentialModel.infers_bot_iff.2
    (PreferentialModel.infers_bot_iff (W := W.promote hu).1 hγ)

/-- `K` preferentially entails `α |~ β` iff `α` is inconsistent for `K` together with `α |~ ∼β`.
Lehmann, Magidor (1992), Corollary 2.19. -/
theorem preferentialClosure_iff_insert_bot : PreferentialClosure C K α β ↔
    PreferentialClosure C (insert (α, ∼β) K) α ⊥ := by
  have hpref : ∀ K, IsPreferential C (PreferentialClosure C K) := fun _ ↦
    isPreferential_preferentialClosure
  constructor
  · -- (→) Then `α` has the consequences `β` and `∼β`.
    exact fun h ↦ (hpref _).weaken₂ (h.mono (Set.subset_insert _ _))
      (satisfies_preferentialClosure _ (Set.mem_insert _ _)) fun v ↦ by simp
  · -- (←) Otherwise the preferential closure has an extension that contains `α |~ ∼β`, in which `α`
    -- is consistent.
    intro h
    by_contra hn
    obtain ⟨P', hP', hle, hα, hbot⟩ := (hpref K).exists_extension_not hn
    refine hn ((hpref K).weaken (hbot α (h P' hP' ?_)) fun v hv ↦ (v.not_holds_bot hv).elim)
    rintro _ (rfl | hp)
    · exact hα
    · exact hle _ _ (satisfies_preferentialClosure _ hp)

/-- Every preferential relation has a rational extension with the same inconsistent formulas.
Lehmann, Magidor (1992), Lemma 4.1.

Deviation: the paper enumerates all triples of formulas and repairs one violation of rational
monotonicity after the other, which needs a countable language. Here a maximal extension with the
same inconsistent formulas is chosen by Zorn's lemma. -/
theorem IsPreferential.exists_isRational_extension (hP : IsPreferential C P) :
    ∃ R, IsRational C R ∧ (∀ γ δ, P γ δ → R γ δ) ∧ ∀ γ, R γ ⊥ → P γ ⊥ := by
  -- Consider the preferential extensions with the same inconsistent formulas.
  let E : Set (L → L → Prop) := {R | IsPreferential C R ∧ (∀ γ δ, P γ δ → R γ δ) ∧
    ∀ γ, R γ ⊥ → P γ ⊥}
  -- The union of a chain of such relations is one again, since each rule only uses finitely many
  -- assertions, which are in a single member of the chain.
  have hchain : ∀ c ⊆ E, IsChain (· ≤ ·) c → ∀ R₀ ∈ c, ∃ R ∈ E, ∀ R' ∈ c, R' ≤ R := by
    intro c hc hchain R₀ hR₀
    have hdir : ∀ {R₁ R₂}, R₁ ∈ c → R₂ ∈ c → ∃ R ∈ c, R₁ ≤ R ∧ R₂ ≤ R := fun h₁ h₂ ↦
      hchain.directedOn _ h₁ _ h₂
    refine ⟨fun α β ↦ ∃ R ∈ c, R α β, ⟨?_, fun γ δ h ↦ ⟨R₀, hR₀, (hc hR₀).2.1 γ δ h⟩,
      fun γ ⟨R, hR, h⟩ ↦ (hc hR).2.2 γ h⟩, fun R hR α β h ↦ ⟨R, hR, h⟩⟩
    refine ⟨⟨fun α ↦ ⟨R₀, hR₀, (hc hR₀).1.reflexivity α⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · -- Left logical equivalence has one premise in the relation.
      rintro α β γ hαβ ⟨R, hR, h⟩
      exact ⟨R, hR, (hc hR).1.leftLogicalEquivalence α β γ hαβ h⟩
    · -- So has right weakening.
      rintro α β γ hαβ ⟨R, hR, h⟩
      exact ⟨R, hR, (hc hR).1.rightWeakening α β γ hαβ h⟩
    · -- Cut has two premises.
      rintro α β γ ⟨R₁, hR₁, h₁⟩ ⟨R₂, hR₂, h₂⟩
      obtain ⟨R, hR, hle₁, hle₂⟩ := hdir hR₁ hR₂
      exact ⟨R, hR, (hc hR).1.cut α β γ (hle₁ _ _ h₁) (hle₂ _ _ h₂)⟩
    · -- So has cautious monotonicity.
      rintro α β γ ⟨R₁, hR₁, h₁⟩ ⟨R₂, hR₂, h₂⟩
      obtain ⟨R, hR, hle₁, hle₂⟩ := hdir hR₁ hR₂
      exact ⟨R, hR, (hc hR).1.cautiousMonotonicity α β γ (hle₁ _ _ h₁) (hle₂ _ _ h₂)⟩
    · -- And so has Or.
      rintro α β γ ⟨R₁, hR₁, h₁⟩ ⟨R₂, hR₂, h₂⟩
      obtain ⟨R, hR, hle₁, hle₂⟩ := hdir hR₁ hR₂
      exact ⟨R, hR, (hc hR).1.or α β γ (hle₁ _ _ h₁) (hle₂ _ _ h₂)⟩
  -- So there is a maximal one, `R`.
  obtain ⟨R, -, hR⟩ := zorn_le_nonempty₀ E hchain P ⟨hP, fun _ _ h ↦ h, fun _ h ↦ h⟩
  obtain ⟨hpref, hle, hbot⟩ := hR.prop
  refine ⟨R, ⟨hpref, fun α β γ hαβ hβ hγ ↦ ?_⟩, hle, hbot⟩
  -- Suppose `R` violates rational monotonicity: `α |~ γ`, but neither `α ⊓ β |~ γ` nor `α |~ ∼β`.
  -- Then `α |~ ∼∼β` can be added without making formulas inconsistent. By maximality it is in `R`.
  obtain ⟨R', hR', hle', hα, hbot'⟩ := hpref.exists_extension_not hβ
  have hα' : R α (∼∼β) := hR.2 (y := R') ⟨hR', fun γ δ h ↦ hle' _ _ (hle γ δ h),
    fun γ h ↦ hbot γ (hbot' γ h)⟩ hle' _ _ hα
  -- So `α |~ β`, and `α ⊓ β |~ γ` by cautious monotonicity, a contradiction.
  exact hαβ (hpref.cautiousMonotonicity α β γ (hpref.weaken hα' fun v ↦ by simp) hγ)

/-- **Ranked entailment is preferential entailment**: all rational relations that contain `K`
contain `α |~ β` iff `K` preferentially entails it. So the intersection of all rational extensions
of `K` is in general not rational. Lehmann, Magidor (1992), Theorem 4.2. -/
theorem forall_isRational_iff : (∀ R, IsRational C R → Satisfies R K → R α β) ↔
    PreferentialClosure C K α β := by
  refine ⟨fun h ↦ ?_, fun h R hR hK ↦ h R hR.toIsPreferential hK⟩
  -- (→) Take a rational extension `R` of `K` with `α |~ ∼β`, with the same inconsistent formulas.
  obtain ⟨R, hR, hle, hbot⟩ := (isPreferential_preferentialClosure (C := C)
    (K := insert (α, ∼β) K)).exists_isRational_extension
  have hsat : Satisfies R (insert (α, ∼β) K) := fun p hp ↦
    hle _ _ (satisfies_preferentialClosure p hp)
  -- It also contains `α |~ β`, so `α` is inconsistent for `R`, and hence for `K` with `α |~ ∼β`.
  have hα : R α ⊥ := hR.weaken₂ (h R hR fun p hp ↦ hsat p (.inr hp)) (hsat _ (.inl rfl))
    fun v ↦ by simp
  exact preferentialClosure_iff_insert_bot.2 (hbot α hα)

/-- `K` preferentially entails `α |~ β` iff all ranked models of `K` satisfy it. Lehmann, Magidor
(1992), Theorem 4.2, in terms of models. -/
theorem preferentialClosure_iff_forall_isRanked {M : Type u} {S : SatisfactionSystem M L}
    [S.IsClassical] [S.toConsequenceSystem.IsCompact] :
    PreferentialClosure S.toConsequenceSystem K α β ↔
      ∀ (St : Type (max u v)) (W : PreferentialModel S St), W.IsRanked → Satisfies W.Infers K →
        W.Infers α β := by
  constructor
  · -- (→) Ranked models are preferential models.
    exact fun h St W _ hW ↦ h _ W.isPreferential_infers hW
  · -- (←) Every rational relation is defined by a ranked model.
    refine fun h ↦ forall_isRational_iff.1 fun R hR hK ↦ ?_
    obtain ⟨St, W, hranked, hW⟩ := isRational_iff_exists_model.1 hR
    exact (hW α β).2 (h St W hranked fun p hp ↦ (hW _ _).1 (hK p hp))

end KLM

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.NonmonotonicReasoning.KLM.DerivedRules
public import Mathlib.Logic.Relation

/-!
# Cumulative models

The models of cumulative reasoning by Kraus, Lehmann, Magidor (1990), and the representation
theorems for the systems C and CL.

## Main definitions

* `KLM.IsMinimalIn prec V s`: `s` is minimal in `V` with respect to an arbitrary relation.
* `KLM.IsSmooth prec V`: every element of `V` is minimal in `V` or above a minimal element.
* `KLM.CumulativeModel S St`: states `St` labelled with sets of worlds, and a preference relation.
* `KLM.CumulativeModel.Infers W`: the consequence relation defined by the model `W`.
* `KLM.IsNormal S R α m`: the world `m` satisfies all consequences of `α`.

## Main results

* `KLM.isCumulative_iff_exists_model`: a consequence relation is cumulative iff it is defined by a
  cumulative model. Kraus, Lehmann, Magidor (1990), Theorem 3.25.
* `KLM.isLoopCumulative_iff_exists_model`: a consequence relation is loop-cumulative iff it is
  defined by a cumulative model whose preference relation is a strict partial order. Kraus, Lehmann,
  Magidor (1990), Theorem 4.9.

## Conventions

* `S : SatisfactionSystem M L` gives the worlds `M` and their satisfaction relation; the consequence
  operator of the rules is `S.toConsequenceSystem`. Worlds `m`, `n`; states `s`, `t`; models `W`.
* `prec s t`, written `s ≺ t` in the literature, says that the state `s` is preferred to `t`.

## Implementation notes

* **Formulas as states.** For the completeness proofs the paper takes as states the equivalence
  classes of formulas, where `α` and `β` are equivalent if `α |~ β` and `β |~ α`. Here the states
  are the formulas themselves, which avoids quotients; equivalent formulas become copies of the same
  state.
* **Inconsistent formulas are no states.** The label of the state of `α` is the set of normal worlds
  for `α`. If `α |~ ⊥`, there are none, while Definition 3.10 of the paper requires nonempty labels.
  The proof of Theorem 3.25 there does not treat this case. Here only formulas with a normal world
  are states, as the paper itself does later, in the proof of its Theorem 6.3; the argument stays
  the same.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990).
-/

@[expose] public section

namespace KLM

open Tarskian ConsequenceSystem SatisfactionSystem

universe u v

/-! ### Models -/

/-- `s` is minimal in `V`: it is in `V`, and nothing in `V` is preferred to it. The relation `prec`
is arbitrary. Kraus, Lehmann, Magidor (1990), Definition 3.7. -/
def IsMinimalIn {St : Type*} (prec : St → St → Prop) (V : Set St) (s : St) : Prop :=
  s ∈ V ∧ ∀ t ∈ V, ¬prec t s

/-- `V` is smooth: every element of `V` is minimal in `V`, or a minimal element of `V` is preferred
to it. Kraus, Lehmann, Magidor (1990), Definition 3.8. -/
def IsSmooth {St : Type*} (prec : St → St → Prop) (V : Set St) : Prop :=
  ∀ s ∈ V, IsMinimalIn prec V s ∨ ∃ t, IsMinimalIn prec V t ∧ prec t s

/-- A cumulative model: a set of states, each labelled with a nonempty set of worlds, and a
preference relation on the states such that the states satisfying a formula always form a smooth
set. A state satisfies a formula if all worlds in its label do. Kraus, Lehmann, Magidor (1990),
Definitions 3.10 and 3.12. -/
structure CumulativeModel {M L : Type*} (S : SatisfactionSystem M L) (St : Type*) where
  /-- The worlds that are possible in a state. -/
  label : St → Set M
  /-- Some world is possible in each state. -/
  label_nonempty : ∀ s, (label s).Nonempty
  /-- The preference relation. -/
  prec : St → St → Prop
  /-- The smoothness condition. -/
  smooth : ∀ α : L, IsSmooth prec {s | ∀ m ∈ label s, S.Sat m α}

variable {M : Type u} {L : Type v} {S : SatisfactionSystem M L} {St : Type*}

namespace CumulativeModel

variable (W : CumulativeModel S St) {α β γ : L} {s : St}

/-- The states that satisfy `α`, i.e. all of whose worlds do. Written `α̂`. Kraus, Lehmann, Magidor
(1990), Definition 3.11. -/
def states (α : L) : Set St := {s | ∀ m ∈ W.label s, S.Sat m α}

/-- The consequence relation defined by `W`: `α |~ β` holds iff all minimal states among those
satisfying `α` satisfy `β`. Kraus, Lehmann, Magidor (1990), Definition 3.13. -/
def Infers (α β : L) : Prop := ∀ s, IsMinimalIn W.prec (W.states α) s → s ∈ W.states β

variable {W}

/-- A state satisfies `α` iff all of its worlds do. -/
theorem mem_states : s ∈ W.states α ↔ ∀ m ∈ W.label s, S.Sat m α :=
  -- Holds by definition of `states`.
  Iff.rfl

variable [Connectives L] [S.IsClassical]

/-- A state satisfies a conjunction iff it satisfies both conjuncts. Kraus, Lehmann, Magidor (1990),
Lemma 3.15. -/
theorem mem_states_and : s ∈ W.states (α ⊓ β) ↔ s ∈ W.states α ∧ s ∈ W.states β := by
  -- All worlds of the state satisfy both conjuncts.
  simp [mem_states, forall_and]

/-- Soundness: the consequence relation of a cumulative model is cumulative. Kraus, Lehmann,
Magidor (1990), Lemma 3.16. -/
theorem isCumulative_infers (W : CumulativeModel S St) :
    IsCumulative S.toConsequenceSystem W.Infers where
  -- Minimal states satisfying `α` satisfy `α`.
  reflexivity _ _ hs := hs.1
  leftLogicalEquivalence α β γ hαβ hγ := by
    -- Equivalent formulas are satisfied by the same states.
    have heq : W.states α = W.states β := by
      ext s
      exact forall₂_congr fun m _ ↦ by
        simpa [Connectives.iff, iff_def] using hαβ m (by simp)
    exact fun s hs ↦ hγ s (heq ▸ hs)
  -- A world that satisfies `α` satisfies `β`.
  rightWeakening α β γ hαβ hα s hs m hm :=
    (IsClassical.sat_imp m α β).1 (hαβ m (by simp)) (hα s hs m hm)
  cut α β γ hγ hβ s hs := by
    -- A minimal state for `α` satisfies `β`, so it is minimal among the states for `α ⊓ β`.
    exact hγ s ⟨mem_states_and.2 ⟨hs.1, hβ s hs⟩, fun t ht ↦ hs.2 t (mem_states_and.1 ht).1⟩
  cautiousMonotonicity α β γ hβ hγ s hs := by
    -- A minimal state `s` for `α ⊓ β` is minimal for `α`: otherwise, by smoothness, some minimal
    -- state `t` for `α` is preferred to it. Then `t` satisfies `β`, so `s` would not be minimal.
    have hsα : s ∈ W.states α := (mem_states_and.1 hs.1).1
    refine hγ s ((W.smooth α s hsα).resolve_right ?_)
    rintro ⟨t, ht, hts⟩
    exact hs.2 t (mem_states_and.2 ⟨ht.1, hβ t ht⟩) hts

omit [Connectives L] [S.IsClassical] in
/-- If the preference relation is transitive, then the consequence relation satisfies Loop. Kraus,
Lehmann, Magidor (1990), Lemma 4.4. -/
theorem loop_infers (W : CumulativeModel S St) (htrans : IsTrans St W.prec) :
    Rule.Loop W.Infers := by
  intro k α hstep hback s hs
  -- For all `i ≤ k` there is a minimal state for `αᵢ` that is `s` or preferred to `s`.
  have key : ∀ i ≤ k, ∃ t, IsMinimalIn W.prec (W.states (α i)) t ∧ (t = s ∨ W.prec t s) := by
    intro i
    induction i with
    | zero =>
      -- `s` itself is minimal for `α₀`.
      exact fun _ ↦ ⟨s, hs, .inl rfl⟩
    | succ i ih =>
      -- The minimal state `t` for `αᵢ` satisfies `αᵢ₊₁`. If it is not minimal there, take a minimal
      -- state that is preferred to it.
      intro hi
      obtain ⟨t, ht, hts⟩ := ih (Nat.le_of_succ_le hi)
      rcases W.smooth (α (i + 1)) t (hstep i hi t ht) with hmin | ⟨t', ht', htt'⟩
      · exact ⟨t, hmin, hts⟩
      · refine ⟨t', ht', .inr ?_⟩
        rcases hts with rfl | hts
        · exact htt'
        · exact htrans.trans _ _ _ htt' hts
  -- The state for `αₖ` satisfies `α₀`. Since `s` is minimal there, both are equal.
  obtain ⟨t, ht, rfl | hts⟩ := key k le_rfl
  · exact ht.1
  · -- A state preferred to `s` cannot satisfy `α₀`.
    exact absurd hts (hs.2 t (hback t ht))

end CumulativeModel

/-! ### Normal worlds -/

/-- The world `m` is normal for `α`: it satisfies all consequences of `α`. Kraus, Lehmann, Magidor
(1990), Definition 3.17. -/
def IsNormal (S : SatisfactionSystem M L) (R : L → L → Prop) (α : L) (m : M) : Prop :=
  ∀ β, R α β → S.Sat m β

variable [Connectives L] [S.IsClassical] {R : L → L → Prop} {α β γ : L} {m : M}

omit [S.IsClassical] in
/-- A normal world for `α` satisfies `α`. -/
theorem IsNormal.sat (hm : IsNormal S R α m) (h : IsCumulative S.toConsequenceSystem R) :
    S.Sat m α :=
  -- By reflexivity.
  hm α (h.reflexivity α)

/-- `β` is a consequence of `α` iff all normal worlds for `α` satisfy `β`. Here the logic needs to
be compact. Kraus, Lehmann, Magidor (1990), Lemma 3.18.

Deviation: the paper assumes only reflexivity, right weakening and And. -/
theorem IsCumulative.iff_forall_isNormal [S.toConsequenceSystem.IsCompact]
    (h : IsCumulative S.toConsequenceSystem R) :
    R α β ↔ ∀ m, IsNormal S R α m → S.Sat m β :=
  -- The right side says that `β` follows from the consequences of `α`. These form a theory.
  (mem_iff_of_isClosed (h.isClosed_consequences α)).symm

/-- `⊥` is a consequence of `α` iff `α` has no normal world. -/
theorem IsCumulative.not_bot_iff [S.toConsequenceSystem.IsCompact]
    (h : IsCumulative S.toConsequenceSystem R) : ¬R α ⊥ ↔ ∃ m, IsNormal S R α m := by
  -- No world satisfies `⊥`.
  rw [h.iff_forall_isNormal]
  simp

/-! ### Completeness -/

/-- `α` and `β` are consequences of each other. Kraus, Lehmann, Magidor (1990), Definition 3.19. -/
def Equiv (R : L → L → Prop) (α β : L) : Prop := R α β ∧ R β α

omit [Connectives L] in
/-- Equivalent formulas have the same consequences. Kraus, Lehmann, Magidor (1990), Lemma 3.20. -/
theorem Equiv.iff (hE : Rule.Equivalence R) (h : Equiv R α β) : R α γ ↔ R β γ :=
  -- Use the rule Equivalence in both directions.
  ⟨hE α β γ h.1 h.2, hE β α γ h.2 h.1⟩

omit [Connectives L] in
/-- Equivalence of formulas is transitive. -/
theorem Equiv.trans (hE : Rule.Equivalence R) (h : Equiv R α β) (h' : Equiv R β γ) :
    Equiv R α γ :=
  -- `α` has the consequence `γ` of `β`, and `γ` has the consequence `α` of `β`.
  ⟨(h.iff hE).2 h'.1, (h'.iff hE).1 h.2⟩

/-- The preference between formulas in the completeness proof: `α ≺ β` if some formula equivalent to
`α` is a consequence of `β`, and `α` and `β` are not equivalent. Kraus, Lehmann, Magidor (1990),
Definition 3.21 and Section 3.5. -/
def Preferred (R : L → L → Prop) (α β : L) : Prop :=
  (∃ α', Equiv R α α' ∧ R β α') ∧ ¬Equiv R α β

omit [Connectives L] in
/-- A formula that is a consequence of `β` and not equivalent to `β` is preferred to `β`. -/
theorem preferred_of (hR : Rule.Reflexivity R) (hβ : R β α) (h : ¬Equiv R α β) :
    Preferred R α β :=
  -- `α` is equivalent to itself.
  ⟨⟨α, ⟨hR α, hR α⟩, hβ⟩, h⟩

omit [Connectives L] in
/-- If `α` is a consequence of `γ`, then `γ` is not preferred to a formula equivalent to `α`. This
gives minimality in the completeness proof. Kraus, Lehmann, Magidor (1990), Lemma 3.22. -/
theorem not_preferred (hE : Rule.Equivalence R) (hγ : R γ α) (hβ : Equiv R β α) :
    ¬Preferred R γ β := by
  rintro ⟨⟨γ', hγ', hβγ'⟩, hne⟩
  -- `γ'` is a consequence of `α`, and `α` one of `γ'`. So `γ`, `γ'`, `α` and `β` are equivalent.
  have h : Equiv R γ' α := ⟨(hγ'.iff hE).1 hγ, (hβ.iff hE).1 hβγ'⟩
  exact hne ((hγ'.trans hE h).trans hE ⟨hβ.2, hβ.1⟩)

/-- The model of the completeness proofs. Its states are the formulas `α` with a normal world, and
the label of `α` is the set of normal worlds for `α`. The preference relation `prec` is a parameter,
since the proofs for C and CL use different ones; the assumptions say that a consequence of `β` that
is not equivalent to `β` is preferred to `β`, and that nothing that implies `α` is preferred to a
formula equivalent to `α`. Kraus, Lehmann, Magidor (1990), Sections 3.5 and 4.3. -/
def canonicalModel [S.toConsequenceSystem.IsCompact] (h : IsCumulative S.toConsequenceSystem R)
    (prec : L → L → Prop) (hprec : ∀ {α β}, R β α → ¬Equiv R α β → prec α β)
    (hmin : ∀ {α β γ}, R γ α → Equiv R β α → ¬prec γ β) :
    CumulativeModel S {α : L // ∃ m, IsNormal S R α m} where
  label α := {m | IsNormal S R α.val m}
  label_nonempty α := α.property
  prec α β := prec α.val β.val
  smooth α β hβ := by
    -- `β` satisfies `α`, i.e. `β |~ α`.
    have hβα : R β.val α := h.iff_forall_isNormal.2 hβ
    by_cases heq : Equiv R β.val α
    · -- If `β` is equivalent to `α`, then it is minimal.
      exact .inl ⟨hβ, fun γ hγ ↦ hmin (h.iff_forall_isNormal.2 hγ) heq⟩
    -- Otherwise `α` is minimal and preferred to `β`. It is a state: if `α |~ ⊥`, then `β |~ ⊥`,
    -- since `α |~ β` and `β |~ α` would follow.
    have hα : ∃ m, IsNormal S R α m := by
      by_contra hn
      rw [← h.not_bot_iff, not_not] at hn
      exact heq ⟨hβα, h.weaken hn fun v hv ↦ (v.not_holds_bot hv).elim⟩
    exact .inr ⟨⟨α, hα⟩, ⟨fun m hm ↦ hm.sat h, fun γ hγ ↦
      hmin (h.iff_forall_isNormal.2 hγ) ⟨h.reflexivity α, h.reflexivity α⟩⟩,
      hprec hβα fun h' ↦ heq ⟨h'.2, h'.1⟩⟩

/-- The canonical model defines the relation it is built from. Kraus, Lehmann, Magidor (1990),
Lemmas 3.23 and 3.24. -/
theorem infers_canonicalModel [S.toConsequenceSystem.IsCompact]
    (h : IsCumulative S.toConsequenceSystem R) {prec : L → L → Prop}
    (hprec : ∀ {α β}, R β α → ¬Equiv R α β → prec α β)
    (hmin : ∀ {α β γ}, R γ α → Equiv R β α → ¬prec γ β) :
    R α β ↔ (canonicalModel h prec hprec hmin).Infers α β := by
  constructor
  · -- (→) A minimal state `γ` for `α` is equivalent to `α`, since otherwise `α` is preferred to
    -- it. So `β` is a consequence of `γ`, and the normal worlds for `γ` satisfy it.
    intro hβ γ hγ
    have hγα : R γ.val α := h.iff_forall_isNormal.2 hγ.1
    have heq : Equiv R γ.val α := by
      by_contra hne
      have hα : ∃ m, IsNormal S R α m := by
        by_contra hn
        rw [← h.not_bot_iff, not_not] at hn
        exact hne ⟨hγα, h.weaken hn fun v hv ↦ (v.not_holds_bot hv).elim⟩
      exact hγ.2 ⟨α, hα⟩ (fun m hm ↦ hm.sat h) (hprec hγα fun h' ↦ hne ⟨h'.2, h'.1⟩)
    exact h.iff_forall_isNormal.1 ((heq.iff h.equivalence).2 hβ)
  · -- (←) If `α` has a normal world, then it is a minimal state, so all its normal worlds satisfy
    -- `β`.
    intro hβ
    refine h.iff_forall_isNormal.2 fun m hm ↦ hβ ⟨α, m, hm⟩ ⟨fun m hm ↦ hm.sat h, fun γ hγ ↦ ?_⟩
      m hm
    exact hmin (h.iff_forall_isNormal.2 hγ) ⟨h.reflexivity α, h.reflexivity α⟩

/-- **Representation theorem for cumulative relations**: a consequence relation is cumulative iff it
is defined by some cumulative model. Kraus, Lehmann, Magidor (1990), Theorem 3.25. -/
theorem isCumulative_iff_exists_model [S.toConsequenceSystem.IsCompact] :
    IsCumulative S.toConsequenceSystem R ↔
      ∃ (St : Type v) (W : CumulativeModel S St), ∀ α β, R α β ↔ W.Infers α β := by
  constructor
  · -- (→) Take the canonical model with the preference between formulas.
    exact fun h ↦ ⟨_, canonicalModel h (Preferred R) (preferred_of h.reflexivity)
      (not_preferred h.equivalence), fun _ _ ↦ infers_canonicalModel h _ _⟩
  · -- (←) Soundness.
    rintro ⟨St, W, hW⟩
    obtain rfl : R = W.Infers := funext₂ fun α β ↦ propext (hW α β)
    exact W.isCumulative_infers

/-! ### Completeness for the system CL -/

omit [Connectives L] in
/-- The rule Loop for chains of any length: if a chain of consequences leads from `α` to `β`, and
`α` is a consequence of `β`, then `β` is a consequence of `α`. -/
theorem Rule.Loop.of_reflTransGen (hL : Rule.Loop R) (h : Relation.ReflTransGen R α β)
    (hβ : R β α) : R α β := by
  -- Write the chain as a sequence `a` with `a 0 = α` and `a k = β`.
  obtain ⟨k, a, h₀, hk, hstep⟩ : ∃ (k : ℕ) (a : ℕ → L), a 0 = α ∧ a k = β ∧
      ∀ i < k, R (a i) (a (i + 1)) := by
    clear hβ
    induction h with
    | refl =>
      -- The empty chain.
      exact ⟨0, fun _ ↦ α, rfl, rfl, by simp⟩
    | @tail β γ _ hγ ih =>
      -- One more step: append `γ` at position `k + 1`.
      obtain ⟨k, a, h₀, hk, hstep⟩ := ih
      refine ⟨k + 1, fun i ↦ if i ≤ k then a i else γ, by simp [h₀], by simp, fun i hi ↦ ?_⟩
      -- The steps before position `k` are the old ones, the step at `k` leads from `β` to `γ`.
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · simpa [hi.le, Nat.succ_le_iff.2 hi] using hstep i hi
      · simpa [hk] using hγ
  subst h₀ hk
  exact hL k a hstep hβ

omit [Connectives L] in
/-- With Loop, no formula is related to an equivalent one by the transitive closure of the
preference. Kraus, Lehmann, Magidor (1990), Lemma 4.6. -/
theorem not_equiv_of_transGen (hE : Rule.Equivalence R) (hR : Rule.Reflexivity R)
    (hL : Rule.Loop R) (h : Relation.TransGen (Preferred R) α β) : ¬Equiv R α β := by
  -- Each step `γ ≺ δ` gives a consequence of `δ` that is equivalent to `γ`. So for a chain from `γ`
  -- to `β` there is a chain of consequences from `β` to a formula equivalent to `γ`.
  have key : ∀ γ, Relation.ReflTransGen (Preferred R) γ β →
      ∃ γ', Equiv R γ γ' ∧ Relation.ReflTransGen R β γ' := by
    intro γ hγ
    induction hγ using Relation.ReflTransGen.head_induction_on with
    | refl =>
      -- The empty chain.
      exact ⟨β, ⟨hR β, hR β⟩, .refl⟩
    | @head γ δ hγδ _ ih =>
      -- One more step: `γ'` is a consequence of `δ`, hence of the equivalent formula `δ'`.
      obtain ⟨δ', hδ', hchain⟩ := ih
      obtain ⟨⟨γ', hγ', hδγ'⟩, -⟩ := hγδ
      exact ⟨γ', hγ', hchain.tail ((hδ'.iff hE).1 hδγ')⟩
  -- Let `α ≺ δ` be the first step, and `α'`, `δ'` the formulas for `α` and `δ`.
  intro hαβ
  obtain ⟨δ, hαδ, hδβ⟩ := Relation.TransGen.head'_iff.1 h
  obtain ⟨δ', hδ', hchain⟩ := key δ hδβ
  obtain ⟨⟨α', hα', hδα'⟩, hne⟩ := hαδ
  -- If `α` and `β` are equivalent, then `β` is a consequence of `α'`. This closes the circle from
  -- `α'` to `β` to `δ'` and back to `α'`. So `α'` and `δ'` are equivalent by Loop.
  have hα'β : R α' β := (hα'.iff hE).1 hαβ.1
  have hδ'α' : R δ' α' := (hδ'.iff hE).1 hδα'
  have hα'δ' : R α' δ' := hL.of_reflTransGen (.head hα'β hchain) hδ'α'
  -- Hence `α` and `δ` are equivalent, which contradicts `α ≺ δ`.
  exact hne ((hα'.trans hE ⟨hα'δ', hδ'α'⟩).trans hE ⟨hδ'.2, hδ'.1⟩)

/-- For a loop-cumulative relation: if `α` is a consequence of `γ`, then `γ` is not related to a
formula equivalent to `α` by the transitive closure of the preference. This gives minimality in the
completeness proof. Kraus, Lehmann, Magidor (1990), Lemma 4.7. -/
theorem IsLoopCumulative.not_transGen {C : ConsequenceSystem L} [C.IsClassical]
    (h : IsLoopCumulative C R) (hγ : R γ α) (hβ : Equiv R β α) :
    ¬Relation.TransGen (Preferred R) γ β := by
  intro hγβ
  have hE := h.equivalence
  by_cases heq : Equiv R γ α
  · -- If `γ` is equivalent to `α`, then it is equivalent to `β`.
    exact not_equiv_of_transGen hE h.reflexivity h.loop hγβ (heq.trans hE ⟨hβ.2, hβ.1⟩)
  · -- Otherwise `α` is preferred to `γ`, and hence related to the equivalent formula `β`.
    have hαγ : Preferred R α γ := preferred_of h.reflexivity hγ fun h' ↦ heq ⟨h'.2, h'.1⟩
    exact not_equiv_of_transGen hE h.reflexivity h.loop (.head hαγ hγβ) ⟨hβ.2, hβ.1⟩

/-- **Representation theorem for loop-cumulative relations**: a consequence relation is
loop-cumulative iff it is defined by some cumulative ordered model, i.e. a cumulative model whose
preference relation is a strict partial order. Kraus, Lehmann, Magidor (1990), Theorem 4.9, with
Definition 4.1. -/
theorem isLoopCumulative_iff_exists_model [S.toConsequenceSystem.IsCompact] :
    IsLoopCumulative S.toConsequenceSystem R ↔ ∃ (St : Type v) (W : CumulativeModel S St),
      IsStrictOrder St W.prec ∧ ∀ α β, R α β ↔ W.Infers α β := by
  constructor
  · -- (→) The rule Equivalence holds in C.
    intro h
    have hE := h.equivalence
    -- Take the canonical model with the transitive closure of the preference between formulas.
    refine ⟨_, canonicalModel h.toIsCumulative (Relation.TransGen (Preferred R))
      (fun hβ hne ↦ .single (preferred_of h.reflexivity hβ hne)) h.not_transGen, ?_,
      fun _ _ ↦ infers_canonicalModel h.toIsCumulative _ _⟩
    -- The transitive closure is transitive, and irreflexive by the previous lemma.
    exact { irrefl := fun α hα ↦ not_equiv_of_transGen hE h.reflexivity h.loop hα
              ⟨h.reflexivity _, h.reflexivity _⟩
            trans := fun _ _ _ h₁ h₂ ↦ Relation.TransGen.trans h₁ h₂ }
  · -- (←) Soundness.
    rintro ⟨St, W, hord, hW⟩
    obtain rfl : R = W.Infers := funext₂ fun α β ↦ propext (hW α β)
    exact ⟨W.isCumulative_infers, W.loop_infers hord.toIsTrans⟩

end KLM

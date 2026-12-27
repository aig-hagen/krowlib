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
* `KLM.CumulativeModel.IsStrong W`: the preference relation is asymmetric, and the states satisfying
  a formula have a minimum, if there are any.

## Main results

* `KLM.isCumulative_iff_exists_model`: a consequence relation is cumulative iff it is defined by a
  cumulative model. Kraus, Lehmann, Magidor (1990), Theorem 3.25.
* `KLM.isLoopCumulative_iff_exists_model`: a consequence relation is loop-cumulative iff it is
  defined by a cumulative model whose preference relation is a strict partial order. Kraus, Lehmann,
  Magidor (1990), Theorem 4.9.
* `KLM.IsCumulative.exists_isStrong_model`, `KLM.IsLoopCumulative.exists_isStrong_model`: in both
  cases there is a strong model. Kraus, Lehmann, Magidor (1990), remark after Theorem 3.25, and
  Lemma 4.7.

## Conventions

* `S : SatisfactionSystem M L` gives the worlds `M` and their satisfaction relation; the consequence
  operator of the rules is `S.toConsequenceSystem`. Worlds `m`, `n`; states `s`, `t`; models `W`.
* `prec s t`, written `s ≺ t` in the literature, says that the state `s` is preferred to `t`.

## Implementation notes

* **Inconsistent formulas are no states.** Definition 3.10 of the paper requires that the label of
  every state is nonempty. The completeness proof takes the equivalence classes of all formulas as
  states, and labels the class of `α` with the normal worlds for `α`. But there are none if
  `α |~ ⊥`, for example for `α = ⊥`. Here only the classes of formulas with a normal world are
  states, as in the proof of Theorem 6.3 of the paper.
* **Strong models.** For the same reason, no state satisfies an inconsistent formula. So Definition
  3.14, which requires a minimum of the states satisfying `α` for every formula `α`, cannot be
  satisfied. Here the minimum is only required if some state satisfies `α`.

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

/-- `s` is a minimum of `V`: it is in `V`, and it is preferred to all other elements of `V`. Kraus,
Lehmann, Magidor (1990), Definition 3.7. -/
def IsMinimumIn {St : Type*} (prec : St → St → Prop) (V : Set St) (s : St) : Prop :=
  s ∈ V ∧ ∀ t ∈ V, t ≠ s → prec s t

/-- For an asymmetric relation, the minimum of a set is its only minimal element. Kraus, Lehmann,
Magidor (1990), Lemma 3.9. -/
theorem IsMinimumIn.isMinimalIn_iff {St : Type*} {prec : St → St → Prop}
    (hasymm : ∀ {s t}, prec s t → ¬prec t s) {V : Set St} {s t : St} (hs : IsMinimumIn prec V s) :
    IsMinimalIn prec V t ↔ t = s := by
  constructor
  · -- (→) The minimum is preferred to every other element.
    exact fun ht ↦ by_contra fun hne ↦ ht.2 s hs.1 (hs.2 t ht.1 hne)
  · -- (←) Nothing is preferred to the minimum, by asymmetry; in particular not itself.
    rintro rfl
    refine ⟨hs.1, fun u hu hut ↦ ?_⟩
    by_cases hne : u = t
    · subst hne
      exact hasymm hut hut
    · exact hasymm hut (hs.2 u hu hne)

/-- For an asymmetric relation, a set with a minimum is smooth. Kraus, Lehmann, Magidor (1990),
Lemma 3.9. -/
theorem IsMinimumIn.isSmooth {St : Type*} {prec : St → St → Prop}
    (hasymm : ∀ {s t}, prec s t → ¬prec t s) {V : Set St} {s : St} (hs : IsMinimumIn prec V s) :
    IsSmooth prec V := by
  intro t ht
  -- The minimum is minimal, and preferred to all other elements.
  have hmin := (hs.isMinimalIn_iff hasymm).2 rfl
  by_cases hne : t = s
  · exact .inl (hne ▸ hmin)
  · exact .inr ⟨s, hmin, hs.2 t ht hne⟩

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

/-- `W` is a strong cumulative model: the preference relation is asymmetric, and for every formula
that is satisfied by some state, the states that satisfy it have a minimum. Kraus, Lehmann, Magidor
(1990), Definition 3.14.

Deviation: the paper requires a minimum for all formulas, see the implementation notes. -/
def IsStrong : Prop := (∀ s t, W.prec s t → ¬W.prec t s) ∧
  ∀ α, (W.states α).Nonempty → ∃ s, IsMinimumIn W.prec (W.states α) s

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
/-- The preference between formulas is asymmetric. Kraus, Lehmann, Magidor (1990), Lemma 3.22. -/
theorem Preferred.asymm (hE : Rule.Equivalence R) (h : Preferred R α β) : ¬Preferred R β α := by
  rintro ⟨⟨β', hβ', hαβ'⟩, -⟩
  obtain ⟨⟨α', hα', hβα'⟩, hne⟩ := h
  -- `α'` has the consequence `β'` of the equivalent formula `α`, and `β'` has the consequence `α'`
  -- of `β`. So all four formulas are equivalent.
  have h' : Equiv R α' β' := ⟨(hα'.iff hE).1 hαβ', (hβ'.iff hE).1 hβα'⟩
  exact hne ((hα'.trans hE h').trans hE ⟨hβ'.2, hβ'.1⟩)

/-- Being consequences of each other, as an equivalence relation on formulas. Kraus, Lehmann,
Magidor (1990), Lemma 3.20. -/
def equivSetoid {C : ConsequenceSystem L} [C.IsClassical] (h : IsCumulative C R) : Setoid L where
  r := Equiv R
  iseqv :=
    { refl := fun α ↦ ⟨h.reflexivity α, h.reflexivity α⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := Equiv.trans h.equivalence }

/-- The states of the models in the completeness proofs: the equivalence classes of the formulas
that have a normal world. Each class is represented by one of its formulas, `Quotient.out`. Kraus,
Lehmann, Magidor (1990), Section 3.5.

Deviation: the paper takes the classes of all formulas, see the implementation notes. -/
abbrev CanonicalState (S : SatisfactionSystem M L) [S.IsClassical]
    (h : IsCumulative S.toConsequenceSystem R) : Type v :=
  {q : Quotient (equivSetoid h) // ∃ m, IsNormal S R q.out m}

variable [S.toConsequenceSystem.IsCompact]

/-- The class of every formula that is satisfied by some state is a state, and it is the minimum of
the states that satisfy the formula. The preference relation `prec` between formulas is a parameter,
since the proofs for C and CL use different ones. Kraus, Lehmann, Magidor (1990), Lemma 3.23. -/
theorem exists_isMinimumIn_canonicalState (h : IsCumulative S.toConsequenceSystem R)
    {prec : L → L → Prop} (hprec : ∀ {α β}, Preferred R α β → prec α β)
    (hα : ¬R α ⊥) : ∃ s : CanonicalState S h, Equiv R s.val.out α ∧
      IsMinimumIn (fun s t : CanonicalState S h ↦ prec s.val.out t.val.out)
        {s | ∀ m, IsNormal S R s.val.out m → S.Sat m α} s := by
  -- The representative of the class of `α` is equivalent to `α`, so it has a normal world as well.
  have heq : Equiv R (Quotient.mk (equivSetoid h) α).out α :=
    Quotient.mk_out (s := equivSetoid h) α
  have hnormal := h.not_bot_iff.1 (mt (heq.iff h.equivalence).1 hα)
  refine ⟨⟨_, hnormal⟩, heq, h.iff_forall_isNormal.1 heq.1, fun t ht hne ↦ hprec ?_⟩
  -- Let another state satisfy `α`. Then `α` is a consequence of its representative, and both
  -- classes are different.
  refine ⟨⟨α, heq, h.iff_forall_isNormal.2 ht⟩, fun h' ↦ hne (Subtype.ext ?_)⟩
  exact (Quotient.out_equiv_out (s := equivSetoid h)).1 ⟨h'.2, h'.1⟩

/-- If some state satisfies `α`, then `α` is consistent. -/
theorem not_bot_of_canonicalState (h : IsCumulative S.toConsequenceSystem R)
    {s : CanonicalState S h} (hs : ∀ m, IsNormal S R s.val.out m → S.Sat m α) : ¬R α ⊥ := by
  -- Let `β` represent the state, so `β |~ α`. If `α |~ ⊥`, then also `α |~ β`, so both are
  -- equivalent and `β |~ ⊥`. But `β` has a normal world.
  intro hbot
  have hβ : R s.val.out α := h.iff_forall_isNormal.2 hs
  have heq : Equiv R α s.val.out :=
    ⟨h.weaken hbot fun v hv ↦ (v.not_holds_bot hv).elim, hβ⟩
  exact h.not_bot_iff.2 s.property ((heq.iff h.equivalence).1 hbot)

/-- The model of the completeness proofs. The label of a state is the set of normal worlds for its
formulas. The preference relation is asymmetric and extends the preference between formulas. Kraus,
Lehmann, Magidor (1990), Sections 3.5 and 4.3. -/
def canonicalModel (h : IsCumulative S.toConsequenceSystem R) (prec : L → L → Prop)
    (hprec : ∀ {α β}, Preferred R α β → prec α β) (hasymm : ∀ {α β}, prec α β → ¬prec β α) :
    CumulativeModel S (CanonicalState S h) where
  label s := {m | IsNormal S R s.val.out m}
  label_nonempty s := s.property
  prec s t := prec s.val.out t.val.out
  smooth α s hs := by
    -- The states that satisfy `α` have a minimum, so they form a smooth set.
    obtain ⟨t, -, ht⟩ :=
      exists_isMinimumIn_canonicalState h hprec (not_bot_of_canonicalState h hs)
    exact ht.isSmooth hasymm s hs

/-- The canonical model is strong. Kraus, Lehmann, Magidor (1990), Lemma 3.23. -/
theorem isStrong_canonicalModel (h : IsCumulative S.toConsequenceSystem R) {prec : L → L → Prop}
    (hprec : ∀ {α β}, Preferred R α β → prec α β) (hasymm : ∀ {α β}, prec α β → ¬prec β α) :
    (canonicalModel h prec hprec hasymm).IsStrong := by
  refine ⟨fun _ _ ↦ hasymm, fun α ⟨s, hs⟩ ↦ ?_⟩
  -- The minimum is the class of `α`.
  obtain ⟨t, -, ht⟩ := exists_isMinimumIn_canonicalState h hprec (not_bot_of_canonicalState h hs)
  exact ⟨t, ht⟩

/-- The canonical model defines the relation it is built from. Kraus, Lehmann, Magidor (1990),
Lemma 3.24. -/
theorem infers_canonicalModel (h : IsCumulative S.toConsequenceSystem R) {prec : L → L → Prop}
    (hprec : ∀ {α β}, Preferred R α β → prec α β) (hasymm : ∀ {α β}, prec α β → ¬prec β α) :
    R α β ↔ (canonicalModel h prec hprec hasymm).Infers α β := by
  by_cases hα : R α ⊥
  · -- If `α` is inconsistent, then it has all consequences, and no state satisfies it.
    refine iff_of_true (h.weaken hα fun v hv ↦ (v.not_holds_bot hv).elim) fun s hs ↦ ?_
    exact absurd hα (not_bot_of_canonicalState h hs.1)
  -- Otherwise the class of `α` is the only minimal state for `α`. Its normal worlds satisfy `β` iff
  -- `β` is a consequence of `α`.
  obtain ⟨t, heq, ht⟩ := exists_isMinimumIn_canonicalState (S := S) h hprec hα
  have hmin : ∀ s, IsMinimalIn (canonicalModel h prec hprec hasymm).prec
      ((canonicalModel h prec hprec hasymm).states α) s ↔ s = t := fun _ ↦
    ht.isMinimalIn_iff hasymm
  simp only [CumulativeModel.Infers, hmin, forall_eq]
  exact (heq.iff h.equivalence).symm.trans h.iff_forall_isNormal

/-- Every cumulative consequence relation is defined by a strong cumulative model. Kraus, Lehmann,
Magidor (1990), remark after Theorem 3.25, with Definition 3.14 corrected. -/
theorem IsCumulative.exists_isStrong_model (h : IsCumulative S.toConsequenceSystem R) :
    ∃ (St : Type v) (W : CumulativeModel S St), W.IsStrong ∧ ∀ α β, R α β ↔ W.Infers α β :=
  -- Take the canonical model with the preference between formulas.
  ⟨_, canonicalModel h (Preferred R) id (Preferred.asymm h.equivalence),
    isStrong_canonicalModel h _ _, fun _ _ ↦ infers_canonicalModel h _ _⟩

/-- **Representation theorem for cumulative relations**: a consequence relation is cumulative iff it
is defined by some cumulative model. Kraus, Lehmann, Magidor (1990), Theorem 3.25. -/
theorem isCumulative_iff_exists_model :
    IsCumulative S.toConsequenceSystem R ↔
      ∃ (St : Type v) (W : CumulativeModel S St), ∀ α β, R α β ↔ W.Infers α β := by
  constructor
  · -- (→) There is even a strong model.
    intro h
    obtain ⟨St, W, -, hW⟩ := h.exists_isStrong_model
    exact ⟨St, W, hW⟩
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
formula equivalent to `α` by the transitive closure of the preference. Used for the finite models of
Horn assertions. Kraus, Lehmann, Magidor (1990), Lemma 4.7. -/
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

/-- Every loop-cumulative consequence relation is defined by a strong cumulative model whose
preference relation is a strict partial order. Kraus, Lehmann, Magidor (1990), Lemmas 4.7 and 4.8,
with Definition 3.14 corrected. -/
theorem IsLoopCumulative.exists_isStrong_model (h : IsLoopCumulative S.toConsequenceSystem R) :
    ∃ (St : Type v) (W : CumulativeModel S St), IsStrictOrder St W.prec ∧ W.IsStrong ∧
      ∀ α β, R α β ↔ W.Infers α β := by
  -- The transitive closure of the preference between formulas is irreflexive, by the rule Loop.
  have hirr : ∀ α, ¬Relation.TransGen (Preferred R) α α := fun α hα ↦
    not_equiv_of_transGen h.equivalence h.reflexivity h.loop hα ⟨h.reflexivity α, h.reflexivity α⟩
  -- So it is a strict partial order, in particular asymmetric. Take the canonical model for it.
  refine ⟨_, canonicalModel h.toIsCumulative (Relation.TransGen (Preferred R)) .single
    fun h₁ h₂ ↦ hirr _ (h₁.trans h₂), ?_, isStrong_canonicalModel h.toIsCumulative _ _,
    fun _ _ ↦ infers_canonicalModel h.toIsCumulative _ _⟩
  exact { irrefl := fun s ↦ hirr s.val.out
          trans := fun _ _ _ h₁ h₂ ↦ Relation.TransGen.trans h₁ h₂ }

/-- **Representation theorem for loop-cumulative relations**: a consequence relation is
loop-cumulative iff it is defined by some cumulative ordered model, i.e. a cumulative model whose
preference relation is a strict partial order. Kraus, Lehmann, Magidor (1990), Theorem 4.9, with
Definition 4.1. -/
theorem isLoopCumulative_iff_exists_model :
    IsLoopCumulative S.toConsequenceSystem R ↔ ∃ (St : Type v) (W : CumulativeModel S St),
      IsStrictOrder St W.prec ∧ ∀ α β, R α β ↔ W.Infers α β := by
  constructor
  · -- (→) There is even a strong model.
    intro h
    obtain ⟨St, W, hord, -, hW⟩ := h.exists_isStrong_model
    exact ⟨St, W, hord, hW⟩
  · -- (←) Soundness.
    rintro ⟨St, W, hord, hW⟩
    obtain rfl : R = W.Infers := funext₂ fun α β ↦ propext (hW α β)
    exact ⟨W.isCumulative_infers, W.loop_infers hord.toIsTrans⟩

end KLM

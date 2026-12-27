/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.FromPropositional
public import Krowlib.NonmonotonicReasoning.KLM.KnowledgeBase
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Set.Finite.Powerset

/-!
# Horn assertions

For knowledge bases and queries of a restricted form, the system P does not entail more than the
system CL. Kraus, Lehmann, Magidor (1990), Section 5.6.

## Main definitions

* `KLM.IsHornAntecedent α`: `α` is a conjunction of atoms.
* `KLM.IsHorn p`: the assertion `p` has such an antecedent, and an atom or `⊥` as consequent.

## Main results

* `KLM.loopCumulativeClosure_of_isHorn`: if a knowledge base of Horn assertions preferentially
  entails a Horn assertion, then it entails it in the system CL. Kraus, Lehmann, Magidor (1990),
  Theorem 5.23.
* `KLM.CumulativeModel.exists_preferentialModel_forall_isHorn`: for every cumulative ordered model
  there is a preferential model that satisfies the same Horn assertions. Kraus, Lehmann, Magidor
  (1990), Lemma 5.22.

## Implementation notes

* **Repair of the proof.** The paper proves Lemma 5.22 first, by a model with the same states, in
  which an atom is true in a state if it was true in all worlds of the state. This preserves
  smoothness only for conjunctions of atoms, while a preferential model has to be smooth for all
  formulas. Here this construction is only applied to finite models, for which smoothness always
  holds. Since entailment is compact, this suffices for Theorem 5.23, and Lemma 5.22 follows from
  the theorem.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990).
-/

@[expose] public section

namespace KLM

open Tarskian PL ConsequenceSystem

universe u

variable {U : Type u} {K : Set (Formula U × Formula U)} {α β : Formula U}

/-- `α` is a conjunction of zero or more atoms. Kraus, Lehmann, Magidor (1990), Definition 5.21. -/
inductive IsHornAntecedent : Formula U → Prop
  /-- The empty conjunction. -/
  | top : IsHornAntecedent ⊤
  /-- A single atom. -/
  | atom (a : U) : IsHornAntecedent (.atom a)
  /-- The conjunction of two conjunctions of atoms. -/
  | and {α β : Formula U} : IsHornAntecedent α → IsHornAntecedent β → IsHornAntecedent (α ⊓ β)

/-- The assertion `α |~ β` is a Horn assertion: `α` is a conjunction of atoms, and `β` is an atom or
`⊥`. Kraus, Lehmann, Magidor (1990), Definition 5.21. -/
def IsHorn (p : Formula U × Formula U) : Prop :=
  IsHornAntecedent p.1 ∧ ((∃ a, p.2 = .atom a) ∨ p.2 = ⊥)

/-- A conjunction of atoms is satisfied iff its atoms are true. -/
theorem IsHornAntecedent.satisfies_iff (hα : IsHornAntecedent α) {I : Set U} :
    α.Satisfies I ↔ α.atoms ⊆ I := by
  induction hα with
  -- The empty conjunction has no atoms.
  | top => simp
  -- A single atom.
  | atom a => simp
  -- A conjunction has the atoms of both parts.
  | and _ _ ihα ihβ => rw [Formula.satisfies_and, ihα, ihβ, Formula.atoms_and, Set.union_subset_iff]

/-- For a cumulative relation, `α` is a consequence of `γ` iff all atoms of `α` are, if `α` is a
conjunction of atoms. -/
theorem IsHornAntecedent.iff_forall {R : Formula U → Formula U → Prop}
    (hR : IsCumulative (satisfactionSystem U).toConsequenceSystem R) (hα : IsHornAntecedent α)
    (γ : Formula U) : R γ α ↔ ∀ a ∈ α.atoms, R γ (.atom a) := by
  induction hα with
  -- `⊤` is a consequence of every formula.
  | top => exact iff_of_true (hR.weaken (hR.reflexivity γ) fun v _ ↦ v.holds_top) (by simp)
  -- A single atom.
  | atom a => simp
  -- A conjunction is a consequence iff both conjuncts are.
  | @and α β _ _ ihα ihβ =>
    simp only [Formula.atoms_and, Set.mem_union, or_imp, forall_and, ← ihα, ← ihβ]
    exact ⟨fun h ↦ ⟨hR.weaken h fun v hv ↦ ((v.holds_and α β).1 hv).1,
      hR.weaken h fun v hv ↦ ((v.holds_and α β).1 hv).2⟩, fun h ↦ hR.and _ _ _ h.1 h.2⟩

/-- Let `R` be loop-cumulative and let `A` be a finite set of atoms. Then some preferential relation
agrees with `R` on all Horn assertions whose antecedent only has atoms in `A`. This is the
construction of Kraus, Lehmann, Magidor (1990), Lemma 5.22, for a finite model. -/
theorem IsLoopCumulative.exists_isPreferential_forall_isHorn_of_finite
    {R : Formula U → Formula U → Prop}
    (hR : IsLoopCumulative (satisfactionSystem U).toConsequenceSystem R) {A : Set U}
    (hA : A.Finite) : ∃ P, IsPreferential (satisfactionSystem U).toConsequenceSystem P ∧
      ∀ α β, IsHorn (α, β) → α.atoms ⊆ A → (P α β ↔ R α β) := by
  classical
  -- For each subset `X` of `A` choose a conjunction `c X` of the atoms in `X`.
  have hconj : ∀ X : Set U, X.Finite → ∃ γ : Formula U, IsHornAntecedent γ ∧ γ.atoms = X := by
    intro X hX
    induction X, hX using Set.Finite.induction_on with
    | empty => exact ⟨⊤, .top, rfl⟩
    | @insert a X _ _ ih =>
      obtain ⟨γ, hγ, rfl⟩ := ih
      exact ⟨.atom a ⊓ γ, .and (.atom a) hγ, rfl⟩
  choose! c hc hcatoms using hconj
  -- Two conjunctions with the same atoms are equivalent.
  have hceq : ∀ {α}, IsHornAntecedent α → α.atoms ⊆ A → ∀ β, R α β ↔ R (c α.atoms) β := by
    intro α hα hαA β
    have hiff : ∀ I : Set U, α.Satisfies I ↔ (c α.atoms).Satisfies I := fun I ↦ by
      rw [hα.satisfies_iff, (hc _ (hA.subset hαA)).satisfies_iff, hcatoms _ (hA.subset hαA)]
    exact ⟨hR.leftLogicalEquivalence _ _ β fun I _ ↦ Formula.satisfies_iff.2 (hiff I),
      hR.leftLogicalEquivalence _ _ β fun I _ ↦ Formula.satisfies_iff.2 (hiff I).symm⟩
  -- The states are the subsets `X` of `A` whose conjunction is consistent. In the state `X` the
  -- atoms are true that are consequences of the conjunction. The states are ordered as in the
  -- completeness proof for CL.
  let St := {X : Set.powerset A // ¬R (c X.val) ⊥}
  have : Finite (Set.powerset A) := hA.finite_subsets
  let prec : St → St → Prop := fun X Y ↦
    Relation.TransGen (Preferred R) (c X.val.val) (c Y.val.val)
  have hord : IsStrictOrder St prec :=
    { irrefl := fun X ↦ hR.not_transGen (hR.reflexivity _) ⟨hR.reflexivity _, hR.reflexivity _⟩
      trans := fun _ _ _ h₁ h₂ ↦ Relation.TransGen.trans h₁ h₂ }
  -- There are finitely many states, so all sets of states are smooth.
  let W : PreferentialModel (satisfactionSystem U) St :=
    { label := fun X ↦ {a | R (c X.val.val) (.atom a)}
      prec := prec
      isStrictOrder := hord
      smooth := fun _ ↦ isSmooth_of_wellFounded (Finite.wellFounded_of_trans_of_irrefl prec)
        (fun h₁ h₂ ↦ hord.trans _ _ _ h₁ h₂) _ }
  -- A state `X` satisfies a conjunction `α` of atoms iff `α` is a consequence of the conjunction of
  -- `X`.
  have hsat : ∀ {α}, IsHornAntecedent α → ∀ X : St,
      (satisfactionSystem U).Sat (W.label X) α ↔ R (c X.val.val) α := fun hα X ↦
    hα.satisfies_iff.trans (hα.iff_forall hR.toIsCumulative _).symm
  refine ⟨W.Infers, W.isPreferential_infers, fun α β hhorn hαA ↦ ?_⟩
  have hαc := hc _ (hA.subset hαA)
  by_cases hbot : R (c α.atoms) ⊥
  · -- If `α` is inconsistent, then no state satisfies it, since a state that implies an
    -- inconsistent formula is inconsistent.
    refine iff_of_true (fun X hX ↦ absurd ?_ X.property)
      (hR.weaken ((hceq hhorn.1 hαA ⊥).2 hbot) fun v hv ↦ (v.not_holds_bot hv).elim)
    have hX₁ := (hsat hhorn.1 X).1 hX.1
    have hα₁ : R α (c X.val.val) :=
      hR.weaken ((hceq hhorn.1 hαA ⊥).2 hbot) fun v hv ↦ (v.not_holds_bot hv).elim
    exact hR.equivalence _ _ _ hα₁ hX₁ ((hceq hhorn.1 hαA ⊥).2 hbot)
  -- Otherwise the set of atoms of `α` is a state `Y`. The minimal states for `α` are the states
  -- whose conjunction is equivalent to `α`.
  let Y : St := ⟨⟨α.atoms, hαA⟩, hbot⟩
  have hαY : ∀ γ, R α γ ↔ R (c α.atoms) γ := hceq hhorn.1 hαA
  have hYα : Equiv R (c α.atoms) α :=
    ⟨(hαY α).1 (hR.reflexivity α), (hαY _).2 (hR.reflexivity _)⟩
  have hYmin : IsMinimalIn W.prec {s | (satisfactionSystem U).Sat (W.label s) α} Y :=
    ⟨(hsat hhorn.1 Y).2 hYα.1, fun X hX ↦ hR.not_transGen ((hsat hhorn.1 X).1 hX) hYα⟩
  have hmin : ∀ X, IsMinimalIn W.prec {s | (satisfactionSystem U).Sat (W.label s) α} X →
      ∀ γ, R (c X.val.val) γ ↔ R α γ := by
    intro X hX γ
    have hXα := (hsat hhorn.1 X).1 hX.1
    by_cases heq : Equiv R (c X.val.val) (c α.atoms)
    · exact (heq.iff hR.equivalence).trans (hαY γ).symm
    · -- Otherwise the state `Y` would be preferred to `X`.
      refine absurd (.single (preferred_of hR.reflexivity ?_ fun h ↦ heq ⟨h.2, h.1⟩))
        (hX.2 Y hYmin.1)
      exact ((hc _ (hA.subset hαA)).iff_forall hR.toIsCumulative _).2 fun a ha ↦
        (hhorn.1.iff_forall hR.toIsCumulative _).1 hXα a (hcatoms _ (hA.subset hαA) ▸ ha)
  rcases hhorn.2 with ⟨a, rfl⟩ | rfl
  · -- An atom is true in all minimal states iff it is a consequence of `α`.
    constructor
    · exact fun h ↦ (hmin Y hYmin _).1 (h Y hYmin)
    · exact fun h X hX ↦ (hmin X hX _).2 h
  · -- `⊥` is not a consequence of `α` in the model, since the state `Y` is minimal, nor in `R`.
    exact iff_of_false (fun h ↦ Formula.satisfies_bot (I := W.label Y) (h Y hYmin))
      fun h ↦ hbot ((hαY ⊥).1 h)

/-- For Horn assertions the system P is not stronger than CL: if a knowledge base of Horn assertions
entails a Horn assertion in the system P, then it entails it in the system CL. Kraus, Lehmann,
Magidor (1990), Theorem 5.23. -/
theorem loopCumulativeClosure_of_isHorn (hK : ∀ p ∈ K, IsHorn p) (hhorn : IsHorn (α, β))
    (h : PreferentialClosure (satisfactionSystem U).toConsequenceSystem K α β) :
    LoopCumulativeClosure (satisfactionSystem U).toConsequenceSystem K α β := by
  intro R hR hRK
  -- By compactness, finitely many assertions `F` of `K` suffice.
  obtain ⟨F, hF, hfin, hent⟩ := h.exists_finite
  -- Take a preferential relation that agrees with `R` on the Horn assertions over the atoms in the
  -- antecedents of `F` and in `α`.
  obtain ⟨P, hP, hagree⟩ := hR.exists_isPreferential_forall_isHorn_of_finite
    (A := α.atoms ∪ ⋃ p ∈ F, p.1.atoms)
    (α.atoms_finite.union (hfin.biUnion fun p _ ↦ p.1.atoms_finite))
  -- It contains `F`, so it contains `α |~ β`, and so does `R`.
  refine (hagree α β hhorn Set.subset_union_left).1 (hent P hP fun p hp ↦ ?_)
  exact (hagree p.1 p.2 (hK p (hF hp)) ((Set.subset_biUnion_of_mem (u := fun p ↦ p.1.atoms)
    hp).trans Set.subset_union_right)).2 (hRK p (hF hp))

/-- For every loop-cumulative relation there is a preferential relation that contains the same Horn
assertions. Kraus, Lehmann, Magidor (1990), Lemma 5.22, in terms of relations. -/
theorem IsLoopCumulative.exists_isPreferential_forall_isHorn
    {R : Formula U → Formula U → Prop}
    (hR : IsLoopCumulative (satisfactionSystem U).toConsequenceSystem R) :
    ∃ P, IsPreferential (satisfactionSystem U).toConsequenceSystem P ∧
      ∀ α β, IsHorn (α, β) → (P α β ↔ R α β) := by
  -- Take the preferential closure of the Horn assertions in `R`. By the previous theorem, it only
  -- adds Horn assertions that these entail in the system CL, and `R` contains all of these.
  let K : Set (Formula U × Formula U) := {p | IsHorn p ∧ R p.1 p.2}
  have hhornK : ∀ p ∈ K, IsHorn p := fun _ hp ↦ hp.1
  have hRK : Satisfies R K := fun _ hp ↦ hp.2
  exact ⟨PreferentialClosure _ K, isPreferential_preferentialClosure, fun α β hhorn ↦
    ⟨fun h ↦ loopCumulativeClosure_of_isHorn hhornK hhorn h R hR hRK,
      fun h ↦ satisfies_preferentialClosure (α, β) ⟨hhorn, h⟩⟩⟩

/-- For every cumulative ordered model there is a preferential model that satisfies the same Horn
assertions. Kraus, Lehmann, Magidor (1990), Lemma 5.22.

Deviation: the preferential model has other states than the given model, see the implementation
notes. -/
theorem CumulativeModel.exists_preferentialModel_forall_isHorn {St : Type*}
    (W : CumulativeModel (satisfactionSystem U) St) (hW : IsStrictOrder St W.prec) :
    ∃ (St' : Type u) (V : PreferentialModel (satisfactionSystem U) St'),
      ∀ α β, IsHorn (α, β) → (V.Infers α β ↔ W.Infers α β) := by
  -- The relation defined by `W` is loop-cumulative. Take a model of a preferential relation with
  -- the same Horn assertions.
  obtain ⟨P, hP, hagree⟩ := IsLoopCumulative.exists_isPreferential_forall_isHorn
    ⟨W.isCumulative_infers, W.loop_infers hW.toIsTrans⟩
  obtain ⟨St', V, hV⟩ := isPreferential_iff_exists_model.1 hP
  exact ⟨St', V, fun α β hhorn ↦ (hV α β).symm.trans (hagree α β hhorn)⟩

end KLM

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.BeliefChange.EpistemicSpace.IteratedContraction
public import Krowlib.BeliefChange.EpistemicSpace.IteratedRevision

/-!
# Total preorders as epistemic states

The epistemic space whose states are total preorders on the interpretations, and two well-known
operators for it. Lexicographic revision satisfies all postulates for iterated revision, natural
contraction all postulates for iterated contraction. So these sets of postulates are satisfiable.

## Main definitions

* `PreorderState Ω`: a total preorder on `Ω`, and whether the beliefs are consistent.
* `EpistemicSpace.preorders S`: the epistemic space of these states; the beliefs are what holds in
  the minimal interpretations.
* `EpistemicSpace.lexRevision S`: lexicographic revision, which makes all models of the input more
  plausible than all other interpretations.
* `EpistemicSpace.naturalContraction S`: natural contraction, which makes the minimal
  interpretations that violate the input as plausible as those that were minimal before.

## Main results

* `EpistemicSpace.isIteratedRevision_lexRevision`: lexicographic revision satisfies (R1)–(R6) and
  the postulates (C1)–(C4) for iterated revision.
* `EpistemicSpace.isIteratedContraction_naturalContraction`: natural contraction satisfies the
  postulates (C1)–(C11) for contraction and iterated contraction.

## Implementation notes

* Total preorders on a nonempty finite set have minimal elements, so they only represent consistent
  beliefs. But the revision by an inconsistent formula leads to inconsistent beliefs, by (R1). So a
  state also records whether its beliefs are consistent. Nayak, Pagnucco, Peppas (2003) use the
  empty relation for this purpose, which is not a preorder.

## References

* A. C. Nayak, M. Pagnucco, P. Peppas, *Dynamic belief revision operators*, Artificial Intelligence
  146 (2003).
* R. Ramachandran, A. C. Nayak, M. A. Orgun, *Three approaches to iterated belief contraction*,
  Journal of Philosophical Logic 41 (2012).
-/

@[expose] public section

open Tarskian ConsequenceSystem SatisfactionSystem

/-- An epistemic state given by a total preorder on the interpretations, together with the
information whether the beliefs are consistent. -/
structure PreorderState (Ω : Type*) where
  /-- The plausibility order. -/
  order : TotalPreorder Ω
  /-- Whether the beliefs are consistent. -/
  consistent : Prop

namespace EpistemicSpace

variable {L Ω : Type*} (S : SatisfactionSystem Ω L)

/-- The epistemic space of total preorders: a state believes what holds in the minimal
interpretations, or everything if its beliefs are inconsistent. -/
def preorders : EpistemicSpace S.toConsequenceSystem (PreorderState Ω) where
  bel Ψ := S.theoryOf {ω | Ψ.consistent ∧ ω ∈ Ψ.order.min Set.univ}
  isClosed_bel _ := isClosed_theoryOf _
  -- For example the order in which all interpretations are equivalent.
  nonempty := ⟨⟨⟨fun _ _ ↦ True, fun _ _ ↦ .inl trivial, fun _ _ ↦ trivial⟩, True⟩⟩

variable {S}

/-- The models of a state are the minimal interpretations, if the beliefs are consistent. -/
theorem models_preorders [S.IsExpressive] (Ψ : PreorderState Ω) :
    (preorders S).models Ψ = {ω | Ψ.consistent ∧ ω ∈ Ψ.order.min Set.univ} :=
  -- In an expressive logic, a set of interpretations is recovered from its theory.
  models_theoryOf _

/-- Assigning to each state its own preorder is a faithful assignment. -/
theorem isFaithful_preorders [S.IsExpressive] :
    IsFaithful (preorders S) PreorderState.order := by
  -- If a state has a model, then its beliefs are consistent, so its models are the minimal
  -- interpretations.
  refine isFaithful_iff.2 fun Ψ ⟨ω, hω⟩ ↦ ?_
  rw [models_preorders] at hω ⊢
  simp [hω.1]

/-! ### Lexicographic revision -/

variable (S) in
/-- Lexicographic revision by `φ`: models of `φ` become strictly more plausible than all other
interpretations, and within both groups the order stays the same. Nayak, Pagnucco, Peppas (2003),
Section 4.3, (SimpLex1)–(SimpLex3).

Deviation: the paper treats the revision of inconsistent states separately, since these have no
preorder there. -/
def lexRevision (Ψ : PreorderState Ω) (φ : L) : PreorderState Ω where
  order :=
    { le := fun ω₁ ω₂ ↦ (S.Sat ω₁ φ ∧ ¬S.Sat ω₂ φ) ∨
        ((S.Sat ω₁ φ ↔ S.Sat ω₂ φ) ∧ Ψ.order.le ω₁ ω₂)
      -- Compare by `φ` first; interpretations of the same group are comparable in `Ψ`.
      total := fun ω₁ ω₂ ↦ by have := Ψ.order.total ω₁ ω₂; tauto
      -- Transitivity holds in both components.
      trans := fun {ω₁ ω₂ ω₃} h h' ↦ by
        have := Ψ.order.trans (a := ω₁) (b := ω₂) (c := ω₃)
        tauto }
  consistent := (S.models {φ}).Nonempty

/-- The models after lexicographic revision by `φ` are the minimal models of `φ`. -/
theorem isRevisionCompatible_lexRevision [S.IsExpressive] :
    IsRevisionCompatible (preorders S) (lexRevision S) PreorderState.order := by
  intro Ψ φ
  rw [models_preorders]
  ext ω
  simp only [Set.mem_ofPred_eq, TotalPreorder.mem_min, mem_models_singleton, Set.mem_univ,
    true_and, forall_const]
  constructor
  · -- "⊆": some interpretation satisfies `φ`, and the minimal `ω` is below it, so `ω` satisfies
    -- `φ`. It is below all models of `φ` in the old order.
    rintro ⟨⟨ω₀, hω₀⟩, hmin⟩
    rw [mem_models_singleton] at hω₀
    have hω : S.Sat ω φ := (hmin ω₀).elim And.left fun h ↦ h.1.2 hω₀
    exact ⟨hω, fun ω' hω' ↦ (hmin ω').elim (fun h ↦ absurd hω' h.2) And.right⟩
  · -- "⊇": a minimal model of `φ` is below all models of `φ`, and below all other interpretations.
    rintro ⟨hω, hmin⟩
    refine ⟨⟨ω, mem_models_singleton.2 hω⟩, fun ω' ↦ ?_⟩
    by_cases hω' : S.Sat ω' φ
    · exact .inr ⟨iff_of_true hω hω', hmin ω' hω'⟩
    · exact .inl ⟨hω, hω'⟩

/-- Lexicographic revision satisfies all postulates for iterated revision. -/
theorem isIteratedRevision_lexRevision [Connectives L] [S.IsClassical] [Finite Ω]
    [S.IsExpressive] : IsIteratedRevision (preorders S) (lexRevision S) := by
  -- By the representation theorem it suffices to check the conditions on the preorders. All of them
  -- follow from the definition of the new order.
  refine isIteratedRevision_iff_exists_isFaithful.2 ⟨PreorderState.order, isFaithful_preorders,
    isRevisionCompatible_lexRevision, fun Ψ φ ω₁ ω₂ h₁ h₂ ↦ ?_, fun Ψ φ ω₁ ω₂ h₁ h₂ ↦ ?_,
    fun Ψ φ ω₁ ω₂ h₁ h₂ _ ↦ ⟨.inl ⟨h₁, h₂⟩, ?_⟩, fun Ψ φ ω₁ ω₂ h₁ h₂ _ ↦ .inl ⟨h₁, h₂⟩⟩
  · -- (CR1): two models of `φ` are compared by the old order.
    simp [lexRevision, h₁, h₂]
  · -- (CR2): two interpretations that violate `φ` are compared by the old order.
    simp [lexRevision, h₁, h₂]
  · -- (CR3): an interpretation that violates `φ` is not below a model of `φ`.
    simp [lexRevision, h₁, h₂]

/-! ### Natural contraction -/

variable (S) in
/-- Natural contraction by `φ`: the minimal interpretations that violate `φ` become as plausible as
the models of the state, and otherwise the order stays the same. Ramachandran, Nayak, Orgun (2012),
Section 2.2, (NC1) and (NC2). -/
def naturalContraction (Ψ : PreorderState Ω) (φ : L) : PreorderState Ω where
  order :=
    { le := fun ω₁ ω₂ ↦
        ((Ψ.consistent ∧ ω₁ ∈ Ψ.order.min Set.univ) ∨ ω₁ ∈ Ψ.order.min (S.models {φ})ᶜ) ∨
        (¬((Ψ.consistent ∧ ω₂ ∈ Ψ.order.min Set.univ) ∨ ω₂ ∈ Ψ.order.min (S.models {φ})ᶜ) ∧
          Ψ.order.le ω₁ ω₂)
      -- Interpretations that are not among the new minimal ones are comparable in `Ψ`.
      total := fun ω₁ ω₂ ↦ by have := Ψ.order.total ω₁ ω₂; tauto
      -- Go through the cases which interpretations are among the new minimal ones.
      trans := fun {ω₁ ω₂ ω₃} h h' ↦ by
        have := Ψ.order.trans (a := ω₁) (b := ω₂) (c := ω₃)
        tauto }
  consistent := Ψ.consistent ∨ (S.models {φ})ᶜ.Nonempty

/-- The models after natural contraction by `φ` are the models of the state and the minimal models
of `∼φ`. -/
theorem isContractionCompatible_naturalContraction [Connectives L] [S.IsClassical] [Finite Ω]
    [S.IsExpressive] :
    IsContractionCompatible (preorders S) (naturalContraction S) PreorderState.order := by
  intro Ψ φ
  rw [models_preorders, models_preorders, models_not]
  ext ω
  constructor
  · -- "⊆": there is a model of the state or a minimal interpretation that violates `φ`. The
    -- minimal `ω` is below it in the new order, so it is also one of these.
    rintro ⟨hcon, hmin⟩
    rw [TotalPreorder.mem_min] at hmin
    obtain ⟨ω₀, hω₀⟩ : ∃ ω₀, (Ψ.consistent ∧ ω₀ ∈ Ψ.order.min Set.univ) ∨
        ω₀ ∈ Ψ.order.min (S.models {φ})ᶜ := by
      rcases hcon with hcon | hne
      · obtain ⟨ω₀, hω₀⟩ := TotalPreorder.min_nonempty (r := Ψ.order) ⟨ω, Set.mem_univ ω⟩
        exact ⟨ω₀, .inl ⟨hcon, hω₀⟩⟩
      · obtain ⟨ω₀, hω₀⟩ := TotalPreorder.min_nonempty (r := Ψ.order) hne
        exact ⟨ω₀, .inr hω₀⟩
    exact (hmin.2 ω₀ trivial).elim id fun h ↦ absurd hω₀ h.1
  · -- "⊇": these interpretations are below all others in the new order.
    exact fun hω ↦ ⟨hω.imp And.left fun h ↦ ⟨ω, h.1⟩,
      TotalPreorder.mem_min.2 ⟨trivial, fun _ _ ↦ .inl hω⟩⟩

/-- Natural contraction satisfies all postulates for iterated contraction. -/
theorem isIteratedContraction_naturalContraction [Connectives L] [S.IsClassical] [Finite Ω]
    [S.IsExpressive] : IsIteratedContraction (preorders S) (naturalContraction S) := by
  -- By the representation theorem it suffices to check the conditions on the preorders. First, a
  -- model of the state is below all interpretations.
  have hle : ∀ (Ψ : PreorderState Ω) ω₁ ω₂, Ψ.consistent ∧ ω₁ ∈ Ψ.order.min Set.univ →
      Ψ.order.le ω₁ ω₂ := fun Ψ ω₁ ω₂ h ↦ (TotalPreorder.mem_min.1 h.2).2 ω₂ trivial
  -- An interpretation below a model of the state is a model of the state.
  have hmem : ∀ (Ψ : PreorderState Ω) ω₁ ω₂, Ψ.consistent ∧ ω₂ ∈ Ψ.order.min Set.univ →
      Ψ.order.le ω₁ ω₂ → Ψ.consistent ∧ ω₁ ∈ Ψ.order.min Set.univ := fun Ψ ω₁ ω₂ h h' ↦
    ⟨h.1, TotalPreorder.mem_min.2 ⟨trivial, fun ω _ ↦ Ψ.order.trans h' (hle Ψ ω₂ ω h)⟩⟩
  -- A model of `χ` is no minimal interpretation that violates `χ`.
  have hnot : ∀ (Ψ : PreorderState Ω) χ ω, S.Sat ω χ → ω ∉ Ψ.order.min (S.models {χ})ᶜ :=
    fun Ψ χ ω h h' ↦ h'.1 (mem_models_singleton.2 h)
  refine isIteratedContraction_iff_exists_isFaithful.2 ⟨PreorderState.order, isFaithful_preorders,
    isContractionCompatible_naturalContraction, fun Ψ χ ω₁ ω₂ h₁ h₂ ↦ ?_,
    fun Ψ χ ω₁ ω₂ h₁ h₂ ↦ ?_, fun Ψ χ ω₁ ω₂ h₁ h₂ hlt ↦ TotalPreorder.lt_iff_not_le.2 fun h ↦ ?_,
    fun Ψ χ ω₁ ω₂ h₁ h₂ h ↦ ?_⟩
  · -- Condition 4: among models of `χ`, only the models of the state are moved, and these were
    -- below all interpretations before.
    have := hle Ψ ω₁ ω₂
    have := hmem Ψ ω₁ ω₂
    have := hnot Ψ χ ω₁ h₁
    have := hnot Ψ χ ω₂ h₂
    simp only [naturalContraction]
    tauto
  · -- Condition 5: among interpretations that violate `χ`, only the minimal ones are moved, and
    -- these were below all others that violate `χ` before.
    have hmin : ω₁ ∈ Ψ.order.min (S.models {χ})ᶜ → Ψ.order.le ω₁ ω₂ := fun h ↦
      (TotalPreorder.mem_min.1 h).2 ω₂ (mt mem_models_singleton.1 h₂)
    have hmin' : ω₂ ∈ Ψ.order.min (S.models {χ})ᶜ → Ψ.order.le ω₁ ω₂ →
        ω₁ ∈ Ψ.order.min (S.models {χ})ᶜ := fun h h' ↦ TotalPreorder.mem_min.2
      ⟨mt mem_models_singleton.1 h₁, fun ω hω ↦
        Ψ.order.trans h' ((TotalPreorder.mem_min.1 h).2 ω hω)⟩
    have := hle Ψ ω₁ ω₂
    have := hmem Ψ ω₁ ω₂
    simp only [naturalContraction]
    tauto
  · -- Condition 6: if the model `ω₂` of `χ` is below `ω₁` in the new order, then it is a model of
    -- the state, or it was below `ω₁` before.
    refine hlt.2 (h.elim (fun h ↦ ?_) And.right)
    exact h.elim (hle Ψ ω₂ ω₁) fun h ↦ absurd h (hnot Ψ χ ω₂ h₂)
  · -- Condition 7: if the model `ω₂` of `χ` is a model of the state, then so is `ω₁`. Otherwise it
    -- is not moved, and `ω₁` stays below it.
    by_cases h₂' : Ψ.consistent ∧ ω₂ ∈ Ψ.order.min Set.univ
    · exact .inl (.inl (hmem Ψ ω₁ ω₂ h₂' h))
    · exact .inr ⟨fun hor ↦ hor.elim h₂' (hnot Ψ χ ω₂ h₂), h⟩

end EpistemicSpace

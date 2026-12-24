/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.BeliefChange.AGM.Basic
public import Krowlib.BeliefChange.EpistemicSpace.Basic
public import Krowlib.BeliefChange.EpistemicSpace.TotalPreorder

/-!
# Revision of epistemic states

The AGM postulates for the revision of epistemic states, in the form of Katsuno, Mendelzon (1991)
and Darwiche, Pearl (1997), and their characterization by faithful assignments.

## Main definitions

* `EpistemicSpace.Revision.Success`, `ConsistentExpansion`, `Consistency`, `Extensionality`,
  `Superexpansion`, `Subexpansion`: the postulates (R1)–(R6).
* `EpistemicSpace.IsRevision 𝔼 op`: `op` satisfies (R1)–(R6).
* `EpistemicSpace.IsFaithful 𝔼 r`: `r` is a faithful assignment of total preorders to states.
* `EpistemicSpace.IsRevisionCompatible 𝔼 op r`: revising by `φ` leads to the minimal models of `φ`.

## Main results

* `EpistemicSpace.isRevision_iff_forall_agm`: (R1)–(R6) say that `op` revises the beliefs of each
  state according to the AGM postulates (K*1)–(K*8).
* `EpistemicSpace.isRevision_iff_exists_isFaithful`: the representation theorem by faithful
  assignments. Darwiche, Pearl (1997), Theorem 9.

## Implementation notes

* Faithful assignments are functions `r : E → TotalPreorder Ω`. The third condition of the
  literature, that equal states have equal preorders, holds for every function.
* In the literature, belief sets are often represented by single formulas; here they are sets of
  formulas, as in Sauerwald, Thimm (2024).

## References

* A. Darwiche, J. Pearl, *On the logic of iterated belief revision*, Artificial Intelligence 89
  (1997).
* H. Katsuno, A. O. Mendelzon, *Propositional knowledge base revision and minimal change*,
  Artificial Intelligence 52 (1991).
* K. Sauerwald, M. Thimm, *The realizability of revision and contraction operators in epistemic
  spaces*, arXiv:2407.20918 (2024).
-/

@[expose] public section

open Tarskian ConsequenceSystem SatisfactionSystem

namespace EpistemicSpace

variable {L E Ω : Type*} [Connectives L]

/-! ### Postulates -/

section Postulates

variable {C : ConsequenceSystem L} (𝔼 : EpistemicSpace C E) (op : E → L → E)

namespace Revision

omit [Connectives L] in
/-- Success: `φ ∈ Bel(Ψ ∗ φ)`. Sauerwald, Thimm (2024), (R1); Darwiche, Pearl (1997), (R*1). -/
def Success : Prop := ∀ Ψ φ, φ ∈ 𝔼.bel (op Ψ φ)

omit [Connectives L] in
/-- Consistent expansion: if `Bel(Ψ) + φ` is consistent, then `Bel(Ψ ∗ φ) = Bel(Ψ) + φ`. Sauerwald,
Thimm (2024), (R2); Darwiche, Pearl (1997), (R*2). -/
def ConsistentExpansion : Prop := ∀ Ψ φ, C.Consistent (insert φ (𝔼.bel Ψ)) →
  𝔼.bel (op Ψ φ) = C (insert φ (𝔼.bel Ψ))

omit [Connectives L] in
/-- Consistency: if `φ` is consistent, then so is `Bel(Ψ ∗ φ)`. Sauerwald, Thimm (2024), (R3);
Darwiche, Pearl (1997), (R*3). -/
def Consistency : Prop := ∀ Ψ φ, C.Consistent {φ} → C.Consistent (𝔼.bel (op Ψ φ))

omit [Connectives L] in
/-- Extensionality: if `φ` and `ψ` are equivalent, then `Bel(Ψ ∗ φ) = Bel(Ψ ∗ ψ)`. Sauerwald, Thimm
(2024), (R4); Darwiche, Pearl (1997), (R*4). -/
def Extensionality : Prop := ∀ Ψ φ ψ, C {φ} = C {ψ} → 𝔼.bel (op Ψ φ) = 𝔼.bel (op Ψ ψ)

/-- Superexpansion: `Bel(Ψ ∗ (φ ⊓ ψ)) ⊆ Bel(Ψ ∗ φ) + ψ`. Sauerwald, Thimm (2024), (R5); Darwiche,
Pearl (1997), (R*5). -/
def Superexpansion : Prop := ∀ Ψ φ ψ,
  𝔼.bel (op Ψ (φ ⊓ ψ)) ⊆ C (insert ψ (𝔼.bel (op Ψ φ)))

/-- Subexpansion: if `Bel(Ψ ∗ φ) + ψ` is consistent, then `Bel(Ψ ∗ φ) + ψ ⊆ Bel(Ψ ∗ (φ ⊓ ψ))`.
Sauerwald, Thimm (2024), (R6); Darwiche, Pearl (1997), (R*6). -/
def Subexpansion : Prop := ∀ Ψ φ ψ, C.Consistent (insert ψ (𝔼.bel (op Ψ φ))) →
  C (insert ψ (𝔼.bel (op Ψ φ))) ⊆ 𝔼.bel (op Ψ (φ ⊓ ψ))

end Revision

/-- `op` is an AGM revision operator for the epistemic space `𝔼`: it satisfies (R1)–(R6).
Sauerwald, Thimm (2024), Definition 3; Darwiche, Pearl (1997), (R*1)–(R*6). -/
structure IsRevision : Prop where
  /-- `φ ∈ Bel(Ψ ∗ φ)`. -/
  success : Revision.Success 𝔼 op
  /-- If `Bel(Ψ) + φ` is consistent, then `Bel(Ψ ∗ φ) = Bel(Ψ) + φ`. -/
  consistentExpansion : Revision.ConsistentExpansion 𝔼 op
  /-- If `φ` is consistent, then so is `Bel(Ψ ∗ φ)`. -/
  consistency : Revision.Consistency 𝔼 op
  /-- Equivalent formulas lead to the same beliefs. -/
  extensionality : Revision.Extensionality 𝔼 op
  /-- `Bel(Ψ ∗ (φ ⊓ ψ)) ⊆ Bel(Ψ ∗ φ) + ψ`. -/
  superexpansion : Revision.Superexpansion 𝔼 op
  /-- If `Bel(Ψ ∗ φ) + ψ` is consistent, then `Bel(Ψ ∗ φ) + ψ ⊆ Bel(Ψ ∗ (φ ⊓ ψ))`. -/
  subexpansion : Revision.Subexpansion 𝔼 op

variable {𝔼 op}

/-- A revision operator for epistemic states revises the beliefs in each state according to the AGM
postulates. Compare Katsuno, Mendelzon (1991), Lemmas 3.1 and 3.2.

Deviation: there, belief sets are represented by formulas, and the operator is a function of the
belief set instead of the epistemic state. -/
theorem isRevision_iff_forall_agm [C.IsClassical] :
    IsRevision 𝔼 op ↔ ∀ Ψ, AGM.IsRevision C (𝔼.bel Ψ) fun φ ↦ 𝔼.bel (op Ψ φ) := by
  constructor
  · -- (→) Derive the eight postulates for the beliefs of each state.
    refine fun h Ψ ↦ ⟨⟨fun φ ↦ 𝔼.isClosed_bel _, h.success Ψ, fun φ ↦ ?_, fun φ hφ ↦ ?_,
      fun φ ↦ ⟨fun huniv ↦ ?_, fun hφ ↦ ?_⟩, h.extensionality Ψ⟩, h.superexpansion Ψ,
      fun φ ψ hψ ↦ h.subexpansion Ψ φ ψ ?_⟩
    · -- (K*3): if the expansion is consistent, use (R2); otherwise it contains all formulas.
      by_cases hcon : C.Consistent (insert φ (𝔼.bel Ψ))
      · exact (h.consistentExpansion Ψ φ hcon).subset
      · exact (not_not.1 hcon) ▸ Set.subset_univ _
    · -- (K*4): `∼φ ∉ Bel(Ψ)` says that the expansion is consistent; use (R2).
      rw [← mem_iff_of_isClosed (𝔼.isClosed_bel Ψ)] at hφ
      exact (h.consistentExpansion Ψ φ (consistent_insert_iff.2 hφ)).superset
    · -- (K*5): if the result is inconsistent, then so is `φ`, by (R3).
      by_contra hφ
      refine h.consistency Ψ φ (consistent_singleton_iff.2 hφ) ?_
      rw [(𝔼.isClosed_bel _).closure_eq]
      exact huniv
    · -- Conversely, if `∼φ` is a tautology, then the result contains `φ` and `∼φ`.
      rw [← (𝔼.isClosed_bel (op Ψ φ)).closure_eq]
      exact not_not.1 (not_consistent_iff.2 (mem_of_taut₂ (mem_of_mem (h.success Ψ φ))
        (mem_mono hφ (Set.empty_subset _)) fun v ↦ by simp))
    · -- (K*8): `∼ψ ∉ Bel(Ψ ∗ φ)` says that the expansion by `ψ` is consistent; use (R6).
      rw [← mem_iff_of_isClosed (𝔼.isClosed_bel _)] at hψ
      exact consistent_insert_iff.2 hψ
  · -- (←) Collect the postulates for all states.
    refine fun h ↦ ⟨fun Ψ ↦ (h Ψ).success, fun Ψ φ hcon ↦ ?_, fun Ψ φ hφ huniv ↦ ?_,
      fun Ψ ↦ (h Ψ).extensionality, fun Ψ ↦ (h Ψ).superexpansion, fun Ψ φ ψ hcon ↦ ?_⟩
    · -- (R2): combine (K*3) and (K*4).
      rw [consistent_insert_iff, mem_iff_of_isClosed (𝔼.isClosed_bel Ψ)] at hcon
      exact subset_antisymm ((h Ψ).inclusion φ) ((h Ψ).vacuity φ hcon)
    · -- (R3): if the result is inconsistent, then `∼φ` is a tautology, by (K*5).
      rw [(𝔼.isClosed_bel _).closure_eq] at huniv
      exact consistent_singleton_iff.1 hφ (((h Ψ).consistency φ).1 huniv)
    · -- (R6): this is (K*8).
      rw [consistent_insert_iff, mem_iff_of_isClosed (𝔼.isClosed_bel _)] at hcon
      exact (h Ψ).subexpansion φ ψ hcon

end Postulates

/-! ### Faithful assignments -/

section Faithful

omit [Connectives L]

variable {S : SatisfactionSystem Ω L} (𝔼 : EpistemicSpace S.toConsequenceSystem E)
  (op : E → L → E) (r : E → TotalPreorder Ω)

/-- `r` is a faithful assignment: it assigns to each epistemic state `Ψ` a total preorder in which
the models of `Ψ` are equivalent to each other and strictly below all other interpretations.
Darwiche, Pearl (1997), Definition 8; Katsuno, Mendelzon (1991), Section 3.2. -/
structure IsFaithful : Prop where
  /-- Two models of `Ψ` are equivalent. It suffices to state one direction, for all pairs. -/
  le_of_mem : ∀ {Ψ ω₁ ω₂}, ω₁ ∈ 𝔼.models Ψ → ω₂ ∈ 𝔼.models Ψ → (r Ψ).le ω₁ ω₂
  /-- A model of `Ψ` is strictly below an interpretation that is no model of `Ψ`. -/
  lt_of_notMem : ∀ {Ψ ω₁ ω₂}, ω₁ ∈ 𝔼.models Ψ → ω₂ ∉ 𝔼.models Ψ → (r Ψ).lt ω₁ ω₂

/-- The revision operator is represented by the assignment `r`: the models of `Ψ ∗ φ` are the
minimal models of `φ` with respect to the preorder of `Ψ`. Darwiche, Pearl (1997), Theorem 9. -/
def IsRevisionCompatible : Prop := ∀ Ψ φ, 𝔼.models (op Ψ φ) = (r Ψ).min (S.models {φ})

variable {𝔼 op r} {Ψ : E} {N : Set Ω} {ω : Ω}

/-- The models of a state are minimal in every set that contains them. -/
theorem IsFaithful.mem_min (h : IsFaithful 𝔼 r) (hω : ω ∈ 𝔼.models Ψ) (hN : ω ∈ N) :
    ω ∈ (r Ψ).min N := by
  -- A model of `Ψ` is below all interpretations, whether they are models of `Ψ` or not.
  refine TotalPreorder.mem_min.2 ⟨hN, fun ω' _ ↦ ?_⟩
  by_cases hω' : ω' ∈ 𝔼.models Ψ
  · exact h.le_of_mem hω hω'
  · exact (h.lt_of_notMem hω hω').1

/-- If `N` contains a model of `Ψ`, then the minimal elements of `N` are the models of `Ψ` in
`N`. -/
theorem IsFaithful.min_eq (h : IsFaithful 𝔼 r) (hN : (𝔼.models Ψ ∩ N).Nonempty) :
    (r Ψ).min N = 𝔼.models Ψ ∩ N := by
  -- "⊇" is the previous lemma. "⊆": anything else in `N` is strictly above a model of `Ψ` in `N`.
  refine subset_antisymm (fun ω hω ↦ ⟨?_, hω.1⟩) fun ω hω ↦ h.mem_min hω.1 hω.2
  obtain ⟨ω', hω', hN'⟩ := hN
  by_contra hωΨ
  exact hω.2 ⟨ω', hN', h.lt_of_notMem hω' hωΨ⟩

/-- An assignment is faithful iff the models of each consistent state are the minimal
interpretations. Sauerwald, Thimm (2024), define faithful assignments in this way in
Definition 22. -/
theorem isFaithful_iff :
    IsFaithful 𝔼 r ↔ ∀ Ψ, (𝔼.models Ψ).Nonempty → 𝔼.models Ψ = (r Ψ).min Set.univ := by
  constructor
  · -- (→) Take all interpretations for `N` in the previous lemma.
    intro h Ψ hne
    rw [h.min_eq (by simpa using hne), Set.inter_univ]
  · -- (←) Check both conditions.
    refine fun h ↦ ⟨fun {Ψ ω₁ ω₂} h₁ _ ↦ ?_, fun {Ψ ω₁ ω₂} h₁ h₂ ↦ ?_⟩
    · -- Models of `Ψ` are minimal, hence below all interpretations.
      rw [h Ψ ⟨ω₁, h₁⟩] at h₁
      exact (TotalPreorder.mem_min.1 h₁).2 ω₂ trivial
    · -- If `ω₂ ≤ ω₁` for a minimal `ω₁`, then `ω₂` is minimal as well.
      rw [h Ψ ⟨ω₁, h₁⟩] at h₂ h₁
      refine TotalPreorder.lt_iff_not_le.2 fun hle ↦ h₂ (TotalPreorder.mem_min.2 ⟨trivial, ?_⟩)
      exact fun ω _ ↦ (r Ψ).trans hle ((TotalPreorder.mem_min.1 h₁).2 ω trivial)

end Faithful

/-! ### The representation theorem -/

section Representation

variable {S : SatisfactionSystem Ω L} [S.IsClassical] {𝔼 : EpistemicSpace S.toConsequenceSystem E}
  {op : E → L → E} {r : E → TotalPreorder Ω}

omit [Connectives L] [S.IsClassical] in
/-- Success for the models: `⟦Ψ ∗ φ⟧ ⊆ ⟦φ⟧`. -/
theorem Revision.success_iff :
    Revision.Success 𝔼 op ↔ ∀ Ψ φ, 𝔼.models (op Ψ φ) ⊆ S.models {φ} :=
  -- `φ` is believed iff all models satisfy it.
  forall₂_congr fun _ _ ↦ mem_bel_iff

/-- Consistent expansion for the models: if `⟦Ψ⟧ ∩ ⟦φ⟧` is nonempty, then it is `⟦Ψ ∗ φ⟧`. -/
theorem Revision.consistentExpansion_iff : Revision.ConsistentExpansion 𝔼 op ↔
    ∀ Ψ φ, (𝔼.models Ψ ∩ S.models {φ}).Nonempty →
      𝔼.models (op Ψ φ) = 𝔼.models Ψ ∩ S.models {φ} := by
  -- The models of the expansion are `⟦Ψ⟧ ∩ ⟦φ⟧`.
  refine forall₂_congr fun Ψ φ ↦ ?_
  rw [consistent_iff, ← models_toConsequenceSystem, models_expansion,
    eq_iff_models_eq (𝔼.isClosed_bel _) (ClosureOperator.isClosed_closure _ _), models_expansion]
  rfl

/-- Consistency for the models: if `⟦φ⟧` is nonempty, then so is `⟦Ψ ∗ φ⟧`. -/
theorem Revision.consistency_iff : Revision.Consistency 𝔼 op ↔
    ∀ Ψ φ, (S.models {φ}).Nonempty → (𝔼.models (op Ψ φ)).Nonempty :=
  -- A set of formulas is consistent iff it has a model.
  forall₂_congr fun _ _ ↦ imp_congr consistent_iff consistent_iff

omit [Connectives L] [S.IsClassical] in
/-- Extensionality for the models: if `⟦φ⟧ = ⟦ψ⟧`, then `⟦Ψ ∗ φ⟧ = ⟦Ψ ∗ ψ⟧`. -/
theorem Revision.extensionality_iff : Revision.Extensionality 𝔼 op ↔
    ∀ Ψ φ ψ, S.models {φ} = S.models {ψ} → 𝔼.models (op Ψ φ) = 𝔼.models (op Ψ ψ) := by
  -- Formulas are equivalent iff they have the same models.
  refine forall₃_congr fun Ψ φ ψ ↦ imp_congr ?_ bel_eq_iff
  rw [eq_iff_models_eq (ClosureOperator.isClosed_closure _ _)
    (ClosureOperator.isClosed_closure _ _), models_toConsequenceSystem, models_toConsequenceSystem]

omit [S.IsClassical] in
/-- Superexpansion for the models: `⟦Ψ ∗ φ⟧ ∩ ⟦ψ⟧ ⊆ ⟦Ψ ∗ (φ ⊓ ψ)⟧`. -/
theorem Revision.superexpansion_iff : Revision.Superexpansion 𝔼 op ↔
    ∀ Ψ φ ψ, 𝔼.models (op Ψ φ) ∩ S.models {ψ} ⊆ 𝔼.models (op Ψ (φ ⊓ ψ)) := by
  -- Inclusion of theories is reversed inclusion of models.
  refine forall₃_congr fun Ψ φ ψ ↦ ?_
  rw [subset_iff_models_subset (ClosureOperator.isClosed_closure _ _), models_expansion]
  rfl

/-- Subexpansion for the models: if `⟦Ψ ∗ φ⟧ ∩ ⟦ψ⟧` is nonempty, then it contains
`⟦Ψ ∗ (φ ⊓ ψ)⟧`. -/
theorem Revision.subexpansion_iff : Revision.Subexpansion 𝔼 op ↔
    ∀ Ψ φ ψ, (𝔼.models (op Ψ φ) ∩ S.models {ψ}).Nonempty →
      𝔼.models (op Ψ (φ ⊓ ψ)) ⊆ 𝔼.models (op Ψ φ) ∩ S.models {ψ} := by
  -- Inclusion of theories is reversed inclusion of models.
  refine forall₃_congr fun Ψ φ ψ ↦ ?_
  rw [consistent_iff, ← models_toConsequenceSystem, models_expansion,
    subset_iff_models_subset (𝔼.isClosed_bel _), models_expansion]
  rfl

/-- Revision operators that are represented by a faithful assignment satisfy (R1)–(R6). Darwiche,
Pearl (1997), Theorem 9, from right to left. -/
theorem IsRevisionCompatible.isRevision [Finite Ω] (hr : IsFaithful 𝔼 r)
    (h : IsRevisionCompatible 𝔼 op r) : IsRevision 𝔼 op where
  -- Minimal models of `φ` are models of `φ`.
  success := Revision.success_iff.2 fun Ψ φ ↦ h Ψ φ ▸ TotalPreorder.min_subset
  -- If `φ` has models in `⟦Ψ⟧`, then these are its minimal models, by faithfulness.
  consistentExpansion := Revision.consistentExpansion_iff.2 fun Ψ φ hne ↦ h Ψ φ ▸ hr.min_eq hne
  -- There are finitely many interpretations, so a consistent formula has minimal models.
  consistency := Revision.consistency_iff.2 fun Ψ φ hne ↦ h Ψ φ ▸ TotalPreorder.min_nonempty hne
  -- The minimal models of `φ` only depend on the models of `φ`.
  extensionality := Revision.extensionality_iff.2 fun Ψ φ ψ heq ↦ by rw [h, h, heq]
  -- A minimal model of `φ` that satisfies `ψ` is a minimal model of `φ ⊓ ψ`.
  superexpansion := Revision.superexpansion_iff.2 fun Ψ φ ψ ω hω ↦ by
    rw [h, models_and]
    rw [h] at hω
    exact TotalPreorder.mem_min_of_subset Set.inter_subset_left hω.1 ⟨hω.1.1, hω.2⟩
  -- If some minimal model of `φ` satisfies `ψ`, then all minimal models of `φ ⊓ ψ` are minimal
  -- models of `φ`.
  subexpansion := Revision.subexpansion_iff.2 fun Ψ φ ψ ⟨ω, hω, hωψ⟩ ω' hω' ↦ by
    rw [h, models_and] at hω'
    rw [h] at hω ⊢
    exact ⟨TotalPreorder.min_subset_min Set.inter_subset_left hω ⟨hω.1, hωψ⟩ hω', hω'.1.2⟩

/-- Every revision operator is represented by a faithful assignment. Darwiche, Pearl (1997),
Theorem 9, from left to right: `ω₁ ≤ ω₂` holds in the preorder of `Ψ` iff `ω₁` is a model of
`Ψ ∗ form(ω₁, ω₂)`.

Deviation: the paper also puts `ω₁ ≤ ω₂` if `ω₁` is a model of `Ψ`; by (R2) this makes no
difference. -/
theorem IsRevision.exists_isFaithful [S.IsExpressive] (h : IsRevision 𝔼 op) :
    ∃ r, IsFaithful 𝔼 r ∧ IsRevisionCompatible 𝔼 op r := by
  -- Let `f Ψ N` be the set of models after the revision of `Ψ` by a formula with the models `N`.
  let f : E → Set Ω → Set Ω := fun Ψ N ↦ 𝔼.models (op Ψ (S.formOf N))
  -- By (R1), these are elements of `N`.
  have hsub : ∀ Ψ N, f Ψ N ⊆ N := fun Ψ N ↦ by
    simpa using Revision.success_iff.1 h.success Ψ (S.formOf N)
  -- By (R3), there are some if `N` is nonempty.
  have hne : ∀ Ψ N, N.Nonempty → (f Ψ N).Nonempty := fun Ψ N hN ↦
    Revision.consistency_iff.1 h.consistency Ψ (S.formOf N) (by simpa using hN)
  -- By (R5) and (R6), the results for `N` and a subset `N'` agree if they have a model in common.
  have hinter : ∀ Ψ N N', N' ⊆ N → (f Ψ N ∩ N').Nonempty → f Ψ N' = f Ψ N ∩ N' := by
    intro Ψ N N' hN hne
    -- By (R4), `form(N')` can be replaced by the conjunction of `form(N)` and `form(N')`.
    have hand : f Ψ N' = 𝔼.models (op Ψ (S.formOf N ⊓ S.formOf N')) :=
      Revision.extensionality_iff.1 h.extensionality Ψ _ _
        (by simp [models_and, Set.inter_eq_right.2 hN])
    rw [hand]
    refine subset_antisymm ?_ ?_
    · simpa using Revision.subexpansion_iff.1 h.subexpansion Ψ (S.formOf N) (S.formOf N')
        (by simpa using hne)
    · simpa using Revision.superexpansion_iff.1 h.superexpansion Ψ (S.formOf N) (S.formOf N')
  -- So `f Ψ` selects the minimal elements of a total preorder.
  refine ⟨fun Ψ ↦ .ofChoice (f Ψ) (hsub Ψ) (hne Ψ) (hinter Ψ), ⟨?_, ?_⟩, fun Ψ φ ↦ ?_⟩
  · -- Faithfulness, first condition: a model `ω₁` of `Ψ` is a model after the revision by
    -- `form(ω₁, ω₂)`, by (R2).
    intro Ψ ω₁ ω₂ h₁ _
    have hmem : ω₁ ∈ 𝔼.models Ψ ∩ S.models {S.formOf {ω₁, ω₂}} := ⟨h₁, by simp⟩
    exact (Revision.consistentExpansion_iff.1 h.consistentExpansion Ψ _ ⟨ω₁, hmem⟩).superset hmem
  · -- Second condition: in addition, `ω₂` is no model after this revision if it is none of `Ψ`.
    intro Ψ ω₁ ω₂ h₁ h₂
    refine TotalPreorder.lt_iff_not_le.2 fun hle ↦ h₂ ?_
    have hmem : ω₁ ∈ 𝔼.models Ψ ∩ S.models {S.formOf {ω₂, ω₁}} := ⟨h₁, by simp⟩
    exact ((Revision.consistentExpansion_iff.1 h.consistentExpansion Ψ _
      ⟨ω₁, hmem⟩).subset hle).1
  · -- Compatibility: `φ` can be replaced by `form(⟦φ⟧)`, by (R4).
    rw [TotalPreorder.min_ofChoice]
    exact Revision.extensionality_iff.1 h.extensionality Ψ _ _ (by simp)

/-- **Representation theorem for revision**: an operator satisfies (R1)–(R6) iff there is a faithful
assignment such that the models of `Ψ ∗ φ` are the minimal models of `φ` in the preorder of `Ψ`.
Darwiche, Pearl (1997), Theorem 9, which is Katsuno, Mendelzon (1991), Theorem 3.3, for epistemic
states. -/
theorem isRevision_iff_exists_isFaithful [Finite Ω] [S.IsExpressive] :
    IsRevision 𝔼 op ↔ ∃ r, IsFaithful 𝔼 r ∧ IsRevisionCompatible 𝔼 op r :=
  -- Combine both directions.
  ⟨fun h ↦ h.exists_isFaithful, fun ⟨_, hr, h⟩ ↦ h.isRevision hr⟩

end Representation

end EpistemicSpace

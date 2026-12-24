/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.BeliefChange.EpistemicSpace.Revision

/-!
# Contraction of epistemic states

The AGM postulates for the contraction of epistemic states, and their characterization by faithful
assignments.

## Main definitions

* `EpistemicSpace.Contraction.Inclusion`, `Vacuity`, `Success`, `Recovery`, `Extensionality`,
  `ConjunctiveOverlap`, `ConjunctiveInclusion`: the postulates (C1)–(C7).
* `EpistemicSpace.IsContraction 𝔼 op`: `op` satisfies (C1)–(C7).
* `EpistemicSpace.IsContractionCompatible 𝔼 op r`: contracting by `φ` adds the minimal models of
  `∼φ`.

## Main results

* `EpistemicSpace.isContraction_iff_forall_agm`: (C1)–(C7) say that `op` contracts the beliefs of
  each state according to the AGM postulates (K⁻1)–(K⁻8).
* `EpistemicSpace.isContraction_iff_exists_isFaithful`: the representation theorem by faithful
  assignments. Konieczny, Pino Pérez (2017), Theorem 3; Sauerwald, Thimm (2024), Proposition 24.

## References

* S. Konieczny, R. Pino Pérez, *On iterated contraction: syntactic characterization, representation
  theorem and limitations of the Levi identity*, SUM 2017.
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

namespace Contraction

omit [Connectives L] in
/-- Inclusion: `Bel(Ψ ÷ φ) ⊆ Bel(Ψ)`. Sauerwald, Thimm (2024), and Konieczny, Pino Pérez (2017),
(C1). -/
def Inclusion : Prop := ∀ Ψ φ, 𝔼.bel (op Ψ φ) ⊆ 𝔼.bel Ψ

omit [Connectives L] in
/-- Vacuity: if `φ ∉ Bel(Ψ)`, then `Bel(Ψ) ⊆ Bel(Ψ ÷ φ)`. Sauerwald, Thimm (2024), and Konieczny,
Pino Pérez (2017), (C2). -/
def Vacuity : Prop := ∀ Ψ φ, φ ∉ 𝔼.bel Ψ → 𝔼.bel Ψ ⊆ 𝔼.bel (op Ψ φ)

omit [Connectives L] in
/-- Success: if `φ` is not a tautology, then `φ ∉ Bel(Ψ ÷ φ)`. Sauerwald, Thimm (2024), and
Konieczny, Pino Pérez (2017), (C3). -/
def Success : Prop := ∀ Ψ φ, φ ∉ C ∅ → φ ∉ 𝔼.bel (op Ψ φ)

omit [Connectives L] in
/-- Recovery: `Bel(Ψ) ⊆ Bel(Ψ ÷ φ) + φ`. Sauerwald, Thimm (2024), and Konieczny, Pino Pérez (2017),
(C4). -/
def Recovery : Prop := ∀ Ψ φ, 𝔼.bel Ψ ⊆ C (insert φ (𝔼.bel (op Ψ φ)))

omit [Connectives L] in
/-- Extensionality: if `φ` and `ψ` are equivalent, then `Bel(Ψ ÷ φ) = Bel(Ψ ÷ ψ)`. Sauerwald, Thimm
(2024), and Konieczny, Pino Pérez (2017), (C5). -/
def Extensionality : Prop := ∀ Ψ φ ψ, C {φ} = C {ψ} → 𝔼.bel (op Ψ φ) = 𝔼.bel (op Ψ ψ)

/-- Conjunctive overlap: `Bel(Ψ ÷ φ) ∩ Bel(Ψ ÷ ψ) ⊆ Bel(Ψ ÷ (φ ⊓ ψ))`. Sauerwald, Thimm (2024), and
Konieczny, Pino Pérez (2017), (C6). -/
def ConjunctiveOverlap : Prop := ∀ Ψ φ ψ,
  𝔼.bel (op Ψ φ) ∩ 𝔼.bel (op Ψ ψ) ⊆ 𝔼.bel (op Ψ (φ ⊓ ψ))

/-- Conjunctive inclusion: if `φ ∉ Bel(Ψ ÷ (φ ⊓ ψ))`, then `Bel(Ψ ÷ (φ ⊓ ψ)) ⊆ Bel(Ψ ÷ φ)`.
Konieczny, Pino Pérez (2017), (C7); Sauerwald, Thimm (2024), (C7), for the second conjunct. -/
def ConjunctiveInclusion : Prop := ∀ Ψ φ ψ, φ ∉ 𝔼.bel (op Ψ (φ ⊓ ψ)) →
  𝔼.bel (op Ψ (φ ⊓ ψ)) ⊆ 𝔼.bel (op Ψ φ)

end Contraction

/-- `op` is an AGM contraction operator for the epistemic space `𝔼`: it satisfies (C1)–(C7).
Sauerwald, Thimm (2024), Definition 4; Konieczny, Pino Pérez (2017), Section 3. -/
structure IsContraction : Prop where
  /-- `Bel(Ψ ÷ φ) ⊆ Bel(Ψ)`. -/
  inclusion : Contraction.Inclusion 𝔼 op
  /-- If `φ ∉ Bel(Ψ)`, then `Bel(Ψ) ⊆ Bel(Ψ ÷ φ)`. -/
  vacuity : Contraction.Vacuity 𝔼 op
  /-- If `φ` is not a tautology, then `φ ∉ Bel(Ψ ÷ φ)`. -/
  success : Contraction.Success 𝔼 op
  /-- `Bel(Ψ) ⊆ Bel(Ψ ÷ φ) + φ`. -/
  recovery : Contraction.Recovery 𝔼 op
  /-- Equivalent formulas lead to the same beliefs. -/
  extensionality : Contraction.Extensionality 𝔼 op
  /-- `Bel(Ψ ÷ φ) ∩ Bel(Ψ ÷ ψ) ⊆ Bel(Ψ ÷ (φ ⊓ ψ))`. -/
  conjunctiveOverlap : Contraction.ConjunctiveOverlap 𝔼 op
  /-- If `φ ∉ Bel(Ψ ÷ (φ ⊓ ψ))`, then `Bel(Ψ ÷ (φ ⊓ ψ)) ⊆ Bel(Ψ ÷ φ)`. -/
  conjunctiveInclusion : Contraction.ConjunctiveInclusion 𝔼 op

variable {𝔼 op}

/-- A contraction operator for epistemic states contracts the beliefs in each state according to the
AGM postulates. -/
theorem isContraction_iff_forall_agm :
    IsContraction 𝔼 op ↔ ∀ Ψ, AGM.IsContraction C (𝔼.bel Ψ) fun φ ↦ 𝔼.bel (op Ψ φ) := by
  constructor
  · -- (→) The postulates are the same, except that vacuity is an equation in (K⁻3), whose other
    -- half is inclusion; closure holds in every epistemic space.
    exact fun h Ψ ↦ ⟨⟨⟨fun _ ↦ 𝔼.isClosed_bel _, h.inclusion Ψ,
      fun φ hφ ↦ subset_antisymm (h.inclusion Ψ φ) (h.vacuity Ψ φ hφ), h.success Ψ,
      h.extensionality Ψ⟩, h.recovery Ψ⟩, h.conjunctiveOverlap Ψ, h.conjunctiveInclusion Ψ⟩
  · -- (←) Collect the postulates for all states.
    exact fun h ↦ ⟨fun Ψ ↦ (h Ψ).inclusion, fun Ψ φ hφ ↦ ((h Ψ).vacuity φ hφ).superset,
      fun Ψ ↦ (h Ψ).success, fun Ψ ↦ (h Ψ).recovery, fun Ψ ↦ (h Ψ).extensionality,
      fun Ψ ↦ (h Ψ).conjunctiveOverlap, fun Ψ ↦ (h Ψ).conjunctiveInclusion⟩

end Postulates

/-! ### The representation theorem -/

section Representation

variable {S : SatisfactionSystem Ω L} {𝔼 : EpistemicSpace S.toConsequenceSystem E}
  {op : E → L → E} {r : E → TotalPreorder Ω}

/-- The contraction operator is represented by the assignment `r`: the models of `Ψ ÷ φ` are those
of `Ψ` and the minimal models of `∼φ` with respect to the preorder of `Ψ`. Sauerwald, Thimm (2024),
Definition 23. -/
def IsContractionCompatible (𝔼 : EpistemicSpace S.toConsequenceSystem E) (op : E → L → E)
    (r : E → TotalPreorder Ω) : Prop :=
  ∀ Ψ φ, 𝔼.models (op Ψ φ) = 𝔼.models Ψ ∪ (r Ψ).min (S.models {∼φ})

omit [Connectives L] in
/-- Inclusion for the models: `⟦Ψ⟧ ⊆ ⟦Ψ ÷ φ⟧`. -/
theorem Contraction.inclusion_iff :
    Contraction.Inclusion 𝔼 op ↔ ∀ Ψ φ, 𝔼.models Ψ ⊆ 𝔼.models (op Ψ φ) :=
  -- Fewer beliefs means more models.
  forall₂_congr fun _ _ ↦ bel_subset_iff

omit [Connectives L] in
/-- Vacuity for the models: if `⟦Ψ⟧ ⊆ ⟦φ⟧` fails, then `⟦Ψ ÷ φ⟧ ⊆ ⟦Ψ⟧`. -/
theorem Contraction.vacuity_iff : Contraction.Vacuity 𝔼 op ↔
    ∀ Ψ φ, ¬𝔼.models Ψ ⊆ S.models {φ} → 𝔼.models (op Ψ φ) ⊆ 𝔼.models Ψ :=
  -- Fewer beliefs means more models.
  forall₂_congr fun _ _ ↦ imp_congr (not_congr mem_bel_iff) bel_subset_iff

omit [Connectives L] in
/-- Success for the models: if some interpretation violates `φ`, then some model of `Ψ ÷ φ`
does. -/
theorem Contraction.success_iff : Contraction.Success 𝔼 op ↔
    ∀ Ψ φ, S.models {φ} ≠ Set.univ → ¬𝔼.models (op Ψ φ) ⊆ S.models {φ} := by
  -- `φ` is a tautology iff all interpretations satisfy it.
  refine forall₂_congr fun Ψ φ ↦ imp_congr (not_congr ?_) (not_congr mem_bel_iff)
  simp [mem_toConsequenceSystem_iff, Set.eq_univ_iff_forall]

omit [Connectives L] in
/-- Recovery for the models: `⟦Ψ ÷ φ⟧ ∩ ⟦φ⟧ ⊆ ⟦Ψ⟧`. -/
theorem Contraction.recovery_iff : Contraction.Recovery 𝔼 op ↔
    ∀ Ψ φ, 𝔼.models (op Ψ φ) ∩ S.models {φ} ⊆ 𝔼.models Ψ := by
  -- The models of the expansion are the common models.
  refine forall₂_congr fun Ψ φ ↦ ?_
  rw [subset_iff_models_subset (ClosureOperator.isClosed_closure _ _), models_expansion]
  rfl

omit [Connectives L] in
/-- Extensionality for the models: if `⟦φ⟧ = ⟦ψ⟧`, then `⟦Ψ ÷ φ⟧ = ⟦Ψ ÷ ψ⟧`. -/
theorem Contraction.extensionality_iff : Contraction.Extensionality 𝔼 op ↔
    ∀ Ψ φ ψ, S.models {φ} = S.models {ψ} → 𝔼.models (op Ψ φ) = 𝔼.models (op Ψ ψ) :=
  -- This postulate has the same form as for revision.
  Revision.extensionality_iff

variable [S.IsClassical]

/-- Conjunctive overlap for the models: `⟦Ψ ÷ (φ ⊓ ψ)⟧ ⊆ ⟦Ψ ÷ φ⟧ ∪ ⟦Ψ ÷ ψ⟧`. -/
theorem Contraction.conjunctiveOverlap_iff : Contraction.ConjunctiveOverlap 𝔼 op ↔
    ∀ Ψ φ ψ, 𝔼.models (op Ψ (φ ⊓ ψ)) ⊆ 𝔼.models (op Ψ φ) ∪ 𝔼.models (op Ψ ψ) := by
  -- The models of the common beliefs of two states are the models of one of them.
  refine forall₃_congr fun Ψ φ ψ ↦ ?_
  rw [subset_iff_models_subset (𝔼.isClosed_bel _),
    models_inter (𝔼.isClosed_bel _) (𝔼.isClosed_bel _)]
  rfl

omit [S.IsClassical] in
/-- Conjunctive inclusion for the models: if some model of `Ψ ÷ (φ ⊓ ψ)` violates `φ`, then
`⟦Ψ ÷ φ⟧ ⊆ ⟦Ψ ÷ (φ ⊓ ψ)⟧`. -/
theorem Contraction.conjunctiveInclusion_iff : Contraction.ConjunctiveInclusion 𝔼 op ↔
    ∀ Ψ φ ψ, ¬𝔼.models (op Ψ (φ ⊓ ψ)) ⊆ S.models {φ} →
      𝔼.models (op Ψ φ) ⊆ 𝔼.models (op Ψ (φ ⊓ ψ)) :=
  -- Fewer beliefs means more models.
  forall₃_congr fun _ _ _ ↦ imp_congr (not_congr mem_bel_iff) bel_subset_iff

/-- Contraction operators that are represented by a faithful assignment satisfy (C1)–(C7).
Konieczny, Pino Pérez (2017), Theorem 3, from right to left. -/
theorem IsContractionCompatible.isContraction [Finite Ω] (hr : IsFaithful 𝔼 r)
    (h : IsContractionCompatible 𝔼 op r) : IsContraction 𝔼 op where
  -- Contraction only adds models.
  inclusion := Contraction.inclusion_iff.2 fun Ψ φ ↦ h Ψ φ ▸ Set.subset_union_left
  -- If `Ψ` has a model that satisfies `∼φ`, then the minimal models of `∼φ` are models of `Ψ`.
  vacuity := Contraction.vacuity_iff.2 fun Ψ φ hφ ↦ by
    obtain ⟨ω, hω, hωφ⟩ := Set.not_subset.1 hφ
    rw [h, hr.min_eq ⟨ω, hω, by rwa [models_not]⟩]
    exact Set.union_subset subset_rfl Set.inter_subset_left
  -- If `∼φ` has models, then it has minimal ones, which are added.
  success := Contraction.success_iff.2 fun Ψ φ hφ hsub ↦ by
    obtain ⟨ω, hω⟩ := TotalPreorder.min_nonempty (r := r Ψ) (Set.nonempty_compl.2 hφ)
    rw [h, models_not] at hsub
    exact hω.1 (hsub (.inr hω))
  -- The added models satisfy `∼φ`.
  recovery := Contraction.recovery_iff.2 fun Ψ φ ω ⟨hω, hωφ⟩ ↦ by
    rw [h, models_not] at hω
    exact hω.resolve_right fun hmin ↦ hmin.1 hωφ
  -- The minimal models of `∼φ` only depend on the models of `φ`.
  extensionality := Contraction.extensionality_iff.2 fun Ψ φ ψ heq ↦ by
    rw [h, h, models_not, models_not, heq]
  -- A minimal interpretation that violates `φ ⊓ ψ` violates `φ` or `ψ`, and is minimal there.
  conjunctiveOverlap := Contraction.conjunctiveOverlap_iff.2 fun Ψ φ ψ ω hω ↦ by
    rw [h, models_not, models_and, Set.compl_inter] at hω
    rw [h, h, models_not, models_not]
    rcases hω with hω | hω
    · exact .inl (.inl hω)
    · exact hω.1.imp
        (fun hφ ↦ .inr (TotalPreorder.mem_min_of_subset Set.subset_union_left hω hφ))
        (fun hψ ↦ .inr (TotalPreorder.mem_min_of_subset Set.subset_union_right hω hψ))
  -- Let some model `ω` of `Ψ ÷ (φ ⊓ ψ)` violate `φ`. Then `ω` is minimal among the interpretations
  -- that violate `φ ⊓ ψ`, so all minimal ones that violate `φ` are.
  conjunctiveInclusion := Contraction.conjunctiveInclusion_iff.2 fun Ψ φ ψ hφ ↦ by
    obtain ⟨ω, hω, hωφ⟩ := Set.not_subset.1 hφ
    have hmin : ω ∈ (r Ψ).min ((S.models {φ})ᶜ ∪ (S.models {ψ})ᶜ) := by
      rw [h, models_not, models_and, Set.compl_inter] at hω
      exact hω.elim (fun hω ↦ hr.mem_min hω (.inl hωφ)) id
    rw [h, h, models_not, models_not, models_and, Set.compl_inter]
    exact Set.union_subset_union_right _
      (TotalPreorder.min_subset_min Set.subset_union_left hmin hωφ)

/-- Every contraction operator is represented by a faithful assignment. Konieczny, Pino Pérez
(2017), Theorem 3, from left to right: `ω₁ ≤ ω₂` holds in the preorder of `Ψ` iff `ω₁` is a model of
`Ψ ÷ ∼form(ω₁, ω₂)`.

Deviation: the paper refers to the proof for propositional belief sets elsewhere. This proof reduces
the theorem to the same result on choice functions as the one for revision. -/
theorem IsContraction.exists_isFaithful [S.IsExpressive] (h : IsContraction 𝔼 op) :
    ∃ r, IsFaithful 𝔼 r ∧ IsContractionCompatible 𝔼 op r := by
  have hincl := Contraction.inclusion_iff.1 h.inclusion
  have hvac := Contraction.vacuity_iff.1 h.vacuity
  have hsucc := Contraction.success_iff.1 h.success
  have hrec := Contraction.recovery_iff.1 h.recovery
  have hext := Contraction.extensionality_iff.1 h.extensionality
  have hover := Contraction.conjunctiveOverlap_iff.1 h.conjunctiveOverlap
  have hinc := Contraction.conjunctiveInclusion_iff.1 h.conjunctiveInclusion
  -- Let `f Ψ N` be the interpretations in `N` that are models after contracting `Ψ` by a formula
  -- that is violated exactly in `N`.
  let f : E → Set Ω → Set Ω := fun Ψ N ↦ 𝔼.models (op Ψ (S.formOf Nᶜ)) ∩ N
  -- By (C3), there are some if `N` is nonempty.
  have hne : ∀ Ψ N, N.Nonempty → (f Ψ N).Nonempty := by
    intro Ψ N hN
    obtain ⟨ω, hω, hωN⟩ := Set.not_subset.1 (hsucc Ψ (S.formOf Nᶜ)
      (by simpa [Set.compl_ne_univ] using hN))
    exact ⟨ω, hω, by simpa using hωN⟩
  -- The results for `N` and a subset `N'` agree if they have a model in common.
  have hinter : ∀ Ψ N N', N' ⊆ N → (f Ψ N ∩ N').Nonempty → f Ψ N' = f Ψ N ∩ N' := by
    rintro Ψ N N' hN ⟨ω₀, hω₀, hω₀'⟩
    -- By (C5), contracting by `form(Nᶜ)` is contracting by the conjunction of `form(N'ᶜ)` and
    -- `form((N \ N')ᶜ)`.
    have hand : 𝔼.models (op Ψ (S.formOf Nᶜ)) =
        𝔼.models (op Ψ (S.formOf N'ᶜ ⊓ S.formOf (N \ N')ᶜ)) :=
      hext Ψ _ _ (by rw [models_and]; simp [← Set.compl_union, Set.union_sdiff_cancel hN])
    refine subset_antisymm (fun ω hω ↦ ?_) (fun ω hω ↦ ⟨?_, hω.2⟩)
    · -- "⊆": `ω₀ ∈ N'` is a model after contracting by the conjunction, so (C7) applies.
      refine ⟨⟨?_, hN hω.2⟩, hω.2⟩
      rw [hand]
      refine hinc Ψ _ _ (Set.not_subset.2 ⟨ω₀, hand ▸ hω₀.1, ?_⟩) hω.1
      simpa using hω₀'
    · -- "⊇": by (C6), `ω` is a model after contracting by one of the conjuncts. If it is the second
      -- one, then `ω` is a model of `Ψ` by (C4), since it is in `N'`; use (C1).
      refine (hover Ψ _ _ (hand ▸ hω.1.1)).elim id fun hω' ↦ hincl Ψ _ (hrec Ψ _ ⟨hω', ?_⟩)
      simp [hω.2]
  -- So `f Ψ` selects the minimal elements of a total preorder.
  refine ⟨fun Ψ ↦ .ofChoice (f Ψ) (fun _ ↦ Set.inter_subset_right) (hne Ψ) (hinter Ψ), ⟨?_, ?_⟩,
    fun Ψ φ ↦ ?_⟩
  · -- Faithfulness, first condition: models of `Ψ` stay models, by (C1).
    exact fun {Ψ ω₁ ω₂} h₁ _ ↦ ⟨hincl Ψ _ h₁, by simp⟩
  · -- Second condition: let `ω₁` be a model of `Ψ` and `ω₂` be none. Then `Ψ` has a model that
    -- violates the formula to be contracted, so no models are added, by (C2).
    intro Ψ ω₁ ω₂ h₁ h₂
    refine TotalPreorder.lt_iff_not_le.2 fun hle ↦ h₂ (hvac Ψ (S.formOf {ω₂, ω₁}ᶜ) ?_ hle.1)
    exact Set.not_subset.2 ⟨ω₁, h₁, by simp⟩
  · -- Compatibility: `φ` can be replaced by `form(⟦φ⟧)`, by (C5). The models of `Ψ ÷ φ` that
    -- satisfy `φ` are models of `Ψ`, by (C4), and models of `Ψ` stay models, by (C1).
    have hφ : 𝔼.models (op Ψ φ) = 𝔼.models (op Ψ (S.formOf (S.models {∼φ})ᶜ)) :=
      hext Ψ _ _ (by simp [models_not])
    rw [TotalPreorder.min_ofChoice]
    refine subset_antisymm (fun ω hω ↦ ?_) (Set.union_subset (hincl Ψ φ) fun ω hω ↦ hφ ▸ hω.1)
    by_cases hωφ : ω ∈ S.models {φ}
    · exact .inl (hrec Ψ φ ⟨hω, hωφ⟩)
    · exact .inr ⟨hφ ▸ hω, by rwa [models_not]⟩

/-- **Representation theorem for contraction**: an operator satisfies (C1)–(C7) iff there is a
faithful assignment such that the models of `Ψ ÷ φ` are the models of `Ψ` and the minimal models of
`∼φ` in the preorder of `Ψ`. Konieczny, Pino Pérez (2017), Theorem 3; Sauerwald, Thimm (2024),
Proposition 24.

Deviation: Konieczny and Pino Pérez only consider consistent belief sets and formulas. As in
Sauerwald, Thimm (2024), this is not needed. -/
theorem isContraction_iff_exists_isFaithful [Finite Ω] [S.IsExpressive] :
    IsContraction 𝔼 op ↔ ∃ r, IsFaithful 𝔼 r ∧ IsContractionCompatible 𝔼 op r :=
  -- Combine both directions.
  ⟨fun h ↦ h.exists_isFaithful, fun ⟨_, hr, h⟩ ↦ h.isContraction hr⟩

end Representation

end EpistemicSpace

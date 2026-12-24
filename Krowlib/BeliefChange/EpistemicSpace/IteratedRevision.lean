/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.BeliefChange.EpistemicSpace.Revision

/-!
# Iterated revision

The postulates of Darwiche, Pearl (1997) for iterated revision, and their characterization by
conditions on faithful assignments.

## Main definitions

* `EpistemicSpace.IteratedRevision.C1`, `C2`, `C3`, `C4`: the postulates for iterated revision, also
  called (DP1)–(DP4).
* `EpistemicSpace.IsIteratedRevision 𝔼 op`: `op` satisfies (R1)–(R6) and (C1)–(C4).
* `EpistemicSpace.IteratedRevision.CR1`, `CR2`, `CR3`, `CR4`: the conditions on the change of the
  preorders.

## Main results

* `EpistemicSpace.IteratedRevision.c1_iff`, `c2_iff`, `c3_iff`, `c4_iff`: each postulate corresponds
  to one condition. Darwiche, Pearl (1997), Theorem 13.
* `EpistemicSpace.isIteratedRevision_iff_exists_isFaithful`: the representation theorem for iterated
  revision.

## Conventions

* The earlier input is `φ` and the later one `ψ`; in the literature they are `μ` and `α`.

## References

* A. Darwiche, J. Pearl, *On the logic of iterated belief revision*, Artificial Intelligence 89
  (1997).
-/

@[expose] public section

open Tarskian ConsequenceSystem SatisfactionSystem

namespace EpistemicSpace

variable {L E Ω : Type*} [Connectives L]

namespace IteratedRevision

/-! ### Postulates -/

section Postulates

variable {C : ConsequenceSystem L} (𝔼 : EpistemicSpace C E) (op : E → L → E)

omit [Connectives L] in
/-- If the later input `ψ` implies the earlier input `φ`, then the earlier one is redundant.
Darwiche, Pearl (1997), (C1). -/
def C1 : Prop := ∀ Ψ φ ψ, φ ∈ C {ψ} → 𝔼.bel (op (op Ψ φ) ψ) = 𝔼.bel (op Ψ ψ)

/-- If the later input `ψ` contradicts the earlier input `φ`, then the later one prevails. Darwiche,
Pearl (1997), (C2). -/
def C2 : Prop := ∀ Ψ φ ψ, ∼φ ∈ C {ψ} → 𝔼.bel (op (op Ψ φ) ψ) = 𝔼.bel (op Ψ ψ)

omit [Connectives L] in
/-- If `φ` is believed after revising by `ψ`, then also after revising by `φ` first and then by `ψ`.
Darwiche, Pearl (1997), (C3). -/
def C3 : Prop := ∀ Ψ φ ψ, φ ∈ 𝔼.bel (op Ψ ψ) → φ ∈ 𝔼.bel (op (op Ψ φ) ψ)

/-- If `∼φ` is not believed after revising by `ψ`, then also not after revising by `φ` first and
then by `ψ`. Darwiche, Pearl (1997), (C4). -/
def C4 : Prop := ∀ Ψ φ ψ, ∼φ ∉ 𝔼.bel (op Ψ ψ) → ∼φ ∉ 𝔼.bel (op (op Ψ φ) ψ)

end Postulates

/-! ### Conditions on assignments -/

section Conditions

omit [Connectives L]

variable (S : SatisfactionSystem Ω L) (op : E → L → E) (r : E → TotalPreorder Ω)

/-- Revising by `φ` does not change the order of the models of `φ`. Darwiche, Pearl (1997),
(CR1). -/
def CR1 : Prop := ∀ Ψ φ ω₁ ω₂, S.Sat ω₁ φ → S.Sat ω₂ φ →
  ((r Ψ).le ω₁ ω₂ ↔ (r (op Ψ φ)).le ω₁ ω₂)

/-- Revising by `φ` does not change the order of the interpretations that violate `φ`. Darwiche,
Pearl (1997), (CR2). -/
def CR2 : Prop := ∀ Ψ φ ω₁ ω₂, ¬S.Sat ω₁ φ → ¬S.Sat ω₂ φ →
  ((r Ψ).le ω₁ ω₂ ↔ (r (op Ψ φ)).le ω₁ ω₂)

/-- A model of `φ` that is strictly below an interpretation that violates `φ` stays so. Darwiche,
Pearl (1997), (CR3). -/
def CR3 : Prop := ∀ Ψ φ ω₁ ω₂, S.Sat ω₁ φ → ¬S.Sat ω₂ φ →
  (r Ψ).lt ω₁ ω₂ → (r (op Ψ φ)).lt ω₁ ω₂

/-- A model of `φ` that is below an interpretation that violates `φ` stays so. Darwiche, Pearl
(1997), (CR4). -/
def CR4 : Prop := ∀ Ψ φ ω₁ ω₂, S.Sat ω₁ φ → ¬S.Sat ω₂ φ →
  (r Ψ).le ω₁ ω₂ → (r (op Ψ φ)).le ω₁ ω₂

end Conditions

/-! ### Correspondence of postulates and conditions -/

variable {S : SatisfactionSystem Ω L} [S.IsExpressive] {𝔼 : EpistemicSpace S.toConsequenceSystem E}
  {op : E → L → E} {r : E → TotalPreorder Ω}

omit [Connectives L] in
/-- The order of two interpretations is determined by the revision by a formula with these two
models. Used to derive the conditions from the postulates. -/
theorem mem_models_pair_iff (h : IsRevisionCompatible 𝔼 op r) {Ψ : E} {ω₁ ω₂ : Ω} :
    ω₁ ∈ 𝔼.models (op Ψ (S.formOf {ω₁, ω₂})) ↔ (r Ψ).le ω₁ ω₂ := by
  -- The models after the revision are the minimal elements of `{ω₁, ω₂}`.
  rw [h, models_formOf, TotalPreorder.mem_min_pair]

omit [Connectives L] in
/-- (C1) corresponds to (CR1). Darwiche, Pearl (1997), Theorem 13. -/
theorem c1_iff (h : IsRevisionCompatible 𝔼 op r) : C1 𝔼 op ↔ CR1 S op r := by
  constructor
  · -- (→) Revise by `ψ = form(ω₁, ω₂)`, which implies `φ`.
    intro hC Ψ φ ω₁ ω₂ h₁ h₂
    have heq := hC Ψ φ (S.formOf {ω₁, ω₂}) (mem_toConsequenceSystem_singleton_iff.2 (by
      rw [models_formOf]
      rintro ω (rfl | rfl)
      exacts [mem_models_singleton.2 h₁, mem_models_singleton.2 h₂]))
    rw [← mem_models_pair_iff h, ← mem_models_pair_iff h, bel_eq_iff.1 heq]
  · -- (←) The preorders agree on the models of `ψ`, so these have the same minimal elements.
    intro hC Ψ φ ψ hψ
    have hsub := mem_toConsequenceSystem_singleton_iff.1 hψ
    rw [bel_eq_iff, h, h]
    exact TotalPreorder.min_congr fun ω₁ h₁ ω₂ h₂ ↦ (hC Ψ φ ω₁ ω₂
      (mem_models_singleton.1 (hsub h₁)) (mem_models_singleton.1 (hsub h₂))).symm

/-- (C2) corresponds to (CR2). Darwiche, Pearl (1997), Theorem 13. -/
theorem c2_iff [S.IsClassical] (h : IsRevisionCompatible 𝔼 op r) :
    C2 𝔼 op ↔ CR2 S op r := by
  constructor
  · -- (→) Revise by `ψ = form(ω₁, ω₂)`, which implies `∼φ`.
    intro hC Ψ φ ω₁ ω₂ h₁ h₂
    have heq := hC Ψ φ (S.formOf {ω₁, ω₂}) (mem_toConsequenceSystem_singleton_iff.2 (by
      rw [models_formOf]
      rintro ω (rfl | rfl)
      exacts [by simpa using h₁, by simpa using h₂]))
    rw [← mem_models_pair_iff h, ← mem_models_pair_iff h, bel_eq_iff.1 heq]
  · -- (←) The preorders agree on the models of `ψ`, so these have the same minimal elements.
    intro hC Ψ φ ψ hψ
    have hsub := mem_toConsequenceSystem_singleton_iff.1 hψ
    rw [bel_eq_iff, h, h]
    exact TotalPreorder.min_congr fun ω₁ h₁ ω₂ h₂ ↦ (hC Ψ φ ω₁ ω₂
      (by simpa using hsub h₁) (by simpa using hsub h₂)).symm

omit [Connectives L] in
/-- (C3) corresponds to (CR3). Darwiche, Pearl (1997), Theorem 13. -/
theorem c3_iff [Finite Ω] (h : IsRevisionCompatible 𝔼 op r) : C3 𝔼 op ↔ CR3 S op r := by
  constructor
  · -- (→) Let `ω₁ < ω₂`. After revising by `ψ = form(ω₁, ω₂)` only `ω₁` is possible, so `φ` is
    -- believed. By (C3) this also holds after revising by `φ` first, so `ω₂` is not possible then.
    intro hC Ψ φ ω₁ ω₂ h₁ h₂ hlt
    have hφ := hC Ψ φ (S.formOf {ω₂, ω₁}) (mem_bel_iff.2 (by
      rw [h, models_formOf]
      intro ω hω
      rcases hω.1 with rfl | rfl
      · exact absurd ⟨ω₁, by simp, hlt⟩ hω.2
      · exact mem_models_singleton.2 h₁))
    exact TotalPreorder.lt_iff_not_le.2 fun hle ↦
      h₂ (mem_models_singleton.1 (mem_bel_iff.1 hφ ((mem_models_pair_iff h).2 hle)))
  · -- (←) Suppose that after both revisions some model `ω₂` violates `φ`. Take a minimal model `ω₁`
    -- of `ψ` before the first revision; it satisfies `φ`, so `ω₂` is not minimal and `ω₁ < ω₂`. By
    -- (CR3) this stays so, a contradiction.
    intro hC Ψ φ ψ hφ
    rw [mem_bel_iff, h] at hφ ⊢
    intro ω₂ hω₂
    by_contra hn
    obtain ⟨ω₁, hω₁⟩ := TotalPreorder.min_nonempty (r := r Ψ) ⟨ω₂, hω₂.1⟩
    have hlt : (r Ψ).lt ω₁ ω₂ := TotalPreorder.lt_iff_not_le.2 fun hle ↦
      hn (hφ (TotalPreorder.mem_min.2 ⟨hω₂.1, fun ω hω ↦
        (r Ψ).trans hle ((TotalPreorder.mem_min.1 hω₁).2 ω hω)⟩))
    exact hω₂.2 ⟨ω₁, hω₁.1, hC Ψ φ ω₁ ω₂ (mem_models_singleton.1 (hφ hω₁))
      (mt mem_models_singleton.2 hn) hlt⟩

/-- (C4) corresponds to (CR4). Darwiche, Pearl (1997), Theorem 13. -/
theorem c4_iff [Finite Ω] [S.IsClassical] (h : IsRevisionCompatible 𝔼 op r) :
    C4 𝔼 op ↔ CR4 S op r := by
  constructor
  · -- (→) Let `ω₁ ≤ ω₂`. After revising by `ψ = form(ω₁, ω₂)`, `ω₁` is possible, so `∼φ` is not
    -- believed. By (C4) this also holds after revising by `φ` first, so `ω₁` is possible then.
    intro hC Ψ φ ω₁ ω₂ h₁ h₂ hle
    have hφ := hC Ψ φ (S.formOf {ω₁, ω₂}) fun hmem ↦ by
      have := mem_bel_iff.1 hmem ((mem_models_pair_iff h).2 hle)
      rw [models_not] at this
      exact this (mem_models_singleton.2 h₁)
    obtain ⟨ω, hω, hωφ⟩ := Set.not_subset.1 (mt mem_bel_iff.2 hφ)
    rw [models_not, Set.mem_compl_iff, not_not, mem_models_singleton] at hωφ
    have hωpair : ω ∈ ({ω₁, ω₂} : Set Ω) := by
      rw [h, models_formOf] at hω
      exact hω.1
    -- This interpretation satisfies `φ`, so it is `ω₁` and not `ω₂`.
    rcases hωpair with rfl | rfl
    · exact (mem_models_pair_iff h).1 hω
    · exact absurd hωφ h₂
  · -- (←) Some minimal model `ω₁` of `ψ` satisfies `φ`. Suppose that after revising by `φ`, all
    -- minimal models of `ψ` violate `φ`, and take one of them, `ω₂`. Then `ω₁ ≤ ω₂` before, and by
    -- (CR4) also afterwards. So `ω₁` is minimal afterwards, a contradiction.
    intro hC Ψ φ ψ hφ hmem
    obtain ⟨ω₁, hω₁, h₁⟩ := Set.not_subset.1 (mt mem_bel_iff.2 hφ)
    rw [models_not, Set.mem_compl_iff, not_not] at h₁
    rw [h] at hω₁
    rw [mem_bel_iff, h, models_not] at hmem
    obtain ⟨ω₂, hω₂⟩ := TotalPreorder.min_nonempty (r := r (op Ψ φ)) ⟨ω₁, hω₁.1⟩
    have hle := hC Ψ φ ω₁ ω₂ (mem_models_singleton.1 h₁)
      (mt mem_models_singleton.2 (hmem hω₂)) ((TotalPreorder.mem_min.1 hω₁).2 ω₂ hω₂.1)
    exact hmem (TotalPreorder.mem_min.2 ⟨hω₁.1, fun ω hω ↦
      (r (op Ψ φ)).trans hle ((TotalPreorder.mem_min.1 hω₂).2 ω hω)⟩) h₁

end IteratedRevision

/-- `op` is an iterated revision operator for `𝔼`: it satisfies (R1)–(R6) and (C1)–(C4). -/
structure IsIteratedRevision {C : ConsequenceSystem L} (𝔼 : EpistemicSpace C E) (op : E → L → E) :
    Prop extends IsRevision 𝔼 op where
  /-- A later input that implies the earlier one makes it redundant. -/
  c1 : IteratedRevision.C1 𝔼 op
  /-- A later input that contradicts the earlier one prevails. -/
  c2 : IteratedRevision.C2 𝔼 op
  /-- Revising by `φ` first does not lead to giving up `φ`. -/
  c3 : IteratedRevision.C3 𝔼 op
  /-- Revising by `φ` first does not lead to believing `∼φ`. -/
  c4 : IteratedRevision.C4 𝔼 op

/-- **Representation theorem for iterated revision**: an operator satisfies (R1)–(R6) and (C1)–(C4)
iff it is represented by a faithful assignment that satisfies (CR1)–(CR4). Darwiche, Pearl (1997),
Theorems 9 and 13. -/
theorem isIteratedRevision_iff_exists_isFaithful {S : SatisfactionSystem Ω L} [Finite Ω]
    [S.IsClassical] [S.IsExpressive] {𝔼 : EpistemicSpace S.toConsequenceSystem E}
    {op : E → L → E} :
    IsIteratedRevision 𝔼 op ↔ ∃ r, IsFaithful 𝔼 r ∧ IsRevisionCompatible 𝔼 op r ∧
      IteratedRevision.CR1 S op r ∧ IteratedRevision.CR2 S op r ∧ IteratedRevision.CR3 S op r ∧
      IteratedRevision.CR4 S op r := by
  constructor
  · -- (→) Take a faithful assignment that represents `op`, and translate each postulate.
    intro h
    obtain ⟨r, hr, hop⟩ := h.exists_isFaithful
    exact ⟨r, hr, hop, (IteratedRevision.c1_iff hop).1 h.c1, (IteratedRevision.c2_iff hop).1 h.c2,
      (IteratedRevision.c3_iff hop).1 h.c3, (IteratedRevision.c4_iff hop).1 h.c4⟩
  · -- (←) Translate each condition back.
    rintro ⟨r, hr, hop, h₁, h₂, h₃, h₄⟩
    exact ⟨hop.isRevision hr, (IteratedRevision.c1_iff hop).2 h₁,
      (IteratedRevision.c2_iff hop).2 h₂, (IteratedRevision.c3_iff hop).2 h₃,
      (IteratedRevision.c4_iff hop).2 h₄⟩

end EpistemicSpace

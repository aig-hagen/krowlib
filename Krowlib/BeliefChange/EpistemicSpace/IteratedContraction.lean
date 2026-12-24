/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.BeliefChange.EpistemicSpace.Contraction

/-!
# Iterated contraction

The postulates of Konieczny, Pino Pérez (2017) for iterated contraction, and their characterization
by conditions on faithful assignments.

## Main definitions

* `EpistemicSpace.IteratedContraction.C8`, `C9`, `C10`, `C11`: the postulates for iterated
  contraction. (C11) is corrected, see below.
* `EpistemicSpace.IsIteratedContraction 𝔼 op`: `op` satisfies (C1)–(C11).
* `EpistemicSpace.IteratedContraction.Condition4`, `Condition5`, `Condition6`, `Condition7`: the
  conditions on the change of the preorders.

## Main results

* `EpistemicSpace.IteratedContraction.c8_iff`, `c9_iff`, `c10_iff`, `c11_iff`: each postulate
  corresponds to one condition. Konieczny, Pino Pérez (2017), Theorem 4.
* `EpistemicSpace.isIteratedContraction_iff_exists_isFaithful`: the representation theorem for
  iterated contraction.
* `EpistemicSpace.IsContraction.not_c11Printed`: the postulate (C11) as printed in the paper is
  violated by every contraction operator, as soon as some state has a nontrivial consistent belief.

## Conventions

* The earlier input is `χ`, the later ones are `φ` and `φ ⊔ ψ`; in the paper they are `γ`, `α` and
  `α ∨ β`.

## Implementation notes

* **Correction of (C11).** The paper states (C10) and (C11) with the same implication, from the
  situation after the contraction by `χ` to the one before. For (C10) this corresponds to
  Condition 6, as the paper proves. For (C11), whose proof is omitted there, it is the converse of
  what Condition 7 says. With the implication reversed, (C11) corresponds to Condition 7,
  as claimed there. The printed version is `C11Printed`; that it cannot be meant is shown by
  `EpistemicSpace.IsContraction.not_c11Printed`.

## References

* S. Konieczny, R. Pino Pérez, *On iterated contraction: syntactic characterization, representation
  theorem and limitations of the Levi identity*, SUM 2017.
-/

@[expose] public section

open Tarskian ConsequenceSystem SatisfactionSystem

namespace EpistemicSpace

variable {L E Ω : Type*} [Connectives L]

namespace IteratedContraction

/-! ### Postulates -/

section Postulates

variable {C : ConsequenceSystem L} (𝔼 : EpistemicSpace C E) (op : E → L → E)

/-- If `∼φ` implies `χ`, then contracting by `χ` first does not change whether the beliefs after
contracting by `φ` are kept when contracting by `φ ⊔ ψ`. Konieczny, Pino Pérez (2017), (C8). -/
def C8 : Prop := ∀ Ψ χ φ ψ, χ ∈ C {∼φ} →
  (𝔼.bel (op Ψ φ) ⊆ 𝔼.bel (op Ψ (φ ⊔ ψ)) ↔
    𝔼.bel (op (op Ψ χ) φ) ⊆ 𝔼.bel (op (op Ψ χ) (φ ⊔ ψ)))

/-- The same as in (C8) holds if `χ` implies `φ`. Konieczny, Pino Pérez (2017), (C9). -/
def C9 : Prop := ∀ Ψ χ φ ψ, φ ∈ C {χ} →
  (𝔼.bel (op Ψ φ) ⊆ 𝔼.bel (op Ψ (φ ⊔ ψ)) ↔
    𝔼.bel (op (op Ψ χ) φ) ⊆ 𝔼.bel (op (op Ψ χ) (φ ⊔ ψ)))

/-- If `∼ψ` implies `χ`, and the beliefs after contracting by `φ` are kept when contracting by
`φ ⊔ ψ`, both after contracting by `χ`, then this also holds without contracting by `χ`. Konieczny,
Pino Pérez (2017), (C10). -/
def C10 : Prop := ∀ Ψ χ φ ψ, χ ∈ C {∼ψ} →
  𝔼.bel (op (op Ψ χ) φ) ⊆ 𝔼.bel (op (op Ψ χ) (φ ⊔ ψ)) →
    𝔼.bel (op Ψ φ) ⊆ 𝔼.bel (op Ψ (φ ⊔ ψ))

/-- If `χ` implies `ψ`, and the beliefs after contracting by `φ` are kept when contracting by
`φ ⊔ ψ`, then this also holds after contracting by `χ`. Konieczny, Pino Pérez (2017), (C11).

Deviation: the implication is reversed in the paper, see the implementation notes and
`C11Printed`. -/
def C11 : Prop := ∀ Ψ χ φ ψ, ψ ∈ C {χ} →
  𝔼.bel (op Ψ φ) ⊆ 𝔼.bel (op Ψ (φ ⊔ ψ)) →
    𝔼.bel (op (op Ψ χ) φ) ⊆ 𝔼.bel (op (op Ψ χ) (φ ⊔ ψ))

/-- The postulate (C11) as it is printed in Konieczny, Pino Pérez (2017). It is only used to show
that it is not satisfiable in nontrivial cases, see `EpistemicSpace.IsContraction.not_c11Printed`;
the intended postulate is `C11`. -/
def C11Printed : Prop := ∀ Ψ χ φ ψ, ψ ∈ C {χ} →
  𝔼.bel (op (op Ψ χ) φ) ⊆ 𝔼.bel (op (op Ψ χ) (φ ⊔ ψ)) →
    𝔼.bel (op Ψ φ) ⊆ 𝔼.bel (op Ψ (φ ⊔ ψ))

end Postulates

/-! ### Conditions on assignments -/

section Conditions

omit [Connectives L]

variable (S : SatisfactionSystem Ω L) (op : E → L → E) (r : E → TotalPreorder Ω)

/-- Contracting by `χ` does not change the order of the models of `χ`. Konieczny, Pino Pérez (2017),
Theorem 4, Condition 4. -/
def Condition4 : Prop := ∀ Ψ χ ω₁ ω₂, S.Sat ω₁ χ → S.Sat ω₂ χ →
  ((r Ψ).le ω₁ ω₂ ↔ (r (op Ψ χ)).le ω₁ ω₂)

/-- Contracting by `χ` does not change the order of the interpretations that violate `χ`. Konieczny,
Pino Pérez (2017), Theorem 4, Condition 5. -/
def Condition5 : Prop := ∀ Ψ χ ω₁ ω₂, ¬S.Sat ω₁ χ → ¬S.Sat ω₂ χ →
  ((r Ψ).le ω₁ ω₂ ↔ (r (op Ψ χ)).le ω₁ ω₂)

/-- An interpretation that violates `χ` and is strictly below a model of `χ` stays so. Konieczny,
Pino Pérez (2017), Theorem 4, Condition 6. -/
def Condition6 : Prop := ∀ Ψ χ ω₁ ω₂, ¬S.Sat ω₁ χ → S.Sat ω₂ χ →
  (r Ψ).lt ω₁ ω₂ → (r (op Ψ χ)).lt ω₁ ω₂

/-- An interpretation that violates `χ` and is below a model of `χ` stays so. Konieczny, Pino Pérez
(2017), Theorem 4, Condition 7. -/
def Condition7 : Prop := ∀ Ψ χ ω₁ ω₂, ¬S.Sat ω₁ χ → S.Sat ω₂ χ →
  (r Ψ).le ω₁ ω₂ → (r (op Ψ χ)).le ω₁ ω₂

end Conditions

/-! ### Correspondence of postulates and conditions -/

variable {S : SatisfactionSystem Ω L} [S.IsClassical] {𝔼 : EpistemicSpace S.toConsequenceSystem E}
  {op : E → L → E} {r : E → TotalPreorder Ω}

/-- The comparison that occurs in all four postulates, in terms of the preorder: every minimal
interpretation that violates `φ ⊔ ψ` is minimal among those that violate `φ`. -/
theorem bel_subset_bel_or_iff (hr : IsFaithful 𝔼 r) (h : IsContractionCompatible 𝔼 op r) (Ψ : E)
    (φ ψ : L) : 𝔼.bel (op Ψ φ) ⊆ 𝔼.bel (op Ψ (φ ⊔ ψ)) ↔
      (r Ψ).min (S.models {∼φ} ∩ S.models {∼ψ}) ⊆ (r Ψ).min (S.models {∼φ}) := by
  -- The interpretations that violate `φ ⊔ ψ` are those that violate both formulas.
  have hor : S.models {∼(φ ⊔ ψ)} = S.models {∼φ} ∩ S.models {∼ψ} := by
    rw [models_not, models_or, Set.compl_union, models_not, models_not]
  rw [bel_subset_iff, h, h, hor]
  -- (←) Add the models of `Ψ` on both sides.
  refine ⟨fun hsub ω hω ↦ ?_, Set.union_subset_union_right _⟩
  -- (→) A model of `Ψ` that violates `φ` is minimal among the interpretations that violate `φ`.
  exact (hsub (.inr hω)).elim (fun hωΨ ↦ hr.mem_min hωΨ hω.1.1) id

/-- The order of two interpretations is determined by the comparison in the postulates, for formulas
that are violated by both of them, and by the first one only. Used to derive the conditions from the
postulates. -/
theorem bel_subset_bel_pair_iff [S.IsExpressive] (hr : IsFaithful 𝔼 r)
    (h : IsContractionCompatible 𝔼 op r) (Ψ : E) (ω₁ ω₂ : Ω) :
    𝔼.bel (op Ψ (S.formOf {ω₁, ω₂}ᶜ)) ⊆ 𝔼.bel (op Ψ (S.formOf {ω₁, ω₂}ᶜ ⊔ S.formOf {ω₁}ᶜ)) ↔
      (r Ψ).le ω₁ ω₂ := by
  -- The comparison says that the minimal elements of `{ω₁}` are minimal in `{ω₁, ω₂}`.
  have hinter : ({ω₁, ω₂} ∩ {ω₁} : Set Ω) = {ω₁} := by simp
  have hmin : (r Ψ).min {ω₁} = {ω₁} := by
    ext ω
    simp +contextual [TotalPreorder.mem_min, TotalPreorder.le_refl]
  rw [bel_subset_bel_or_iff hr h]
  simp only [models_not, models_formOf, compl_compl]
  rw [hinter, hmin, Set.singleton_subset_iff, TotalPreorder.mem_min_pair]

/-- (C8) corresponds to Condition 4. Konieczny, Pino Pérez (2017), Theorem 4, fact (i) of the
proof. -/
theorem c8_iff [S.IsExpressive] (hr : IsFaithful 𝔼 r) (h : IsContractionCompatible 𝔼 op r) :
    C8 𝔼 op ↔ Condition4 S op r := by
  constructor
  · -- (→) Use formulas that are violated by `ω₁` and `ω₂`, and by `ω₁` only.
    intro hC Ψ χ ω₁ ω₂ h₁ h₂
    rw [← bel_subset_bel_pair_iff hr h, ← bel_subset_bel_pair_iff hr h]
    refine hC Ψ χ _ _ (mem_toConsequenceSystem_singleton_iff.2 ?_)
    rw [models_not, models_formOf, compl_compl]
    rintro ω (rfl | rfl)
    exacts [mem_models_singleton.2 h₁, mem_models_singleton.2 h₂]
  · -- (←) All interpretations that violate `φ` are models of `χ`, and the preorders agree there.
    intro hC Ψ χ φ ψ hχ
    have hsub := mem_toConsequenceSystem_singleton_iff.1 hχ
    have hcongr : ∀ N ⊆ S.models {∼φ}, (r Ψ).min N = (r (op Ψ χ)).min N := fun N hN ↦
      TotalPreorder.min_congr fun ω₁ h₁ ω₂ h₂ ↦ hC Ψ χ ω₁ ω₂
        (mem_models_singleton.1 (hsub (hN h₁))) (mem_models_singleton.1 (hsub (hN h₂)))
    rw [bel_subset_bel_or_iff hr h, bel_subset_bel_or_iff hr h, hcongr _ subset_rfl,
      hcongr _ Set.inter_subset_left]

/-- (C9) corresponds to Condition 5. Konieczny, Pino Pérez (2017), Theorem 4, fact (ii) of the
proof. -/
theorem c9_iff [S.IsExpressive] (hr : IsFaithful 𝔼 r) (h : IsContractionCompatible 𝔼 op r) :
    C9 𝔼 op ↔ Condition5 S op r := by
  constructor
  · -- (→) Use formulas that are violated by `ω₁` and `ω₂`, and by `ω₁` only.
    intro hC Ψ χ ω₁ ω₂ h₁ h₂
    rw [← bel_subset_bel_pair_iff hr h, ← bel_subset_bel_pair_iff hr h]
    refine hC Ψ χ _ _ (mem_toConsequenceSystem_singleton_iff.2 ?_)
    rw [models_formOf, Set.subset_compl_comm]
    rintro ω (rfl | rfl)
    exacts [mt mem_models_singleton.1 h₁, mt mem_models_singleton.1 h₂]
  · -- (←) All interpretations that violate `φ` violate `χ`, and the preorders agree there.
    intro hC Ψ χ φ ψ hφ
    have hsub := mem_toConsequenceSystem_singleton_iff.1 hφ
    have hcongr : ∀ N ⊆ S.models {∼φ}, (r Ψ).min N = (r (op Ψ χ)).min N := fun N hN ↦
      TotalPreorder.min_congr fun ω₁ h₁ ω₂ h₂ ↦ hC Ψ χ ω₁ ω₂
        (fun hχ ↦ mem_models_not.1 (hN h₁) (hsub (mem_models_singleton.2 hχ)))
        (fun hχ ↦ mem_models_not.1 (hN h₂) (hsub (mem_models_singleton.2 hχ)))
    rw [bel_subset_bel_or_iff hr h, bel_subset_bel_or_iff hr h, hcongr _ subset_rfl,
      hcongr _ Set.inter_subset_left]

/-- Given Condition 4, (C10) corresponds to Condition 6. Konieczny, Pino Pérez (2017), Theorem 4,
fact (iii) of the proof. -/
theorem c10_iff [S.IsExpressive] (hr : IsFaithful 𝔼 r) (h : IsContractionCompatible 𝔼 op r)
    (h4 : Condition4 S op r) : C10 𝔼 op ↔ Condition6 S op r := by
  constructor
  · -- (→) By contraposition: if `ω₂ ≤ ω₁` after contracting by `χ`, then by (C10) also before.
    intro hC Ψ χ ω₁ ω₂ h₁ h₂ hlt
    refine TotalPreorder.lt_iff_not_le.2 fun hle ↦ TotalPreorder.lt_iff_not_le.1 hlt ?_
    rw [← bel_subset_bel_pair_iff hr h] at hle ⊢
    refine hC Ψ χ _ _ (mem_toConsequenceSystem_singleton_iff.2 ?_) hle
    rw [models_not, models_formOf, compl_compl]
    rintro ω rfl
    exact mem_models_singleton.2 h₂
  · -- (←) Let `ω` be minimal among the interpretations that violate `φ` and `ψ`. It satisfies `χ`.
    intro hC Ψ χ φ ψ hχ
    have hsub := mem_toConsequenceSystem_singleton_iff.1 hχ
    rw [bel_subset_bel_or_iff hr h, bel_subset_bel_or_iff hr h]
    intro hmin ω hω
    have hωχ := mem_models_singleton.1 (hsub hω.1.2)
    refine ⟨hω.1.1, fun ⟨ω', hω', hlt⟩ ↦ ?_⟩
    -- By Condition 4 it is also minimal there after contracting by `χ`, hence by assumption
    -- minimal among the interpretations that violate `φ`.
    have hω₂ : ω ∈ (r (op Ψ χ)).min (S.models {∼φ} ∩ S.models {∼ψ}) := by
      rwa [← TotalPreorder.min_congr (N := S.models {∼φ} ∩ S.models {∼ψ})
        fun ω₁ h₁ ω₂ h₂ ↦ h4 Ψ χ ω₁ ω₂ (mem_models_singleton.1 (hsub h₁.2))
          (mem_models_singleton.1 (hsub h₂.2))]
    -- Suppose `ω' < ω` before, for some `ω'` that violates `φ`. By Condition 4 or 6, depending on
    -- whether `ω'` satisfies `χ`, this holds after contracting by `χ`, a contradiction.
    refine (hmin hω₂).2 ⟨ω', hω', ?_⟩
    by_cases hχ' : S.Sat ω' χ
    · exact ⟨(h4 Ψ χ _ _ hχ' hωχ).1 hlt.1, mt (h4 Ψ χ _ _ hωχ hχ').2 hlt.2⟩
    · exact hC Ψ χ _ _ hχ' hωχ hlt

/-- Given Condition 5, (C11) corresponds to Condition 7. Konieczny, Pino Pérez (2017), Theorem 4,
fact (iv) of the proof, for the corrected postulate.

Deviation: the paper claims this without assuming Condition 5, and omits the proof. -/
theorem c11_iff [S.IsExpressive] (hr : IsFaithful 𝔼 r) (h : IsContractionCompatible 𝔼 op r)
    (h5 : Condition5 S op r) : C11 𝔼 op ↔ Condition7 S op r := by
  constructor
  · -- (→) Use formulas that are violated by `ω₁` and `ω₂`, and by `ω₁` only.
    intro hC Ψ χ ω₁ ω₂ h₁ h₂ hle
    rw [← bel_subset_bel_pair_iff hr h] at hle ⊢
    refine hC Ψ χ _ _ (mem_toConsequenceSystem_singleton_iff.2 ?_) hle
    rw [models_formOf, Set.subset_compl_comm]
    rintro ω rfl
    exact mt mem_models_singleton.1 h₁
  · -- (←) Let `ω` be minimal, after contracting by `χ`, among the interpretations that violate `φ`
    -- and `ψ`. It violates `χ`.
    intro hC Ψ χ φ ψ hψ
    have hsub := mem_toConsequenceSystem_singleton_iff.1 hψ
    have hnot : ∀ ω ∈ S.models {∼ψ}, ¬S.Sat ω χ := fun ω hω hχ ↦
      mem_models_not.1 hω (hsub (mem_models_singleton.2 hχ))
    rw [bel_subset_bel_or_iff hr h, bel_subset_bel_or_iff hr h]
    intro hmin ω hω
    have hωχ := hnot ω hω.1.2
    refine TotalPreorder.mem_min.2 ⟨hω.1.1, fun ω' hω' ↦ ?_⟩
    -- By Condition 5 it was also minimal there before, hence by assumption minimal among the
    -- interpretations that violate `φ`.
    have hω₂ : ω ∈ (r Ψ).min (S.models {∼φ} ∩ S.models {∼ψ}) := by
      rwa [TotalPreorder.min_congr (N := S.models {∼φ} ∩ S.models {∼ψ})
        fun ω₁ h₁ ω₂ h₂ ↦ h5 Ψ χ ω₁ ω₂ (hnot _ h₁.2) (hnot _ h₂.2)]
    -- So `ω ≤ ω'` before, for all `ω'` that violate `φ`. By Condition 5 or 7, depending on whether
    -- `ω'` satisfies `χ`, this holds after contracting by `χ`.
    have hle := (TotalPreorder.mem_min.1 (hmin hω₂)).2 ω' hω'
    by_cases hχ' : S.Sat ω' χ
    · exact hC Ψ χ _ _ hωχ hχ' hle
    · exact (h5 Ψ χ _ _ hωχ hχ').1 hle

end IteratedContraction

/-- `op` is an iterated contraction operator for `𝔼`: it satisfies (C1)–(C11). Konieczny, Pino Pérez
(2017), Section 3, with (C11) corrected. -/
structure IsIteratedContraction {C : ConsequenceSystem L} (𝔼 : EpistemicSpace C E)
    (op : E → L → E) : Prop extends IsContraction 𝔼 op where
  /-- Contracting by `χ` first does not change comparisons within the models of `χ`. -/
  c8 : IteratedContraction.C8 𝔼 op
  /-- Contracting by `χ` first does not change comparisons outside the models of `χ`. -/
  c9 : IteratedContraction.C9 𝔼 op
  /-- Contracting by `χ` first does not improve models of `χ`. -/
  c10 : IteratedContraction.C10 𝔼 op
  /-- Contracting by `χ` first does not worsen interpretations that violate `χ`. -/
  c11 : IteratedContraction.C11 𝔼 op

variable {S : SatisfactionSystem Ω L} [S.IsClassical] {𝔼 : EpistemicSpace S.toConsequenceSystem E}
  {op : E → L → E}

/-- **Representation theorem for iterated contraction**: an operator satisfies (C1)–(C11) iff it is
represented by a faithful assignment that satisfies Conditions 4 to 7. Konieczny, Pino Pérez (2017),
Theorems 3 and 4, for the corrected postulate (C11). -/
theorem isIteratedContraction_iff_exists_isFaithful [Finite Ω] [S.IsExpressive] :
    IsIteratedContraction 𝔼 op ↔ ∃ r, IsFaithful 𝔼 r ∧ IsContractionCompatible 𝔼 op r ∧
      IteratedContraction.Condition4 S op r ∧ IteratedContraction.Condition5 S op r ∧
      IteratedContraction.Condition6 S op r ∧ IteratedContraction.Condition7 S op r := by
  constructor
  · -- (→) Take a faithful assignment that represents `op`, and translate each postulate.
    intro h
    obtain ⟨r, hr, hop⟩ := h.exists_isFaithful
    have h4 := (IteratedContraction.c8_iff hr hop).1 h.c8
    have h5 := (IteratedContraction.c9_iff hr hop).1 h.c9
    exact ⟨r, hr, hop, h4, h5, (IteratedContraction.c10_iff hr hop h4).1 h.c10,
      (IteratedContraction.c11_iff hr hop h5).1 h.c11⟩
  · -- (←) Translate each condition back.
    rintro ⟨r, hr, hop, h4, h5, h6, h7⟩
    exact ⟨hop.isContraction hr, (IteratedContraction.c8_iff hr hop).2 h4,
      (IteratedContraction.c9_iff hr hop).2 h5, (IteratedContraction.c10_iff hr hop h4).2 h6,
      (IteratedContraction.c11_iff hr hop h5).2 h7⟩

/-- The postulate (C11) as printed in Konieczny, Pino Pérez (2017) is violated by every contraction
operator, if in some state `Ψ` the beliefs are consistent and contain a formula `χ` that is not a
tautology. -/
theorem IsContraction.not_c11Printed [Finite Ω] [S.IsExpressive] (h : IsContraction 𝔼 op) {Ψ : E}
    {χ : L} (hcon : S.toConsequenceSystem.Consistent (𝔼.bel Ψ)) (hχ : χ ∈ 𝔼.bel Ψ)
    (hχ' : χ ∉ S.toConsequenceSystem ∅) : ¬IteratedContraction.C11Printed 𝔼 op := by
  intro hC
  obtain ⟨r, hr, hop⟩ := h.exists_isFaithful
  -- Let `ω₂` be a model of `Ψ`, and let `ω₁` be minimal among the interpretations that violate `χ`.
  obtain ⟨ω₂, hω₂⟩ : (𝔼.models Ψ).Nonempty := consistent_iff.1 hcon
  have hne : (S.models {∼χ}).Nonempty := by
    rw [models_not, Set.nonempty_compl]
    exact fun huniv ↦ hχ' fun ω _ ↦ mem_models_singleton.1 (huniv ▸ Set.mem_univ ω)
  obtain ⟨ω₁, hω₁⟩ := TotalPreorder.min_nonempty (r := r Ψ) hne
  have hω₁χ : ω₁ ∉ S.models {χ} := by simpa [models_not] using hω₁.1
  -- After contracting by `χ`, `ω₁` is a model, so `ω₁ ≤ ω₂`.
  have hle : (r (op Ψ χ)).le ω₁ ω₂ :=
    hr.le_of_mem (hop Ψ χ ▸ .inr hω₁) (hop Ψ χ ▸ .inl hω₂)
  -- By the printed postulate this also holds before.
  rw [← IteratedContraction.bel_subset_bel_pair_iff hr hop] at hle
  have hle' := (IteratedContraction.bel_subset_bel_pair_iff hr hop Ψ ω₁ ω₂).1
    (hC Ψ χ _ _ (mem_toConsequenceSystem_singleton_iff.2 (by simpa using hω₁χ)) hle)
  -- But `ω₁` violates the belief `χ`, so it is no model of `Ψ`, and `ω₂ < ω₁`.
  exact (hr.lt_of_notMem hω₂ fun hω₁Ψ ↦ hω₁χ (mem_bel_iff.1 hχ hω₁Ψ)).2 hle'

end EpistemicSpace

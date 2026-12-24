/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.BeliefChange.AGM.PartialMeet
public import Mathlib.Order.Defs.Unbundled

/-!
# Transitively relational partial meet contraction

The supplementary postulates for contraction characterize the partial meet contractions whose
selection function selects the best remainders with respect to a transitive relation.
Alchourrón, Gärdenfors, Makinson (1985), Sections 3 and 4.

## Main definitions

* `AGM.MarksOff C K r γ`: the selection function `γ` selects the remainders that are best with
  respect to the relation `r`.
* `AGM.IsTransitivelyRelational C K γ`: some transitive relation marks off `γ`.
* `AGM.preference C K con`: the relation between remainders determined by a contraction.

## Main results

* `AGM.isContraction_iff_partialMeet`: an operation satisfies the basic and the supplementary
  postulates for contraction iff it is a transitively relational partial meet contraction.
  Alchourrón, Gärdenfors, Makinson (1985), Corollary 4.5.
* `AGM.isRevision_iff_partialMeet`: the same for revision. Fermé, Hansson (2011), Table 1.

## References

* C. E. Alchourrón, P. Gärdenfors, D. Makinson, *On the logic of theory change: partial meet
  contraction and revision functions*, Journal of Symbolic Logic 50 (1985).
* E. Fermé, S. O. Hansson, *AGM 25 years: twenty-five years of research in belief change*, Journal
  of Philosophical Logic 40 (2011).
-/

@[expose] public section

namespace AGM

open Tarskian ConsequenceSystem

variable {L : Type*} (C : ConsequenceSystem L) (K : Set L)

/-! ### Relational selection functions -/

/-- The marking off identity: `γ` selects from the remainders of each formula that is not a
tautology those that are at least as good as all others. Here `r B' B` says that `B` is at least as
good as `B'`. Alchourrón, Gärdenfors, Makinson (1985), Section 4. -/
def MarksOff (r : Set L → Set L → Prop) (γ : Set (Set L) → Set (Set L)) : Prop :=
  ∀ φ, φ ∉ C ∅ → γ (remainders C K φ) =
    {B | B ∈ remainders C K φ ∧ ∀ B' ∈ remainders C K φ, r B' B}

/-- `γ` is transitively relational: it is marked off by a transitive relation. Alchourrón,
Gärdenfors, Makinson (1985), Section 4. -/
def IsTransitivelyRelational (γ : Set (Set L) → Set (Set L)) : Prop :=
  ∃ r : Set L → Set L → Prop, IsTrans (Set L) r ∧ MarksOff C K r γ

/-- The relation between remainders determined by a contraction: `B` is at least as good as `B'` if
both are `K`, or if both are remainders of formulas of `K`, some contraction result is contained in
`B`, and `B` contains the result of every contraction for which both are remainders and whose result
is contained in `B'`. Alchourrón, Gärdenfors, Makinson (1985), proof of Observation 4.4. -/
def preference (con : L → Set L) (B' B : Set L) : Prop :=
  (B' = K ∧ B = K) ∨
    ((∃ φ ∈ K, B' ∈ remainders C K φ) ∧ (∃ φ ∈ K, B ∈ remainders C K φ ∧ con φ ⊆ B) ∧
      ∀ φ, B' ∈ remainders C K φ → B ∈ remainders C K φ → con φ ⊆ B' → con φ ⊆ B)

variable {C K} [Connectives L] [C.IsClassical] {B B' : Set L} {φ ψ χ : L}
  {γ : Set (Set L) → Set (Set L)} {con : L → Set L}

/-- The remainders for a conjunction of formulas of `K` are the remainders for the conjuncts.
Alchourrón, Gärdenfors, Makinson (1985), Lemma 4.1. -/
theorem remainders_and (hK : C.IsClosed K) (hφ : φ ∈ K) (hψ : ψ ∈ K) :
    remainders C K (φ ⊓ ψ) = remainders C K φ ∪ remainders C K ψ := by
  have hand : φ ⊓ ψ ∈ K :=
    (mem_iff_of_isClosed hK).1 (mem_of_taut₂ (mem_of_mem hφ) (mem_of_mem hψ) fun v ↦ by simp; tauto)
  ext B
  constructor
  · -- "⊆": a remainder for `φ ⊓ ψ` does not contain `φ` or does not contain `ψ`. Use Lemma 2.4.
    intro hB
    by_cases hφB : φ ∈ B
    · have hψB : ψ ∉ B := fun hψB ↦ notMem_of_mem_remainders hB
        (mem_of_taut₂ (mem_of_mem hφB) (mem_of_mem hψB) fun v ↦ by simp; tauto)
      exact .inr (mem_remainders_of_notMem hK hB hψ hψB)
    · exact .inl (mem_remainders_of_notMem hK hB hφ hφB)
  · -- "⊇": a remainder for one conjunct does not contain the conjunction. Use Lemma 2.4.
    rintro (hB | hB)
    · exact mem_remainders_of_notMem hK hB hand fun h ↦
        notMem_of_mem_remainders hB (mem_of_taut₁ (mem_of_mem h) fun v ↦ by simp; tauto)
    · exact mem_remainders_of_notMem hK hB hand fun h ↦
        notMem_of_mem_remainders hB (mem_of_taut₁ (mem_of_mem h) fun v ↦ by simp)

/-- A conjunction with a tautology on the right has the same remainders. -/
theorem remainders_and_right (hψ : ψ ∈ C ∅) : remainders C K (φ ⊓ ψ) = remainders C K φ := by
  -- Both formulas are equivalent.
  refine remainders_congr (singleton_eq_iff.2 ⟨?_, ?_⟩)
  · exact mem_of_taut₂ (mem_of_mem rfl) (mem_mono hψ (Set.empty_subset _)) fun v ↦ by simp; tauto
  · exact mem_of_taut₁ (mem_of_mem rfl) fun v ↦ by simp; tauto

/-- A conjunction with a tautology on the left has the same remainders. -/
theorem remainders_and_left (hφ : φ ∈ C ∅) : remainders C K (φ ⊓ ψ) = remainders C K ψ := by
  -- Conjunction is commutative up to equivalence.
  rw [← remainders_and_right (φ := ψ) hφ]
  exact remainders_congr (singleton_eq_of_taut fun v ↦ by simp; tauto)

/-- If a conjunct is not in `K`, then only `K` is selected for the conjunction. -/
theorem IsSelection.eq_of_notMem_and (hK : C.IsClosed K) (hγ : IsSelection C K γ)
    (h : φ ∉ K ∨ ψ ∉ K) : γ (remainders C K (φ ⊓ ψ)) = {K} := by
  -- A belief set that contains a conjunction contains both conjuncts.
  refine hγ.eq_of_notMem hK fun hmem ↦ h.elim (· ?_) (· ?_)
  · exact (mem_iff_of_isClosed hK).1 (mem_of_taut₁ (mem_of_mem hmem) fun v ↦ by simp; tauto)
  · exact (mem_iff_of_isClosed hK).1 (mem_of_taut₁ (mem_of_mem hmem) fun v ↦ by simp)

/-! ### Relational selection functions satisfy the supplementary postulates -/

/-- If `γ` is relational, then what it selects for a conjunction it selects for one of the
conjuncts. This is condition (γ7). Alchourrón, Gärdenfors, Makinson (1985), Observation 4.3. -/
theorem MarksOff.subset_union (hK : C.IsClosed K) (hγ : IsSelection C K γ)
    {r : Set L → Set L → Prop} (h : MarksOff C K r γ) (φ ψ : L) :
    γ (remainders C K (φ ⊓ ψ)) ⊆ γ (remainders C K φ) ∪ γ (remainders C K ψ) := by
  -- If one conjunct is a tautology, then the conjunction has the remainders of the other one.
  by_cases hφ : φ ∈ C ∅
  · rw [remainders_and_left hφ]; exact Set.subset_union_right
  by_cases hψ : ψ ∈ C ∅
  · rw [remainders_and_right hψ]; exact Set.subset_union_left
  -- If one conjunct is not in `K`, then only `K` is selected, for it and for the conjunction.
  by_cases hφK : φ ∈ K
  swap
  · rw [hγ.eq_of_notMem_and hK (.inl hφK), hγ.eq_of_notMem hK hφK]; exact Set.subset_union_left
  by_cases hψK : ψ ∈ K
  swap
  · rw [hγ.eq_of_notMem_and hK (.inr hψK), hγ.eq_of_notMem hK hψK]; exact Set.subset_union_right
  -- Otherwise a selected `B` is best among the remainders for `φ` and those for `ψ`. It is a
  -- remainder for one of them, and best there.
  intro B hB
  have hand : φ ⊓ ψ ∉ C ∅ := fun h ↦ hφ (mem_of_taut₁ h fun v ↦ by simp; tauto)
  rw [h _ hand, remainders_and hK hφK hψK] at hB
  rcases hB with ⟨hB | hB, hbest⟩
  · exact .inl (by rw [h φ hφ]; exact ⟨hB, fun B' hB' ↦ hbest B' (.inl hB')⟩)
  · exact .inr (by rw [h ψ hψ]; exact ⟨hB, fun B' hB' ↦ hbest B' (.inr hB')⟩)

/-- If `γ` is transitively relational and selects some remainder for `φ` in the case of `φ ⊓ ψ`,
then it selects for `φ ⊓ ψ` all that it selects for `φ`. This is condition (γ8). Alchourrón,
Gärdenfors, Makinson (1985), Observation 4.3. -/
theorem MarksOff.subset_of_mem (hK : C.IsClosed K) (hγ : IsSelection C K γ)
    {r : Set L → Set L → Prop} (hr : IsTrans (Set L) r) (h : MarksOff C K r γ)
    (hB : B ∈ remainders C K φ) (hB' : B ∈ γ (remainders C K (φ ⊓ ψ))) :
    γ (remainders C K φ) ⊆ γ (remainders C K (φ ⊓ ψ)) := by
  -- `φ` has a remainder, so it is no tautology. If `ψ` is one, then the remainders agree.
  have hφ : φ ∉ C ∅ := fun hφ ↦ by rw [remainders_eq_empty hφ] at hB; exact hB
  by_cases hψ : ψ ∈ C ∅
  · rw [remainders_and_right hψ]
  -- If `φ ∉ K`, then only `K` is selected in both cases.
  by_cases hφK : φ ∈ K
  swap
  · rw [hγ.eq_of_notMem_and hK (.inl hφK), hγ.eq_of_notMem hK hφK]
  -- If `ψ ∉ K`, then only `K` is selected for `φ ⊓ ψ`; but `K` is no remainder for `φ ∈ K`.
  by_cases hψK : ψ ∈ K
  swap
  · rw [hγ.eq_of_notMem_and hK (.inr hψK)] at hB'
    exact absurd hB' (ne_of_mem_remainders hφK hB)
  -- Otherwise let `B₁` be selected for `φ`. It is at least as good as `B`, which is at least as
  -- good as all remainders for `φ ⊓ ψ`. So `B₁` is selected for `φ ⊓ ψ`, by transitivity.
  intro B₁ hB₁
  have hand : φ ⊓ ψ ∉ C ∅ := fun h ↦ hφ (mem_of_taut₁ h fun v ↦ by simp; tauto)
  rw [h φ hφ] at hB₁
  rw [h _ hand] at hB' ⊢
  refine ⟨?_, fun B₂ hB₂ ↦ hr.trans _ _ _ (hB'.2 B₂ hB₂) (hB₁.2 B hB)⟩
  rw [remainders_and hK hφK hψK]
  exact .inl hB₁.1

/-- Transitively relational partial meet contractions satisfy all postulates for contraction.
Alchourrón, Gärdenfors, Makinson (1985), Observations 4.2 and 4.3. -/
theorem IsSelection.isContraction [C.IsCompact] (hK : C.IsClosed K) (hγ : IsSelection C K γ)
    (hrel : IsTransitivelyRelational C K γ) : IsContraction C K (partialMeet C K γ) where
  toIsBasicContraction := hγ.isBasicContraction hK
  conjunctiveOverlap φ ψ χ hχ B hB := by
    -- What is selected for `φ ⊓ ψ` is selected for `φ` or for `ψ`, so it contains `χ`.
    obtain ⟨r, -, h⟩ := hrel
    exact (h.subset_union hK hγ φ ψ hB).elim (hχ.1 B) (hχ.2 B)
  conjunctiveInclusion φ ψ hφ := by
    obtain ⟨r, hr, h⟩ := hrel
    by_cases hφK : φ ∈ K
    swap
    · -- If `φ ∉ K`, then both contractions are `K`.
      rw [partialMeet, partialMeet, hγ.eq_of_notMem_and hK (.inl hφK), hγ.eq_of_notMem hK hφK]
    -- Some set `B` selected for `φ ⊓ ψ` does not contain `φ`.
    obtain ⟨B, hB, hφB⟩ : ∃ B ∈ γ (remainders C K (φ ⊓ ψ)), φ ∉ B := by
      by_contra! hall
      exact hφ hall
    -- It is not `K`, so it is a remainder for `φ ⊓ ψ`, and by Lemma 2.4 one for `φ`.
    rcases (remainders C K (φ ⊓ ψ)).eq_empty_or_nonempty with hempty | hne
    · rw [hγ.eq_of_empty _ hempty] at hB
      exact absurd (hB ▸ hφK) hφB
    have hBφ := mem_remainders_of_notMem hK (hγ.subset _ hne hB) hφK hφB
    -- So all sets selected for `φ` are selected for `φ ⊓ ψ`, and the intersection for `φ` is
    -- larger.
    exact Set.sInter_subset_sInter (h.subset_of_mem hK hγ hr hBφ hB)

/-! ### Contractions are transitively relational -/

/-- Partial antitony: a consequence of `φ` that is in `K ÷ φ` is in `K ÷ (φ ⊓ ψ)`. Alchourrón,
Gärdenfors, Makinson (1985), Observation 3.3, from (÷7) to (÷P). -/
theorem IsContraction.mem_and_of_mem (h : IsContraction C K con) (hχ : χ ∈ con φ)
    (hφχ : χ ∈ C {φ}) (ψ : L) : χ ∈ con (φ ⊓ ψ) := by
  -- `φ ⊓ ψ` is equivalent to `(φ ⟹ ψ) ⊓ φ`, so it suffices to show `χ ∈ K ÷ (φ ⟹ ψ)`.
  rw [h.extensionality (φ ⊓ ψ) ((φ ⟹ ψ) ⊓ φ) (singleton_eq_of_taut fun v ↦ by simp; tauto)]
  refine h.conjunctiveOverlap _ _ ⟨?_, hχ⟩
  -- By recovery, `K ÷ (φ ⟹ ψ)` implies `(φ ⟹ ψ) ⟹ χ`. Since `φ ⟹ χ` is a tautology, it implies
  -- `χ`.
  rw [← insert_empty_eq φ, mem_insert_iff] at hφχ
  exact (mem_iff_of_isClosed (h.closure _)).1 (mem_of_taut₂
    (mem_insert_iff.1 (h.recovery (φ ⟹ ψ) (h.inclusion _ hχ)))
    (mem_mono hφχ (Set.empty_subset _)) fun v ↦ by simp; tauto)

/-- The covering condition: `K ÷ (φ ⊓ ψ)` is contained in `K ÷ φ` or in `K ÷ ψ`. Alchourrón,
Gärdenfors, Makinson (1985), Observation 3.4. -/
theorem IsContraction.subset_or_subset (h : IsContraction C K con) (φ ψ : L) :
    con (φ ⊓ ψ) ⊆ con φ ∨ con (φ ⊓ ψ) ⊆ con ψ := by
  -- If `φ ∉ K ÷ (φ ⊓ ψ)`, use conjunctive inclusion for `φ`.
  by_cases hφ : φ ∈ con (φ ⊓ ψ)
  swap
  · exact .inl (h.conjunctiveInclusion φ ψ hφ)
  have hcomm : con (φ ⊓ ψ) = con (ψ ⊓ φ) :=
    h.extensionality _ _ (singleton_eq_of_taut fun v ↦ by simp; tauto)
  -- If `ψ ∉ K ÷ (φ ⊓ ψ)`, use it for `ψ`.
  by_cases hψ : ψ ∈ con (φ ⊓ ψ)
  swap
  · exact .inr (hcomm ▸ h.conjunctiveInclusion ψ φ (hcomm ▸ hψ))
  -- Otherwise `φ ⊓ ψ ∈ K ÷ (φ ⊓ ψ)`, so by success `φ ⊓ ψ` is a tautology, and so is `φ`.
  have hand : φ ⊓ ψ ∈ C ∅ := by
    by_contra hand
    exact h.success _ hand ((mem_iff_of_isClosed (h.closure _)).1
      (mem_of_taut₂ (mem_of_mem hφ) (mem_of_mem hψ) fun v ↦ by simp; tauto))
  -- Then both formulas are equivalent.
  refine .inl (h.extensionality _ _ (singleton_eq_iff.2
    ⟨mem_mono hand (Set.empty_subset _), mem_mono ?_ (Set.empty_subset _)⟩)).subset
  exact mem_of_taut₁ hand fun v ↦ by simp; tauto

/-- A remainder for `ψ` that contains `K ÷ (φ ⊓ ψ)` contains `K ÷ ψ`. This is the common last step
of the two parts of the proof of Alchourrón, Gärdenfors, Makinson (1985), Observation 4.4. -/
theorem IsContraction.subset_of_and_subset (hK : C.IsClosed K) (h : IsContraction C K con)
    (hB : B ∈ remainders C K ψ) (hsub : con (φ ⊓ ψ) ⊆ B) : con ψ ⊆ B := by
  intro χ hχ
  by_contra hχB
  -- Let `χ ∈ K ÷ ψ` with `χ ∉ B`. Then `ψ ⊔ χ` is in `K ÷ ψ`, so by partial antitony it is in
  -- `K ÷ (φ ⊓ ψ)`, and hence in `B`.
  have hor : ψ ⊔ χ ∈ B := by
    refine hsub ?_
    rw [h.extensionality (φ ⊓ ψ) (ψ ⊓ φ) (singleton_eq_of_taut fun v ↦ by simp; tauto)]
    refine h.mem_and_of_mem ?_ (mem_of_taut₁ (mem_of_mem rfl) fun v ↦ by simp; tauto) φ
    exact (mem_iff_of_isClosed (h.closure ψ)).1
      (mem_of_taut₁ (mem_of_mem hχ) fun v ↦ by simp; tauto)
  -- Since `B` is maximal and does not contain `χ ∈ K`, it contains `χ ⟹ ψ`. So `B` implies `ψ`, a
  -- contradiction.
  exact notMem_of_mem_remainders hB (mem_of_taut₂ (mem_of_mem hor)
    (mem_of_mem (imp_mem_of_notMem hK hB (h.inclusion ψ hχ) hχB)) fun v ↦ by simp; tauto)

omit [Connectives L] [C.IsClassical] in
/-- If `K` itself is comparable with `B` by `preference`, then `B = K`, and conversely. -/
theorem eq_iff_of_preference (h : preference C K con B' B) : B' = K ↔ B = K := by
  rcases h with ⟨h', h⟩ | ⟨⟨φ, hφ, hB'⟩, ⟨ψ, hψ, hB, -⟩, -⟩
  · -- Both sets are `K`.
    exact iff_of_true h' h
  · -- Both sets are remainders of formulas of `K`, so none of them is `K`.
    exact iff_of_false (ne_of_mem_remainders hφ hB') (ne_of_mem_remainders hψ hB)

/-- The relation determined by a contraction is transitive. Alchourrón, Gärdenfors, Makinson (1985),
proof of Observation 4.4. -/
theorem IsContraction.isTrans_preference (hK : C.IsClosed K) (h : IsContraction C K con) :
    IsTrans (Set L) (preference C K con) := by
  refine ⟨fun B₂ B₁ B h₂₁ h₁ ↦ ?_⟩
  -- If one of the sets is `K`, then all of them are.
  by_cases hBK : B = K
  · have hB₁K := (eq_iff_of_preference h₁).2 hBK
    exact .inl ⟨(eq_iff_of_preference h₂₁).2 hB₁K, hBK⟩
  have hB₁K : B₁ ≠ K := fun h ↦ hBK ((eq_iff_of_preference h₁).1 h)
  -- Otherwise only the second alternative of the definition is possible.
  obtain ⟨-, hB, h₁⟩ := h₁.resolve_left fun h ↦ hBK h.2
  obtain ⟨hB₂, ⟨φ, hφ, hB₁φ, hconφ⟩, h₂₁⟩ := h₂₁.resolve_left fun h ↦ hB₁K h.2
  refine .inr ⟨hB₂, hB, fun ψ hB₂ψ hBψ hconψ ↦ ?_⟩
  -- Let `B₂` and `B` be remainders for `ψ`, and `K ÷ ψ ⊆ B₂`. Then `ψ ∈ K`, since `B ≠ K`.
  have hψ : ψ ∈ K := by
    by_contra hψ
    rw [remainders_eq_of_notMem hK hψ] at hBψ
    exact hBK hBψ
  -- `B₁` is a remainder for some `φ ∈ K` with `K ÷ φ ⊆ B₁`. All three sets are remainders for
  -- `φ ⊓ ψ`.
  have hR := remainders_and hK hφ hψ
  have hB₂' : B₂ ∈ remainders C K (φ ⊓ ψ) := hR ▸ .inr hB₂ψ
  have hB₁' : B₁ ∈ remainders C K (φ ⊓ ψ) := hR ▸ .inl hB₁φ
  have hB' : B ∈ remainders C K (φ ⊓ ψ) := hR ▸ .inr hBψ
  -- By covering, `K ÷ (φ ⊓ ψ)` is contained in `K ÷ φ ⊆ B₁` or in `K ÷ ψ ⊆ B₂`. In both cases it is
  -- contained in `B`.
  have hsub : con (φ ⊓ ψ) ⊆ B := by
    rcases h.subset_or_subset φ ψ with hle | hle
    · exact h₁ _ hB₁' hB' (hle.trans hconφ)
    · exact h₁ _ hB₁' hB' (h₂₁ _ hB₂' hB₁' (hle.trans hconψ))
  -- So `K ÷ ψ` is contained in `B`.
  exact h.subset_of_and_subset hK hBψ hsub

/-- The relation determined by a contraction marks off its selection function. Alchourrón,
Gärdenfors, Makinson (1985), proof of Observation 4.4. -/
theorem IsContraction.marksOff_preference [C.IsCompact] (hK : C.IsClosed K)
    (h : IsContraction C K con) : MarksOff C K (preference C K con) (selectionOf C K con) := by
  intro φ hφ
  have hne := remainders_nonempty (K := K) hφ
  ext B
  rw [h.mem_selectionOf_iff hK hne]
  refine and_congr_right fun hB ↦ ⟨fun hcon B' hB' ↦ ?_, fun hbest ↦ ?_⟩
  · -- "⊆": let `K ÷ φ ⊆ B`, and let `B'` be another remainder for `φ`.
    by_cases hφK : φ ∈ K
    swap
    · -- If `φ ∉ K`, then `K` is the only remainder.
      rw [remainders_eq_of_notMem hK hφK] at hB hB'
      exact .inl ⟨hB', hB⟩
    refine .inr ⟨⟨φ, hφK, hB'⟩, ⟨φ, hφK, hB, hcon⟩, fun ψ hB'ψ hBψ hconψ ↦ ?_⟩
    -- Let both be remainders for `ψ`, and `K ÷ ψ ⊆ B'`. First, `K ÷ (φ ⊓ ψ) ⊆ K ÷ φ`: by covering,
    -- otherwise `K ÷ (φ ⊓ ψ) ⊆ K ÷ ψ ⊆ B'`, which does not contain `φ`; use conjunctive inclusion.
    have hsub : con (φ ⊓ ψ) ⊆ con φ := by
      refine (h.subset_or_subset φ ψ).elim id fun hle ↦ h.conjunctiveInclusion φ ψ fun hmem ↦ ?_
      exact notMem_of_mem_remainders hB' (mem_of_mem (hconψ (hle hmem)))
    -- So `K ÷ (φ ⊓ ψ) ⊆ B`, and hence `K ÷ ψ ⊆ B`.
    exact h.subset_of_and_subset hK hBψ (hsub.trans hcon)
  · -- "⊇": let `B` be at least as good as all remainders for `φ`, in particular as some selected
    -- remainder `B'`. Since `K ÷ φ ⊆ B'`, also `K ÷ φ ⊆ B`.
    obtain ⟨B', hB'⟩ := (h.isSelection_selectionOf hK).nonempty φ hne
    obtain ⟨hB', hcon⟩ := (h.mem_selectionOf_iff hK hne).1 hB'
    rcases hbest B' hB' with ⟨hB'K, hBK⟩ | ⟨-, -, hall⟩
    · exact hBK ▸ hB'K ▸ hcon
    · exact hall φ hB' hB hcon

/-! ### Representation theorems -/

/-- **Representation theorem for contraction**: an operation on a belief set satisfies the basic and
the supplementary postulates for contraction iff it is a transitively relational partial meet
contraction. Alchourrón, Gärdenfors, Makinson (1985), Corollary 4.5. -/
theorem isContraction_iff_partialMeet [C.IsCompact] (hK : C.IsClosed K) :
    IsContraction C K con ↔ ∃ γ, IsSelection C K γ ∧ IsTransitivelyRelational C K γ ∧
      con = partialMeet C K γ := by
  constructor
  · -- (→) Take the selection function and the relation of `con`.
    exact fun h ↦ ⟨_, h.isSelection_selectionOf hK,
      ⟨_, h.isTrans_preference hK, h.marksOff_preference hK⟩, (h.partialMeet_selectionOf hK).symm⟩
  · -- (←) Transitively relational partial meet contractions satisfy the postulates.
    rintro ⟨γ, hγ, hrel, rfl⟩
    exact hγ.isContraction hK hrel

/-- **Representation theorem for revision**: an operation on a belief set satisfies the basic and
the supplementary postulates for revision iff it is a transitively relational partial meet revision.
Fermé, Hansson (2011), Table 1. -/
theorem isRevision_iff_partialMeet [C.IsCompact] (hK : C.IsClosed K) {rev : L → Set L} :
    IsRevision C K rev ↔ ∃ γ, IsSelection C K γ ∧ IsTransitivelyRelational C K γ ∧
      rev = levi C (partialMeet C K γ) := by
  constructor
  · -- (→) The Harper identity gives a contraction, and the Levi identity gives `rev` back.
    intro h
    obtain ⟨γ, hγ, hrel, heq⟩ := (isContraction_iff_partialMeet hK).1 (h.harper hK)
    exact ⟨γ, hγ, hrel, by rw [← heq, levi_harper hK h.toIsBasicRevision]⟩
  · -- (←) The Levi identity turns contractions into revisions.
    rintro ⟨γ, hγ, hrel, rfl⟩
    exact (hγ.isContraction hK hrel).levi

end AGM

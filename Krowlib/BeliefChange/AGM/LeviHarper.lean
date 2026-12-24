/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.BeliefChange.AGM.Basic

/-!
# The Levi and the Harper identity

Revision and contraction are interdefinable: the Levi identity defines a revision from a
contraction, the Harper identity a contraction from a revision, and they are inverse to each other.
Gärdenfors (1988), Section 3.6.

## Main definitions

* `AGM.levi C con`: the revision `K ∗ φ = (K ÷ ∼φ) + φ`.
* `AGM.harper K rev`: the contraction `K ÷ φ = K ∩ (K ∗ ∼φ)`.

## Main results

* `AGM.IsWithdrawal.levi`, `AGM.IsContraction.levi`: the Levi identity turns contractions into
  revisions. Gärdenfors (1988), Theorems 3.2 and 3.3.
* `AGM.IsBasicRevision.harper`, `AGM.IsRevision.harper`: the Harper identity turns revisions into
  contractions. Gärdenfors (1988), Theorems 3.4 and 3.5.
* `AGM.levi_harper`, `AGM.harper_levi`: the identities are inverse to each other. Gärdenfors (1988),
  (3.31) and (3.32).

## References

* C. E. Alchourrón, P. Gärdenfors, D. Makinson, *On the logic of theory change: partial meet
  contraction and revision functions*, Journal of Symbolic Logic 50 (1985).
* P. Gärdenfors, *Knowledge in Flux: Modeling the Dynamics of Epistemic States*, MIT Press (1988).
-/

@[expose] public section

namespace AGM

open Tarskian ConsequenceSystem

variable {L : Type*} [Connectives L] (C : ConsequenceSystem L) (K : Set L)

/-- The Levi identity: `K ∗ φ = (K ÷ ∼φ) + φ`. Gärdenfors (1988), (Def ∗). -/
def levi (con : L → Set L) (φ : L) : Set L := C (insert φ (con (∼φ)))

/-- The Harper identity: `K ÷ φ = K ∩ (K ∗ ∼φ)`. Gärdenfors (1988), (Def −). -/
def harper (rev : L → Set L) (φ : L) : Set L := K ∩ rev (∼φ)

variable {C K} [C.IsClassical] {con rev : L → Set L}

/-! ### From contraction to revision -/

/-- The Levi identity turns a withdrawal function, hence also a basic contraction, into a revision
that satisfies the basic postulates. Gärdenfors (1988), Theorem 3.2. -/
theorem IsWithdrawal.levi (h : IsWithdrawal C K con) : IsBasicRevision C K (levi C con) where
  -- `K ∗ φ` is a set of consequences.
  closure _ := C.isClosed_closure _
  -- `φ` is one of the premises.
  success _ := mem_of_mem (Set.mem_insert _ _)
  -- `K ÷ ∼φ ⊆ K` by inclusion.
  inclusion _ := C.monotone (Set.insert_subset_insert (h.inclusion _))
  -- If `∼φ ∉ K`, then `K ÷ ∼φ = K` by vacuity.
  vacuity φ hφ := by rw [AGM.levi, h.vacuity _ hφ]
  consistency φ := by
    -- `K ∗ φ` is inconsistent iff `∼φ` follows from `K ÷ ∼φ`, i.e. iff `∼φ ∈ K ÷ ∼φ`.
    refine not_not.symm.trans (not_consistent_insert_iff.trans ?_)
    rw [mem_iff_of_isClosed (h.closure _)]
    -- By success this only happens for tautologies, which are in every belief set.
    exact ⟨fun hφ ↦ by_contra fun hn ↦ h.success _ hn hφ, mem_of_mem_empty (h.closure _)⟩
  extensionality φ ψ hφψ := by
    -- The negations of equivalent formulas are equivalent, so the contractions are equal.
    have hcon : con (∼φ) = con (∼ψ) := h.extensionality _ _ (singleton_eq_iff_iff_mem.2
      (mem_of_taut₁ (singleton_eq_iff_iff_mem.1 hφψ) fun v ↦ by simp; tauto))
    -- Adding equivalent formulas to the same set has the same consequences.
    obtain ⟨hφ, hψ⟩ := singleton_eq_iff.1 hφψ
    rw [AGM.levi, AGM.levi, hcon]
    refine subset_antisymm (C.closure_min (Set.insert_subset ?_ ?_) (C.isClosed_closure _))
      (C.closure_min (Set.insert_subset ?_ ?_) (C.isClosed_closure _))
    · exact mem_mono hφ (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
    · exact (Set.subset_insert _ _).trans (C.le_closure _)
    · exact mem_mono hψ (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
    · exact (Set.subset_insert _ _).trans (C.le_closure _)

/-- Under the Levi identity, conjunctive overlap implies superexpansion. Gärdenfors (1988),
Theorem 3.3(a); Alchourrón, Gärdenfors, Makinson (1985), Observation 3.1, from left to right.

Deviation: Gärdenfors states this under the assumptions of Theorem 3.2, which do not include
recovery. The proof in the 1985 paper uses recovery, and it cannot be dropped, see
`AGM.exists_isWithdrawal_not_superexpansion` in `Krowlib.BeliefChange.AGM.Withdrawal`. -/
theorem IsBasicContraction.superexpansion_levi (h : IsBasicContraction C K con)
    (h7 : Contraction.ConjunctiveOverlap con) : Revision.Superexpansion C (AGM.levi C con) := by
  intro φ ψ χ hχ
  -- Let `χ ∈ K ∗ (φ ⊓ ψ)`. Then `K ÷ ∼(φ ⊓ ψ)` contains `θ = φ ⊓ ψ ⟹ χ`.
  have h₁ : (φ ⊓ ψ ⟹ χ) ∈ con (∼(φ ⊓ ψ)) :=
    (mem_iff_of_isClosed (h.closure _)).1 (mem_insert_iff.1 hχ)
  -- `K ÷ (∼φ ⊔ ψ)` contains `θ` as well: `θ ∈ K`, so by recovery `θ` follows from `K ÷ (∼φ ⊔ ψ)`
  -- and `∼φ ⊔ ψ`; but `θ` is also implied by the negation of `∼φ ⊔ ψ`.
  have h₂ : (φ ⊓ ψ ⟹ χ) ∈ con (∼φ ⊔ ψ) :=
    (mem_iff_of_isClosed (h.closure _)).1 (mem_of_taut₁
      (mem_insert_iff.1 (h.recovery (∼φ ⊔ ψ) (h.inclusion _ h₁))) fun v ↦ by simp; tauto)
  -- The conjunction of `∼(φ ⊓ ψ)` and `∼φ ⊔ ψ` is equivalent to `∼φ`, so by conjunctive overlap
  -- `θ ∈ K ÷ ∼φ`.
  have h₃ : (φ ⊓ ψ ⟹ χ) ∈ con (∼φ) := by
    rw [← h.extensionality (∼(φ ⊓ ψ) ⊓ (∼φ ⊔ ψ)) (∼φ)
      (singleton_eq_of_taut fun v ↦ by simp; tauto)]
    exact h7 _ _ ⟨h₁, h₂⟩
  -- Hence `χ` follows from `K ÷ ∼φ`, `φ` and `ψ`.
  refine mem_insert_iff.2 ?_
  have h₄ : (φ ⊓ ψ ⟹ χ) ∈ AGM.levi C con φ := mem_of_mem (Set.mem_insert_of_mem _ h₃)
  have h₅ : φ ∈ AGM.levi C con φ := mem_of_mem (Set.mem_insert _ _)
  exact mem_of_taut₂ (mem_of_mem h₄) (mem_of_mem h₅) fun v ↦ by simp

/-- Under the Levi identity, conjunctive inclusion implies subexpansion. Gärdenfors (1988),
Theorem 3.3(b); Alchourrón, Gärdenfors, Makinson (1985), Observation 3.2, from left to right. -/
theorem IsWithdrawal.subexpansion_levi (h : IsWithdrawal C K con)
    (h8 : Contraction.ConjunctiveInclusion con) : Revision.Subexpansion C (AGM.levi C con) := by
  intro φ ψ hψ
  -- `∼φ` is equivalent to `∼(φ ⊓ ψ) ⊓ ∼φ`.
  have heq : con (∼φ) = con (∼(φ ⊓ ψ) ⊓ ∼φ) :=
    h.extensionality _ _ (singleton_eq_of_taut fun v ↦ by simp; tauto)
  -- Since `∼ψ ∉ K ∗ φ`, the formula `∼(φ ⊓ ψ)` is not in `K ÷ ∼φ`.
  have hnot : ∼(φ ⊓ ψ) ∉ con (∼φ) := fun hmem ↦ hψ (mem_of_taut₂
    (mem_of_mem (Set.mem_insert _ _)) (mem_of_mem (Set.mem_insert_of_mem _ hmem))
    fun v ↦ by simp; tauto)
  -- So `K ÷ ∼φ ⊆ K ÷ ∼(φ ⊓ ψ)` by conjunctive inclusion.
  have hsub : con (∼φ) ⊆ con (∼(φ ⊓ ψ)) := by
    rw [heq] at hnot ⊢
    exact h8 _ _ hnot
  -- `K ÷ ∼(φ ⊓ ψ)` and `φ ⊓ ψ` together imply all of `K ÷ ∼φ`, `φ` and `ψ`.
  have hand : (φ ⊓ ψ) ∈ AGM.levi C con (φ ⊓ ψ) := mem_of_mem (Set.mem_insert _ _)
  refine C.closure_min (Set.insert_subset ?_ (C.closure_min (Set.insert_subset ?_ ?_)
    (C.isClosed_closure _))) (C.isClosed_closure _)
  · exact mem_of_taut₁ hand fun v ↦ by simp
  · exact mem_of_taut₁ hand fun v ↦ by simp; tauto
  · exact hsub.trans ((Set.subset_insert _ _).trans (C.le_closure _))

/-- The Levi identity turns contractions into revisions, with all postulates. Gärdenfors (1988),
Theorems 3.2 and 3.3. -/
theorem IsContraction.levi (h : IsContraction C K con) : IsRevision C K (levi C con) where
  toIsBasicRevision := h.toIsWithdrawal.levi
  superexpansion := h.superexpansion_levi h.conjunctiveOverlap
  subexpansion := h.subexpansion_levi h.conjunctiveInclusion

/-! ### From revision to contraction -/

/-- The Harper identity turns a basic revision into a basic contraction. Gärdenfors (1988),
Theorem 3.4. -/
theorem IsBasicRevision.harper (hK : C.IsClosed K) (h : IsBasicRevision C K rev) :
    IsBasicContraction C K (harper K rev) where
  -- The intersection of two belief sets is a belief set.
  closure φ := by
    refine ClosureOperator.isClosed_iff_closure_le.2 fun ψ hψ ↦ ⟨?_, ?_⟩
    · exact (mem_iff_of_isClosed hK).1 (mem_mono hψ Set.inter_subset_left)
    · exact (mem_iff_of_isClosed (h.closure _)).1 (mem_mono hψ Set.inter_subset_right)
  -- `K ÷ φ` is a part of `K` by definition.
  inclusion _ := Set.inter_subset_left
  vacuity φ hφ := by
    -- If `φ ∉ K`, then `∼∼φ ∉ K`, so by vacuity `K ∗ ∼φ` contains `K + ∼φ` and hence `K`.
    have hnot : ∼∼φ ∉ K := fun hmem ↦ hφ
      ((mem_iff_of_isClosed hK).1 (mem_of_taut₁ (mem_of_mem hmem) fun v ↦ by simp))
    exact Set.inter_eq_left.2
      (((Set.subset_insert _ _).trans (C.le_closure _)).trans (h.vacuity _ hnot))
  success φ hφ hmem := by
    -- `K ∗ ∼φ` contains `∼φ`. If it also contained `φ`, it would be inconsistent.
    have hbot : rev (∼φ) = Set.univ := by
      rw [← (h.closure (∼φ)).closure_eq]
      exact not_not.1 (not_consistent_iff.2 (mem_of_taut₂ (mem_of_mem hmem.2)
        (mem_of_mem (h.success _)) fun v ↦ by simp))
    -- By the consistency postulate `∼∼φ`, and so `φ`, would be a tautology.
    exact hφ (mem_of_taut₁ ((h.consistency _).1 hbot) fun v ↦ by simp)
  extensionality φ ψ hφψ := by
    -- The negations of equivalent formulas are equivalent, so the revisions are equal.
    have hrev : rev (∼φ) = rev (∼ψ) := h.extensionality _ _ (singleton_eq_iff_iff_mem.2
      (mem_of_taut₁ (singleton_eq_iff_iff_mem.1 hφψ) fun v ↦ by simp; tauto))
    rw [AGM.harper, AGM.harper, hrev]
  recovery φ χ hχ := by
    -- For `χ ∈ K`, the formula `φ ⟹ χ` is in `K`, and in `K ∗ ∼φ`, since this contains `∼φ`.
    refine mem_insert_iff.2 (mem_of_mem ⟨?_, ?_⟩)
    · exact (mem_iff_of_isClosed hK).1 (mem_of_taut₁ (mem_of_mem hχ) fun v ↦ by simp; tauto)
    · exact (mem_iff_of_isClosed (h.closure _)).1
        (mem_of_taut₁ (mem_of_mem (h.success _)) fun v ↦ by simp; tauto)

/-- Under the Harper identity, superexpansion implies conjunctive overlap. Gärdenfors (1988),
Theorem 3.5(a). -/
theorem IsBasicRevision.conjunctiveOverlap_harper (h : IsBasicRevision C K rev)
    (h7 : Revision.Superexpansion C rev) :
    Contraction.ConjunctiveOverlap (AGM.harper K rev) := by
  rintro φ ψ χ ⟨⟨hK, hφ⟩, -, hψ⟩
  refine ⟨hK, (mem_iff_of_isClosed (h.closure _)).1 ?_⟩
  -- `∼φ` is equivalent to `∼(φ ⊓ ψ) ⊓ ∼φ`, so by superexpansion `K ∗ ∼(φ ⊓ ψ)` contains
  -- `∼φ ⟹ χ`; and the same holds for `ψ`.
  have h₁ : (∼φ ⟹ χ) ∈ C (rev (∼(φ ⊓ ψ))) := mem_insert_iff.1 (h7 _ _ (by
    rwa [h.extensionality (∼(φ ⊓ ψ) ⊓ ∼φ) (∼φ) (singleton_eq_of_taut fun v ↦ by simp; tauto)]))
  have h₂ : (∼ψ ⟹ χ) ∈ C (rev (∼(φ ⊓ ψ))) := mem_insert_iff.1 (h7 _ _ (by
    rwa [h.extensionality (∼(φ ⊓ ψ) ⊓ ∼ψ) (∼ψ) (singleton_eq_of_taut fun v ↦ by simp; tauto)]))
  -- It also contains `∼(φ ⊓ ψ)`, so it contains `χ`.
  exact mem_of_taut₂ (mem_of_taut₂ h₁ h₂ (χ := (∼φ ⟹ χ) ⊓ (∼ψ ⟹ χ)) fun v ↦ by simp; tauto)
    (mem_of_mem (h.success _)) fun v ↦ by simp; tauto

/-- Under the Harper identity, subexpansion implies conjunctive inclusion. Gärdenfors (1988),
Theorem 3.5(b). -/
theorem IsBasicRevision.conjunctiveInclusion_harper (hK : C.IsClosed K)
    (h : IsBasicRevision C K rev) (h8 : Revision.Subexpansion C rev) :
    Contraction.ConjunctiveInclusion (AGM.harper K rev) := by
  intro φ ψ hφ
  by_cases hφK : φ ∈ K
  · -- If `φ ∈ K`, then `φ`, and so `∼∼φ`, is not in `K ∗ ∼(φ ⊓ ψ)`.
    have hnot : ∼∼φ ∉ rev (∼(φ ⊓ ψ)) := fun hmem ↦ hφ ⟨hφK,
      (mem_iff_of_isClosed (h.closure _)).1 (mem_of_taut₁ (mem_of_mem hmem) fun v ↦ by simp)⟩
    -- By subexpansion `K ∗ ∼(φ ⊓ ψ)` is contained in `K ∗ (∼(φ ⊓ ψ) ⊓ ∼φ)`, which is `K ∗ ∼φ`.
    rintro χ ⟨hχK, hχ⟩
    refine ⟨hχK, ?_⟩
    rw [← h.extensionality (∼(φ ⊓ ψ) ⊓ ∼φ) (∼φ) (singleton_eq_of_taut fun v ↦ by simp; tauto)]
    exact h8 _ _ hnot (mem_of_mem (Set.mem_insert_of_mem _ hχ))
  · -- If `φ ∉ K`, then `K ÷ φ = K` by vacuity.
    rw [(h.harper hK).vacuity φ hφK]
    exact Set.inter_subset_left

/-- The Harper identity turns revisions into contractions, with all postulates. Gärdenfors (1988),
Theorems 3.4 and 3.5. -/
theorem IsRevision.harper (hK : C.IsClosed K) (h : IsRevision C K rev) :
    IsContraction C K (harper K rev) where
  toIsBasicContraction := h.toIsBasicRevision.harper hK
  conjunctiveOverlap := h.conjunctiveOverlap_harper h.superexpansion
  conjunctiveInclusion := h.conjunctiveInclusion_harper hK h.subexpansion

/-! ### The identities are inverse to each other -/

/-- Defining a contraction from a revision, and a revision from that contraction, gives back the
revision. Gärdenfors (1988), (3.31). -/
theorem levi_harper (hK : C.IsClosed K) (h : IsBasicRevision C K rev) :
    levi C (harper K rev) = rev := by
  funext φ
  -- `∼∼φ` is equivalent to `φ`, so the claim is `(K ∩ (K ∗ φ)) + φ = K ∗ φ`.
  rw [levi, harper, h.extensionality (∼∼φ) φ (singleton_eq_of_taut fun v ↦ by simp)]
  refine subset_antisymm ?_ fun χ hχ ↦ mem_insert_iff.2 (mem_of_mem (Set.mem_inter ?_ ?_))
  · -- "⊆": `K ∗ φ` is a belief set that contains `φ`.
    exact C.closure_min (Set.insert_subset (h.success φ) Set.inter_subset_right) (h.closure φ)
  · -- "⊇": let `χ ∈ K ∗ φ`. Then `φ ⟹ χ` is in `K`, since `K ∗ φ ⊆ K + φ`.
    exact (mem_iff_of_isClosed hK).1 (mem_insert_iff.1 (h.inclusion φ hχ))
  · -- It is also in `K ∗ φ`, since this contains `χ`.
    exact (mem_iff_of_isClosed (h.closure φ)).1
      (mem_of_taut₁ (mem_of_mem hχ) fun v ↦ by simp; tauto)

/-- Defining a revision from a contraction, and a contraction from that revision, gives back the
contraction. Here recovery is essential. Gärdenfors (1988), (3.32). -/
theorem harper_levi (h : IsBasicContraction C K con) : harper K (levi C con) = con := by
  funext φ
  -- `∼∼φ` is equivalent to `φ`, so the claim is `K ∩ ((K ÷ φ) + ∼φ) = K ÷ φ`.
  rw [harper, levi, h.extensionality (∼∼φ) φ (singleton_eq_of_taut fun v ↦ by simp)]
  refine subset_antisymm ?_ fun χ hχ ↦
    ⟨h.inclusion φ hχ, mem_of_mem (Set.mem_insert_of_mem _ hχ)⟩
  -- "⊆": let `χ ∈ K` follow from `K ÷ φ` and `∼φ`. By recovery it also follows from `K ÷ φ` and
  -- `φ`. So it follows from `K ÷ φ`, by cases.
  rintro χ ⟨hχK, hχ⟩
  exact (mem_iff_of_isClosed (h.closure φ)).1
    (mem_of_insert_of_insert_not (h.recovery φ hχK) hχ)

end AGM

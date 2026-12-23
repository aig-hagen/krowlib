/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import Krowlib.InconsistencyManagement.Measurement.Postulates.Consistency
public import Krowlib.InconsistencyManagement.Measurement.Postulates.Dominance
public import Krowlib.InconsistencyManagement.Measurement.Postulates.FreeFormulaIndependence
public import Krowlib.InconsistencyManagement.Measurement.Postulates.MINormalization
public import Krowlib.InconsistencyManagement.Measurement.Postulates.Penalty

/-!
# The MC-inconsistency measure

## Main definitions

* `Inconsistency.Measure.mc Con` (`I_mc` in the literature): the number of maximal consistent
  subsets plus the number of self-contradictory formulas, minus `1`. Thimm (2018), Definition 8.

## Main results

* `Inconsistency.Measure.mc_eq_card`: for computing the value of concrete knowledge bases.
* The MC-inconsistency measure satisfies consistency, monotony and free-formula independence, but
  not normalization, penalty, super-additivity, MI-separability, MI-normalization, dominance and
  weak dominance. Thimm (2018), Table 2, except for weak dominance.

## Implementation notes

* The value is computed in `ℕ∞`, where `0 - 1 = 0`. If `∅` is consistent, as in propositional logic,
  every knowledge base has a maximal consistent subset, and `1` is subtracted from a positive
  number.
* That the measure violates a postulate is shown for propositional logic with two atoms.

## References

* P. Besnard, *Basic postulates for inconsistency measures*, Transactions on Large-Scale Data- and
  Knowledge-Centered Systems 34 (2017).
* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

open scoped ENNReal

namespace Inconsistency.Measure

variable {α : Type*} (Con : Set α → Prop) {K K' : Finset α}

/-- The MC-inconsistency measure `I_mc`: `|MC(K)| + |SC(K)| - 1`, for the maximal consistent subsets
`MC(K)` and the self-contradictory formulas `SC(K)`. Thimm (2018), Definition 8. -/
noncomputable def mc : Measure α := fun K ↦
  (((maxConsistent Con K).encard + (selfContradictory Con K).encard - 1 : ℕ∞) : ℝ≥0∞)

variable {Con}

/-- The value of `mc` in terms of the cardinalities of computable finite sets, so that it can be
determined with `decide`. -/
theorem mc_eq_card [DecidableEq α] [∀ H : Finset α, Decidable (Con H)] :
    mc Con K = ((K.powerset.filter (· ∈ maxConsistent Con K)).card +
      (K.filter fun φ ↦ ¬Con ({φ} : Finset α)).card - 1 : ℕ) := by
  -- The first finite set contains exactly the maximal consistent subsets, which are subsets of `K`.
  have hMC : maxConsistent Con K = (K.powerset.filter (· ∈ maxConsistent Con K) : Set _) := by
    ext M
    simpa using fun hM : M ∈ maxConsistent Con K ↦ (mem_maxConsistent.1 hM).prop.1
  -- The second one contains exactly the self-contradictory formulas.
  have hSC : selfContradictory Con K = (K.filter fun φ ↦ ¬Con ({φ} : Finset α) : Set α) := by
    ext φ
    simp [selfContradictory]
  have hMC' := congrArg Set.encard hMC
  have hSC' := congrArg Set.encard hSC
  rw [Set.encard_coe_eq_coe_finsetCard] at hMC' hSC'
  rw [mc, hMC', hSC', ← ENat.toENNReal_coe]
  norm_cast

/-- In a monotonic logic, a larger knowledge base has at least as many maximal consistent subsets.
Used for monotony. -/
theorem encard_maxConsistent_mono (hanti : Antitone Con) (h : K ⊆ K') :
    (maxConsistent Con K).encard ≤ (maxConsistent Con K').encard := by
  -- Extend every maximal consistent subset `M` of `K` to one of `K'`, called `f M`.
  have hex : ∀ M ∈ maxConsistent Con K, ∃ N ∈ maxConsistent Con K', M ⊆ N := fun M hM ↦
    exists_maxConsistent_superset ((mem_maxConsistent.1 hM).prop.1.trans h)
      (mem_maxConsistent.1 hM).prop.2
  choose! f hf hMf using hex
  refine Set.encard_le_encard_of_injOn hf fun M hM N hN hMN ↦ ?_
  classical
  -- `M` is the part of `f M` in `K`, since that part is consistent and `M` is maximal. So `M` is
  -- determined by `f M`.
  have hpart : ∀ M ∈ maxConsistent Con K, f M ∩ K = M := fun M hM ↦ by
    have hcon : Con (f M ∩ K : Finset α) :=
      hanti (Finset.coe_subset.2 Finset.inter_subset_left) (mem_maxConsistent.1 (hf M hM)).prop.2
    exact subset_antisymm ((mem_maxConsistent.1 hM).2 ⟨Finset.inter_subset_right, hcon⟩
      (Finset.subset_inter (hMf M hM) (mem_maxConsistent.1 hM).prop.1))
      (Finset.subset_inter (hMf M hM) (mem_maxConsistent.1 hM).prop.1)
  rw [← hpart M hM, ← hpart N hN, hMN]

/-- In a monotonic logic, removing a free formula does not decrease the number of maximal consistent
subsets. Used for free-formula independence. -/
theorem encard_maxConsistent_le_erase [DecidableEq α] (hanti : Antitone Con) {φ : α}
    (hφ : φ ∈ free Con K) :
    (maxConsistent Con K).encard ≤ (maxConsistent Con (K.erase φ)).encard := by
  -- A free formula is in every maximal consistent subset.
  have hall : ∀ M ∈ maxConsistent Con K, φ ∈ M := fun M hM ↦ by
    rw [free_eq hanti] at hφ
    exact Set.mem_iInter₂.1 hφ.2 M hM
  -- Map every maximal consistent subset `M` of `K` to `M \ {φ}`.
  refine Set.encard_le_encard_of_injOn (f := fun M ↦ M.erase φ) (fun M hM ↦ ?_)
    fun M hM N hN hMN ↦ ?_
  · -- `M \ {φ}` is a maximal consistent subset of `K \ {φ}`: it is consistent as a subset of `M`.
    have hM' := mem_maxConsistent.1 hM
    refine mem_maxConsistent.2 ⟨⟨Finset.erase_subset_erase φ hM'.prop.1,
      hanti (Finset.coe_subset.2 (Finset.erase_subset φ M)) hM'.prop.2⟩, fun H hH hMH ↦ ?_⟩
    -- Let `H` be a consistent superset in `K \ {φ}`. It extends to a maximal consistent subset `N`
    -- of `K`.
    obtain ⟨N, hN, hHN⟩ :=
      exists_maxConsistent_superset (hH.1.trans (Finset.erase_subset φ K)) hH.2
    -- `N` contains `φ`, so it contains `M`, and both are equal by maximality of `M`.
    have hMN : M ⊆ N := fun ψ hψ ↦ by
      by_cases h : ψ = φ
      · exact h ▸ hall N hN
      · exact hHN (hMH (Finset.mem_erase.2 ⟨h, hψ⟩))
    have hNM : N ⊆ M := hM'.2 (mem_maxConsistent.1 hN).prop hMN
    -- So `H`, which does not contain `φ`, is a subset of `M \ {φ}`.
    exact fun ψ hψ ↦ Finset.mem_erase.2 ⟨(Finset.mem_erase.1 (hH.1 hψ)).1, hNM (hHN hψ)⟩
  · -- `M` is determined by `M \ {φ}`, since it contains `φ`.
    rw [← Finset.insert_erase (hall M hM), ← Finset.insert_erase (hall N hN)]
    exact congrArg (insert φ) hMN

/-! ### Satisfied postulates -/

/-- In a monotonic logic, the MC-inconsistency measure satisfies consistency, provided that `∅` is
consistent, as in propositional logic. Thimm (2018), Table 2. -/
theorem mc_consistency (hanti : Antitone Con) (hempty : Con ∅) : (mc Con).Consistency Con := by
  intro K
  rw [mc, ENat.toENNReal_eq_zero, tsub_eq_zero_iff_le]
  constructor
  · intro hle
    -- There is a maximal consistent subset `M`, since `∅` is consistent.
    obtain ⟨M, hM, -⟩ := exists_maxConsistent_superset (Con := Con) (K := K)
      (Finset.empty_subset K) (by simpa using hempty)
    have hone : 1 ≤ (maxConsistent Con K).encard := Set.one_le_encard_iff_nonempty.2 ⟨M, hM⟩
    -- So `M` is the only one, and there are no self-contradictory formulas.
    have huniq := Set.encard_le_one_iff.1 (le_self_add.trans hle)
    have hSC : selfContradictory Con K = ∅ := by
      by_contra hne
      have hone' := Set.one_le_encard_iff_nonempty.2 (Set.ne_empty_iff_nonempty.1 hne)
      exact absurd ((add_le_add hone hone').trans hle) (by norm_num)
    -- Every formula `φ` of `K` is in `M`: `{φ}` is consistent, so it extends to a maximal
    -- consistent subset, which is `M`.
    have hKM : K ⊆ M := fun φ hφ ↦ by
      have hcon : Con ({φ} : Finset α) := by
        by_contra h
        exact Set.eq_empty_iff_forall_notMem.1 hSC φ ⟨hφ, by simpa using h⟩
      obtain ⟨N, hN, hφN⟩ := exists_maxConsistent_superset (Finset.singleton_subset_iff.2 hφ) hcon
      exact huniq N M hN hM ▸ hφN (Finset.mem_singleton_self φ)
    -- So `K = M` is consistent.
    exact hanti (Finset.coe_subset.2 hKM) (mem_maxConsistent.1 hM).prop.2
  · intro hK
    -- If `K` is consistent, it is its only maximal consistent subset.
    have hMC : maxConsistent Con K = {K} := by
      ext M
      refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
      · exact subset_antisymm (mem_maxConsistent.1 hM).prop.1
          ((mem_maxConsistent.1 hM).2 ⟨subset_rfl, hK⟩ (mem_maxConsistent.1 hM).prop.1)
      · obtain rfl : M = K := hM
        exact mem_maxConsistent.2 ⟨⟨subset_rfl, hK⟩, fun _ hH _ ↦ hH.1⟩
    -- It has no self-contradictory formulas, since the logic is monotonic.
    have hSC : selfContradictory Con K = ∅ := Set.eq_empty_iff_forall_notMem.2 fun φ hφ ↦
      hφ.2 (hanti (Set.singleton_subset_iff.2 (Finset.mem_coe.2 hφ.1)) hK)
    simp [hMC, hSC]

/-- In a monotonic logic, the MC-inconsistency measure satisfies monotony. Thimm (2018), Table 2. -/
theorem mc_monotony (hanti : Antitone Con) : (mc Con).Monotony := fun _ _ hKK' ↦
  -- A larger knowledge base has at least as many maximal consistent subsets and self-contradictory
  -- formulas.
  have hSC : selfContradictory Con _ ⊆ selfContradictory Con _ := fun _ hφ ↦ ⟨hKK' hφ.1, hφ.2⟩
  ENat.toENNReal_le.2 (tsub_le_tsub_right
    (add_le_add (encard_maxConsistent_mono hanti hKK') (Set.encard_le_encard hSC)) 1)

/-- In a monotonic logic, the MC-inconsistency measure satisfies free-formula independence, provided
that `∅` is consistent, as in propositional logic. Thimm (2018), Table 2. -/
theorem mc_freeFormulaIndependence [DecidableEq α] (hanti : Antitone Con) (hempty : Con ∅) :
    (mc Con).FreeFormulaIndependence Con := by
  intro K φ hφ
  -- By monotony, only one inequality is left to show.
  refine le_antisymm ?_ (mc_monotony hanti (Finset.erase_subset φ K))
  -- The free formula `φ` is not self-contradictory: otherwise `{φ}` would be minimal inconsistent.
  have hcon : Con {φ} := by
    by_contra h
    refine (mem_free.1 hφ).2 {φ} (mem_minInconsistent.2 ⟨⟨Finset.singleton_subset_iff.2
      (mem_free.1 hφ).1, by simpa using h⟩, fun H hH hHφ ↦ ?_⟩) (Finset.mem_singleton_self φ)
    -- A subset of `{φ}` is `{φ}` or `∅`, and `∅` is consistent.
    rcases Finset.subset_singleton_iff.1 hHφ with rfl | rfl
    · exact absurd (by simpa using hempty) hH.2
    · exact subset_rfl
  -- So `K \ {φ}` has the same self-contradictory formulas, and at least as many maximal consistent
  -- subsets.
  refine ENat.toENNReal_le.2 (tsub_le_tsub_right (add_le_add
    (encard_maxConsistent_le_erase hanti hφ) (Set.encard_le_encard fun ψ hψ ↦ ?_)) 1)
  exact ⟨Finset.mem_erase.2 ⟨fun h ↦ hψ.2 (h ▸ hcon), hψ.1⟩, hψ.2⟩

/-! ### Violated postulates -/

/-- The MC-inconsistency measure does not satisfy normalization. Thimm (2018), Table 2.

The knowledge base `{a, ¬a, b, ¬b}` has 4 maximal consistent subsets, so it has the value `3`. -/
theorem mc_not_normalization : ¬(mc (PL.Satisfiable (U := Fin 2))).Normalization := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0), atom 1, ∼(atom 1)}
  -- Compute the value.
  have hK : (K.powerset.filter (· ∈ maxConsistent Satisfiable K)).card +
      (K.filter fun φ ↦ ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 2)))).card - 1 = 3 := by
    decide +kernel
  have hle := h K
  rw [mc_eq_card, hK] at hle
  -- But `3 ≤ 1` is false.
  norm_num at hle

/-- The MC-inconsistency measure does not satisfy penalty. Thimm (2018), Table 2.

The knowledge base `{a, a ∧ a, ¬a}` has the value `1`, and still has it if `a` is removed. -/
theorem mc_not_penalty :
    ¬(mc PL.Satisfiable).Penalty (PL.Satisfiable (U := Fin 2)) := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 2)) := {atom 0, atom 0 ⊓ atom 0, ∼(atom 0)}
  -- `a` is in the minimal inconsistent subset `{a, ¬a}`, so it is not free.
  have hM : {atom 0, ∼(atom 0)} ∈ minInconsistent Satisfiable K := by decide +kernel
  have hfree : atom 0 ∉ free Satisfiable K := fun ha ↦ (mem_free.1 ha).2 _ hM (by decide)
  -- Compute both values.
  have hK : (K.powerset.filter (· ∈ maxConsistent Satisfiable K)).card +
      (K.filter fun φ ↦ ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 2)))).card - 1 = 1 := by
    decide +kernel
  have hKa : ((K.erase (atom 0)).powerset.filter
      (· ∈ maxConsistent Satisfiable (K.erase (atom 0)))).card + ((K.erase (atom 0)).filter
      fun φ ↦ ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 2)))).card - 1 = 1 := by
    decide +kernel
  have hlt := h K (atom 0) (by decide) hfree
  rw [mc_eq_card, mc_eq_card, hK, hKa] at hlt
  exact lt_irrefl _ hlt

/-- The MC-inconsistency measure does not satisfy super-additivity. Thimm (2018), Table 2.

The knowledge bases `{a, ¬a}` and `{a ∧ a, ¬a ∧ ¬a}` have the value `1`, and so has their union: its
maximal consistent subsets are `{a, a ∧ a}` and `{¬a, ¬a ∧ ¬a}`. -/
theorem mc_not_superAdditivity : ¬(mc (PL.Satisfiable (U := Fin 2))).SuperAdditivity := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0)}
  let K' : Finset (Formula (Fin 2)) := {atom 0 ⊓ atom 0, ∼(atom 0) ⊓ ∼(atom 0)}
  -- Compute the three values.
  have hK : (K.powerset.filter (· ∈ maxConsistent Satisfiable K)).card +
      (K.filter fun φ ↦ ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 2)))).card - 1 = 1 := by
    decide +kernel
  have hK' : (K'.powerset.filter (· ∈ maxConsistent Satisfiable K')).card +
      (K'.filter fun φ ↦ ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 2)))).card - 1 = 1 := by
    decide +kernel
  have hKK' : ((K ∪ K').powerset.filter (· ∈ maxConsistent Satisfiable (K ∪ K'))).card +
      ((K ∪ K').filter fun φ ↦
        ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 2)))).card - 1 = 1 := by
    decide +kernel
  have hle := h K K' (by decide)
  rw [mc_eq_card, mc_eq_card, mc_eq_card, hK, hK', hKK'] at hle
  -- But `1 + 1 ≤ 1` is false.
  norm_num at hle

/-- The MC-inconsistency measure does not satisfy MI-separability. Thimm (2018), Table 2.

The knowledge bases `{a, ¬a}` and `{b, ¬b}` have the value `1`, and their union has the value
`3`. -/
theorem mc_not_miSeparability :
    ¬(mc PL.Satisfiable).MISeparability (PL.Satisfiable (U := Fin 2)) := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0)}
  let K' : Finset (Formula (Fin 2)) := {atom 1, ∼(atom 1)}
  -- Compute the three values.
  have hK : (K.powerset.filter (· ∈ maxConsistent Satisfiable K)).card +
      (K.filter fun φ ↦ ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 2)))).card - 1 = 1 := by
    decide +kernel
  have hK' : (K'.powerset.filter (· ∈ maxConsistent Satisfiable K')).card +
      (K'.filter fun φ ↦ ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 2)))).card - 1 = 1 := by
    decide +kernel
  have hKK' : ((K ∪ K').powerset.filter (· ∈ maxConsistent Satisfiable (K ∪ K'))).card +
      ((K ∪ K').filter fun φ ↦
        ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 2)))).card - 1 = 3 := by
    decide +kernel
  -- The minimal inconsistent subsets `{a, ¬a}` and `{b, ¬b}` are divided between the parts.
  have heq := h.eq_add (K := K) (K' := K') (by decide +kernel) (by decide +kernel)
  rw [mc_eq_card, mc_eq_card, mc_eq_card, hK, hK', hKK'] at heq
  -- But `3 = 1 + 1` is false.
  norm_num at heq

/-- The MC-inconsistency measure does not satisfy MI-normalization. Thimm (2018), Table 2.

The minimal inconsistent set `{a, a ⇒ b, ¬b}` has 3 maximal consistent subsets, so it has the value
`2`. -/
theorem mc_not_miNormalization :
    ¬(mc PL.Satisfiable).MINormalization (PL.Satisfiable (U := Fin 2)) := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 2)) := {atom 0, atom 0 ⟹ atom 1, ∼(atom 1)}
  -- Compute the value.
  have hK : (K.powerset.filter (· ∈ maxConsistent Satisfiable K)).card +
      (K.filter fun φ ↦ ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 2)))).card - 1 = 2 := by
    decide +kernel
  have heq := h K K (by decide +kernel)
  rw [mc_eq_card, hK] at heq
  -- But `2 = 1` is false.
  norm_num at heq

/-- The MC-inconsistency measure does not satisfy weak dominance.
Besnard (2017), Example 2, who attributes the example to Mu, Liu, Jin, Bell (2011).

For `K = {a, a ∧ c, ¬b}`, adding `a ∧ c ∧ (¬a ∨ b)` gives the value `1`, but adding its consequence
`¬a ∨ b` gives the value `2`. -/
theorem mc_not_weakDominance :
    ¬(mc PL.Satisfiable).WeakDominance (PL.Satisfiable (U := Fin 3)) PL.Entails := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 3)) := {atom 0, atom 0 ⊓ atom 2, ∼(atom 1)}
  let φ : Formula (Fin 3) := atom 0 ⊓ atom 2 ⊓ (∼(atom 0) ⊔ atom 1)
  let ψ : Formula (Fin 3) := ∼(atom 0) ⊔ atom 1
  -- Compute both values.
  have hφ : ((insert φ K).powerset.filter (· ∈ maxConsistent Satisfiable (insert φ K))).card +
      ((insert φ K).filter fun χ ↦
        ¬Satisfiable (({χ} : Finset _) : Set (Formula (Fin 3)))).card - 1 = 1 := by
    decide +kernel
  have hψ : ((insert ψ K).powerset.filter (· ∈ maxConsistent Satisfiable (insert ψ K))).card +
      ((insert ψ K).filter fun χ ↦
        ¬Satisfiable (({χ} : Finset _) : Set (Formula (Fin 3)))).card - 1 = 2 := by
    decide +kernel
  -- `¬a ∨ b` is a consequence of the added formula.
  have hle := h K φ (by decide) ψ (by decide +kernel) fun J hJ ↦ (hJ _ rfl).2
  rw [mc_eq_card, mc_eq_card, hφ, hψ] at hle
  -- But `2 ≤ 1` is false.
  norm_num at hle

/-- The MC-inconsistency measure does not satisfy dominance. Thimm (2018), Table 2. -/
theorem mc_not_dominance :
    ¬(mc PL.Satisfiable).Dominance (PL.Satisfiable (U := Fin 3)) PL.Entails :=
  -- Dominance implies weak dominance.
  fun h ↦ mc_not_weakDominance h.weakDominance

end Inconsistency.Measure

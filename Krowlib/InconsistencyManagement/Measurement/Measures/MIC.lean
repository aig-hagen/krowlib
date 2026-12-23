/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Mathlib.Basic.ENNReal.BigOperators
public import Krowlib.InconsistencyManagement.Measurement.Postulates.Consistency
public import Krowlib.InconsistencyManagement.Measurement.Postulates.Dominance
public import Krowlib.InconsistencyManagement.Measurement.Postulates.FreeFormulaIndependence
public import Krowlib.InconsistencyManagement.Measurement.Postulates.MINormalization
public import Krowlib.InconsistencyManagement.Measurement.Postulates.Penalty

/-!
# The MIᶜ-inconsistency measure

## Main definitions

* `Inconsistency.Measure.miC Con` (`I_MIᶜ` in the literature): the sum of `1 / |M|` over all minimal
  inconsistent subsets `M`. Thimm (2018), Definition 5.

## Main results

* `Inconsistency.Measure.miC_eq_sum`: for computing the value of concrete knowledge bases.
* The MIᶜ-inconsistency measure satisfies consistency, monotony, free-formula independence, penalty,
  super-additivity and MI-separability, but not normalization, MI-normalization,
  dominance and weak dominance. Thimm (2018), Table 2, except for weak dominance.

## Implementation notes

* If `∅` is inconsistent, which is not possible in propositional logic, then `∅` is the only minimal
  inconsistent subset, and the value is `1 / 0 = ∞`.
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

variable {α : Type*} (Con : Set α → Prop) {K : Finset α}

/-- The MIᶜ-inconsistency measure `I_MIᶜ`: the sum of `1 / |M|` over all minimal inconsistent
subsets `M` of `K`. Thimm (2018), Definition 5. -/
noncomputable def miC : Measure α := fun K ↦
  ∑ M ∈ (finite_minInconsistent (Con := Con) (K := K)).toFinset, 1 / (M.card : ℝ≥0∞)

variable {Con}

/-- The value of `miC` as a sum over a computable finite set, so that it can be determined with
`decide`. -/
theorem miC_eq_sum [DecidableEq α] [∀ H : Finset α, Decidable (Con H)] :
    miC Con K = ∑ M ∈ K.powerset.filter (· ∈ minInconsistent Con K), 1 / (M.card : ℝ≥0∞) := by
  -- The finite set contains exactly the minimal inconsistent subsets.
  have h : (finite_minInconsistent (Con := Con) (K := K)).toFinset =
      K.powerset.filter (· ∈ minInconsistent Con K) :=
    Finset.coe_injective (by rw [Set.Finite.coe_toFinset, coe_filter_minInconsistent])
  rw [miC, h]

/-! ### Satisfied postulates -/

/-- In a monotonic logic, the MIᶜ-inconsistency measure satisfies consistency.
Thimm (2018), Table 2. -/
theorem miC_consistency (hanti : Antitone Con) : (miC Con).Consistency Con := by
  intro K
  -- `K` is inconsistent iff it has a minimal inconsistent subset.
  rw [← not_iff_not, not_consistent_iff_minInconsistent_nonempty hanti]
  -- All summands `1 / |M|` are positive, so the sum is `0` iff there is no summand.
  simp [miC, Finset.sum_eq_zero_iff, Set.Nonempty]

/-- The MIᶜ-inconsistency measure satisfies monotony. Thimm (2018), Table 2. -/
theorem miC_monotony : (miC Con).Monotony := fun _ _ hKK' ↦
  -- A larger knowledge base has more minimal inconsistent subsets, so there are more summands.
  Finset.sum_le_sum_of_subset (Set.Finite.toFinset_subset_toFinset.2 (minInconsistent_mono hKK'))

/-- The MIᶜ-inconsistency measure satisfies free-formula independence. Thimm (2018), Table 2. -/
theorem miC_freeFormulaIndependence [DecidableEq α] : (miC Con).FreeFormulaIndependence Con := by
  intro K φ hφ
  -- Removing a free formula does not change the minimal inconsistent subsets.
  simp only [miC, minInconsistent_erase_of_mem_free hφ]

/-- The MIᶜ-inconsistency measure satisfies penalty. Thimm (2018), Table 2. -/
theorem miC_penalty [DecidableEq α] : (miC Con).Penalty Con := by
  intro K φ hφK hφ
  -- A formula `φ` that is not free is in some minimal inconsistent subset `M`.
  obtain ⟨M, hM, hφM⟩ : ∃ M ∈ minInconsistent Con K, φ ∈ M := by
    by_contra! h
    exact hφ (mem_free.2 ⟨hφK, h⟩)
  -- `M` is not a subset of `K \ {φ}`.
  have hM' : M ∉ minInconsistent Con (K.erase φ) := fun h ↦
    Finset.notMem_erase φ K ((mem_minInconsistent.1 h).prop.1 hφM)
  -- The value of `K \ {φ}` is finite: no minimal inconsistent subset is empty, since otherwise `M`
  -- would not be minimal.
  have hfin : miC Con (K.erase φ) ≠ ∞ := by
    refine ENNReal.sum_ne_top.2 fun N hN ↦ ?_
    have hN' := (mem_minInconsistent.1 ((Set.Finite.mem_toFinset _).1 hN)).prop
    have hne : N ≠ ∅ := by
      rintro rfl
      exact Finset.notMem_empty φ ((mem_minInconsistent.1 hM).2
        ⟨Finset.empty_subset K, hN'.2⟩ (Finset.empty_subset M) hφM)
    simpa using hne
  -- So adding the summand `1 / |M|` increases the value, and `M` is one of the summands for `K`.
  calc miC Con (K.erase φ) < miC Con (K.erase φ) + 1 / (M.card : ℝ≥0∞) :=
        ENNReal.lt_add_right hfin (by simp)
    _ = ∑ N ∈ insert M (finite_minInconsistent (Con := Con) (K := K.erase φ)).toFinset,
          1 / (N.card : ℝ≥0∞) := by
        rw [Finset.sum_insert (by simpa using hM'), add_comm, miC]
    _ ≤ miC Con K := Finset.sum_le_sum_of_subset (Finset.insert_subset (by simpa using hM)
        (Set.Finite.toFinset_subset_toFinset.2 (minInconsistent_mono (Finset.erase_subset _ _))))

/-- The MIᶜ-inconsistency measure satisfies super-additivity, provided that `∅` is consistent, as in
propositional logic. Thimm (2018), Table 2. -/
theorem miC_superAdditivity [DecidableEq α] (hempty : Con ∅) : (miC Con).SuperAdditivity := by
  intro K K' hKK'
  -- `K` and `K'` have no minimal inconsistent subset in common.
  have hdisj := disjoint_minInconsistent hempty hKK'
  -- So the sum of the values is the sum over the minimal inconsistent subsets of `K` and of `K'`,
  -- all of which are minimal inconsistent subsets of `K ∪ K'`.
  rw [miC, miC, miC, ← Finset.sum_union (Set.Finite.disjoint_toFinset.2 hdisj)]
  exact Finset.sum_le_sum_of_subset (Finset.union_subset
    (Set.Finite.toFinset_subset_toFinset.2 (minInconsistent_mono Finset.subset_union_left))
    (Set.Finite.toFinset_subset_toFinset.2 (minInconsistent_mono Finset.subset_union_right)))

/-- The MIᶜ-inconsistency measure satisfies MI-separability. Thimm (2018), Table 2. -/
theorem miC_miSeparability [DecidableEq α] : (miC Con).MISeparability Con := by
  intro K K' hunion hinter
  -- The sum over a disjoint union is the sum of the sums.
  rw [miC, miC, miC, ← Finset.sum_union
    (Set.Finite.disjoint_toFinset.2 (Set.disjoint_iff_inter_eq_empty.2 hinter))]
  -- Both sides range over the same minimal inconsistent subsets.
  refine Finset.sum_congr (Finset.coe_injective ?_) fun _ _ ↦ rfl
  simp [hunion]

/-! ### Violated postulates -/

/-- The MIᶜ-inconsistency measure does not satisfy normalization. Thimm (2018), Table 2.

The knowledge base `{a ∧ ¬a, b ∧ ¬b}` has the value `1 + 1`. -/
theorem miC_not_normalization : ¬(miC (PL.Satisfiable (U := Fin 2))).Normalization := by
  open PL PL.Formula in
  intro h
  let φ : Formula (Fin 2) := atom 0 ⊓ ∼(atom 0)
  let ψ : Formula (Fin 2) := atom 1 ⊓ ∼(atom 1)
  -- The minimal inconsistent subsets are `{a ∧ ¬a}` and `{b ∧ ¬b}`.
  have hMI : ({φ, ψ} : Finset (Formula (Fin 2))).powerset.filter
      (· ∈ minInconsistent Satisfiable {φ, ψ}) = {{φ}, {ψ}} := by decide +kernel
  have hle := h {φ, ψ}
  rw [miC_eq_sum, hMI, Finset.sum_pair (by decide)] at hle
  -- But `1 / 1 + 1 / 1 ≤ 1` is false.
  norm_num at hle

/-- The MIᶜ-inconsistency measure does not satisfy MI-normalization. Thimm (2018), Table 2.

The minimal inconsistent set `{a, ¬a}` has the value `1 / 2`. -/
theorem miC_not_miNormalization :
    ¬(miC PL.Satisfiable).MINormalization (PL.Satisfiable (U := Fin 2)) := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0)}
  -- `K` is its only minimal inconsistent subset.
  have hMI : K.powerset.filter (· ∈ minInconsistent Satisfiable K) = {K} := by decide +kernel
  have hcard : K.card = 2 := by decide
  have heq := h K K (by decide +kernel)
  rw [miC_eq_sum, hMI, Finset.sum_singleton, hcard] at heq
  -- But `1 / 2 = 1` is false.
  norm_num at heq

/-- The MIᶜ-inconsistency measure does not satisfy weak dominance.
Besnard (2017), Example 2, who attributes the example to Mu, Liu, Jin, Bell (2011).

For `K = {a, a ∧ c, ¬b}`, adding `a ∧ c ∧ (¬a ∨ b)` gives the value `1/2`, but adding its
consequence `¬a ∨ b` gives the value `1/3 + 1/3`. -/
theorem miC_not_weakDominance :
    ¬(miC PL.Satisfiable).WeakDominance (PL.Satisfiable (U := Fin 3)) PL.Entails := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 3)) := {atom 0, atom 0 ⊓ atom 2, ∼(atom 1)}
  let φ : Formula (Fin 3) := atom 0 ⊓ atom 2 ⊓ (∼(atom 0) ⊔ atom 1)
  let ψ : Formula (Fin 3) := ∼(atom 0) ⊔ atom 1
  -- The minimal inconsistent subsets are `{φ, ¬b}` in the first case, and `{a, ψ, ¬b}` and
  -- `{a ∧ c, ψ, ¬b}` in the second case.
  have hφ : (insert φ K).powerset.filter (· ∈ minInconsistent Satisfiable (insert φ K)) =
      {{φ, ∼(atom 1)}} := by decide +kernel
  have hψ : (insert ψ K).powerset.filter (· ∈ minInconsistent Satisfiable (insert ψ K)) =
      {{atom 0, ψ, ∼(atom 1)}, {atom 0 ⊓ atom 2, ψ, ∼(atom 1)}} := by decide +kernel
  have hc₁ : ({φ, ∼(atom 1)} : Finset (Formula (Fin 3))).card = 2 := by decide
  have hc₂ : ({atom 0, ψ, ∼(atom 1)} : Finset (Formula (Fin 3))).card = 3 := by decide
  have hc₃ : ({atom 0 ⊓ atom 2, ψ, ∼(atom 1)} : Finset (Formula (Fin 3))).card = 3 := by decide
  -- `¬a ∨ b` is a consequence of the added formula.
  have hle := h K φ (by decide) ψ (by decide +kernel) fun J hJ ↦ (hJ _ rfl).2
  rw [miC_eq_sum, miC_eq_sum, hφ, hψ, Finset.sum_singleton, Finset.sum_pair (by decide), hc₁, hc₂,
    hc₃] at hle
  -- But `1/3 + 1/3 ≤ 1/2` is false.
  have hle' := ENNReal.toReal_mono (by simp) hle
  rw [ENNReal.toReal_add (by simp) (by simp)] at hle'
  norm_num at hle'

/-- The MIᶜ-inconsistency measure does not satisfy dominance. Thimm (2018), Table 2. -/
theorem miC_not_dominance :
    ¬(miC PL.Satisfiable).Dominance (PL.Satisfiable (U := Fin 3)) PL.Entails :=
  -- Dominance implies weak dominance.
  fun h ↦ miC_not_weakDominance h.weakDominance

end Inconsistency.Measure

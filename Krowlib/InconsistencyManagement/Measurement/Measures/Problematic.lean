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
# The problematic inconsistency measure

## Main definitions

* `Inconsistency.Measure.problematic Con` (`I_P` in the literature): the number of formulas in
  minimal inconsistent subsets. Thimm (2018), Definition 9.

## Main results

* `Inconsistency.Measure.problematic_eq_card`: for computing the value of concrete knowledge bases.
* The problematic inconsistency measure satisfies consistency, monotony, free-formula independence,
  penalty and super-additivity, but not normalization, MI-separability, MI-normalization,
  dominance and weak dominance. Thimm (2018), Table 2, except for weak dominance.

## Implementation notes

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

/-- The problematic inconsistency measure `I_P`: the number of formulas of `K` that are in some
minimal inconsistent subset. Thimm (2018), Definition 9. -/
noncomputable def problematic : Measure α := fun K ↦
  ((⋃ M ∈ minInconsistent Con K, (M : Set α)).encard : ℝ≥0∞)

variable {Con}

/-- The value of `problematic` as the cardinality of a computable finite set, so that it can be
determined with `decide`. -/
theorem problematic_eq_card [DecidableEq α] [∀ H : Finset α, Decidable (Con H)] :
    problematic Con K =
      ((K.powerset.filter (· ∈ minInconsistent Con K)).biUnion id).card := by
  -- The finite set is the union of the minimal inconsistent subsets.
  rw [problematic, ← ENat.toENNReal_coe, ← Set.encard_coe_eq_coe_finsetCard, Finset.coe_biUnion,
    coe_filter_minInconsistent]
  rfl

/-- The formulas in minimal inconsistent subsets are formulas of `K`. Used for penalty and
super-additivity. -/
theorem iUnion_minInconsistent_subset : ⋃ M ∈ minInconsistent Con K, (M : Set α) ⊆ K :=
  -- Minimal inconsistent subsets are subsets of `K`.
  Set.iUnion₂_subset fun _ hM ↦ Finset.coe_subset.2 (mem_minInconsistent.1 hM).prop.1

/-! ### Satisfied postulates -/

/-- In a monotonic logic, the problematic inconsistency measure satisfies consistency, provided that
`∅` is consistent, as in propositional logic. Thimm (2018), Table 2.

If `∅` is inconsistent, it is the only minimal inconsistent subset, and it contains no formulas. -/
theorem problematic_consistency (hanti : Antitone Con) (hempty : Con ∅) :
    (problematic Con).Consistency Con := by
  intro K
  -- `K` is inconsistent iff it has a minimal inconsistent subset.
  rw [← not_iff_not, not_consistent_iff_minInconsistent_nonempty hanti]
  -- The value is not `0` iff some formula is in a minimal inconsistent subset.
  rw [problematic, ENat.toENNReal_eq_zero, Set.encard_eq_zero, ← ne_eq, Set.ne_empty_iff_nonempty]
  constructor
  · -- (→) A formula in a minimal inconsistent subset `M` witnesses that there is one.
    rintro ⟨φ, hφ⟩
    obtain ⟨M, hM, -⟩ := Set.mem_iUnion₂.1 hφ
    exact ⟨M, hM⟩
  · -- (←) A minimal inconsistent subset `M` is not `∅`, since `∅` is consistent.
    rintro ⟨M, hM⟩
    obtain ⟨φ, hφ⟩ : M.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      exact (mem_minInconsistent.1 hM).prop.2 (by simpa using hempty)
    exact ⟨φ, Set.mem_iUnion₂.2 ⟨M, hM, hφ⟩⟩

/-- The problematic inconsistency measure satisfies monotony. Thimm (2018), Table 2. -/
theorem problematic_monotony : (problematic Con).Monotony := fun _ _ hKK' ↦
  -- A larger knowledge base has more minimal inconsistent subsets, hence a larger union.
  ENat.toENNReal_le.2 (Set.encard_le_encard
    (Set.biUnion_subset_biUnion_left (minInconsistent_mono hKK')))

/-- The problematic inconsistency measure satisfies free-formula independence.
Thimm (2018), Table 2. -/
theorem problematic_freeFormulaIndependence [DecidableEq α] :
    (problematic Con).FreeFormulaIndependence Con := by
  intro K φ hφ
  -- Removing a free formula does not change the minimal inconsistent subsets.
  rw [problematic, problematic, minInconsistent_erase_of_mem_free hφ]

/-- The problematic inconsistency measure satisfies penalty. Thimm (2018), Table 2. -/
theorem problematic_penalty [DecidableEq α] : (problematic Con).Penalty Con := by
  intro K φ hφK hφ
  -- A formula `φ` that is not free is in some minimal inconsistent subset `M` of `K`.
  obtain ⟨M, hM, hφM⟩ : ∃ M ∈ minInconsistent Con K, φ ∈ M := by
    by_contra! h
    exact hφ (mem_free.2 ⟨hφK, h⟩)
  -- `φ` is in no minimal inconsistent subset of `K \ {φ}`, so the union for `K \ {φ}` is smaller.
  have hlt : ⋃ N ∈ minInconsistent Con (K.erase φ), (N : Set α) ⊂
      ⋃ N ∈ minInconsistent Con K, (N : Set α) :=
    ⟨Set.biUnion_subset_biUnion_left (minInconsistent_mono (Finset.erase_subset _ _)), fun hle ↦
      Finset.notMem_erase φ K (Finset.mem_coe.1
        (iUnion_minInconsistent_subset (hle (Set.mem_iUnion₂.2 ⟨M, hM, hφM⟩))))⟩
  -- Since it is finite, it has fewer elements.
  exact ENat.toENNReal_lt.2
    (((K.erase φ).finite_toSet.subset iUnion_minInconsistent_subset).encard_lt_encard hlt)

/-- The problematic inconsistency measure satisfies super-additivity. Thimm (2018), Table 2. -/
theorem problematic_superAdditivity [DecidableEq α] : (problematic Con).SuperAdditivity := by
  intro K K' hKK'
  -- The two unions are disjoint, since they are subsets of `K` and `K'`.
  have hdisj : Disjoint (⋃ M ∈ minInconsistent Con K, (M : Set α))
      (⋃ M ∈ minInconsistent Con K', (M : Set α)) :=
    Set.disjoint_of_subset iUnion_minInconsistent_subset iUnion_minInconsistent_subset
      (Finset.disjoint_coe.2 (Finset.disjoint_iff_inter_eq_empty.2 hKK'))
  -- So the sum counts the formulas of both, all of which are in a minimal inconsistent subset of
  -- `K ∪ K'`.
  rw [problematic, problematic, problematic, ← ENat.toENNReal_add, ← Set.encard_union_eq hdisj,
    ENat.toENNReal_le]
  exact Set.encard_le_encard (Set.union_subset
    (Set.biUnion_subset_biUnion_left (minInconsistent_mono Finset.subset_union_left))
    (Set.biUnion_subset_biUnion_left (minInconsistent_mono Finset.subset_union_right)))

/-! ### Violated postulates -/

/-- The problematic inconsistency measure does not satisfy normalization. Thimm (2018), Table 2.

The knowledge base `{a, ¬a}` has the value `2`. -/
theorem problematic_not_normalization :
    ¬(problematic (PL.Satisfiable (U := Fin 2))).Normalization := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0)}
  -- Both formulas are in the minimal inconsistent subset `K`.
  have hcard : ((K.powerset.filter (· ∈ minInconsistent Satisfiable K)).biUnion id).card = 2 := by
    decide +kernel
  have hle := h K
  rw [problematic_eq_card, hcard] at hle
  -- But `2 ≤ 1` is false.
  norm_num at hle

/-- The problematic inconsistency measure does not satisfy MI-separability. Thimm (2018), Table 2.

The knowledge bases `{a, ¬a}` and `{a, ¬a ∧ b}` have the value `2`, and their union has the value
`3`, since `a` is in both minimal inconsistent subsets. -/
theorem problematic_not_miSeparability :
    ¬(problematic PL.Satisfiable).MISeparability (PL.Satisfiable (U := Fin 2)) := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0)}
  let K' : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0) ⊓ atom 1}
  -- Compute the three values.
  have hK : ((K.powerset.filter (· ∈ minInconsistent Satisfiable K)).biUnion id).card = 2 := by
    decide +kernel
  have hK' : ((K'.powerset.filter (· ∈ minInconsistent Satisfiable K')).biUnion id).card = 2 := by
    decide +kernel
  have hKK' : (((K ∪ K').powerset.filter
      (· ∈ minInconsistent Satisfiable (K ∪ K'))).biUnion id).card = 3 := by
    decide +kernel
  -- The minimal inconsistent subsets `{a, ¬a}` and `{a, ¬a ∧ b}` are divided between the parts.
  have heq := h.eq_add (K := K) (K' := K') (by decide +kernel) (by decide +kernel)
  rw [problematic_eq_card, problematic_eq_card, problematic_eq_card, hK, hK', hKK'] at heq
  -- But `3 = 2 + 2` is false.
  norm_num at heq

/-- The problematic inconsistency measure does not satisfy MI-normalization. Thimm (2018), Table 2.

The minimal inconsistent set `{a, ¬a}` has the value `2`. -/
theorem problematic_not_miNormalization :
    ¬(problematic PL.Satisfiable).MINormalization (PL.Satisfiable (U := Fin 2)) := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0)}
  -- Both formulas are in the minimal inconsistent subset `K`.
  have hcard : ((K.powerset.filter (· ∈ minInconsistent Satisfiable K)).biUnion id).card = 2 := by
    decide +kernel
  have heq := h K K (by decide +kernel)
  rw [problematic_eq_card, hcard] at heq
  -- But `2 = 1` is false.
  norm_num at heq

/-- The problematic inconsistency measure does not satisfy weak dominance.
Besnard (2017), Example 2, who attributes the example to Mu, Liu, Jin, Bell (2011).

For `K = {a, a ∧ c, ¬b}`, adding `a ∧ c ∧ (¬a ∨ b)` gives the value `2`, but adding its consequence
`¬a ∨ b` gives the value `4`. -/
theorem problematic_not_weakDominance :
    ¬(problematic PL.Satisfiable).WeakDominance (PL.Satisfiable (U := Fin 3)) PL.Entails := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 3)) := {atom 0, atom 0 ⊓ atom 2, ∼(atom 1)}
  let φ : Formula (Fin 3) := atom 0 ⊓ atom 2 ⊓ (∼(atom 0) ⊔ atom 1)
  let ψ : Formula (Fin 3) := ∼(atom 0) ⊔ atom 1
  -- Compute both values.
  have hφ : (((insert φ K).powerset.filter
      (· ∈ minInconsistent Satisfiable (insert φ K))).biUnion id).card = 2 := by decide +kernel
  have hψ : (((insert ψ K).powerset.filter
      (· ∈ minInconsistent Satisfiable (insert ψ K))).biUnion id).card = 4 := by decide +kernel
  -- `¬a ∨ b` is a consequence of the added formula.
  have hle := h K φ (by decide) ψ (by decide +kernel) fun J hJ ↦ (hJ _ rfl).2
  rw [problematic_eq_card, problematic_eq_card, hφ, hψ] at hle
  -- But `4 ≤ 2` is false.
  norm_num at hle

/-- The problematic inconsistency measure does not satisfy dominance. Thimm (2018), Table 2. -/
theorem problematic_not_dominance :
    ¬(problematic PL.Satisfiable).Dominance (PL.Satisfiable (U := Fin 3)) PL.Entails :=
  -- Dominance implies weak dominance.
  fun h ↦ problematic_not_weakDominance h.weakDominance

end Inconsistency.Measure

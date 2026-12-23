/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Krowlib.InconsistencyManagement.Measurement.Postulates.Consistency
public import Krowlib.InconsistencyManagement.Measurement.Postulates.Dominance
public import Krowlib.InconsistencyManagement.Measurement.Postulates.FreeFormulaIndependence
public import Krowlib.InconsistencyManagement.Measurement.Postulates.MINormalization
public import Krowlib.InconsistencyManagement.Measurement.Postulates.Penalty

/-!
# The drastic inconsistency measure

## Main definitions

* `Inconsistency.Measure.drastic Con` (`I_d` in the literature): `0` for consistent and `1` for
  inconsistent knowledge bases. Thimm (2018), Definition 3; Hunter, Konieczny (2010),
  Definition 5.

## Main results

* The drastic measure satisfies consistency, normalization, monotony, free-formula independence,
  dominance, weak dominance and MI-normalization, but not penalty, super-additivity and
  MI-separability. Thimm (2018), Table 2, except for weak dominance.

## Implementation notes

* That the measure violates a postulate is shown for propositional logic with two atoms.

## References

* A. Hunter, S. Konieczny, *On the measure of conflicts: Shapley inconsistency values*, Artificial
  Intelligence 174 (2010).
* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

namespace Inconsistency.Measure

variable {α : Type*} (Con : Set α → Prop) {K : Finset α}

open Classical in
/-- The drastic inconsistency measure `I_d`: `0` if `K` is consistent and `1` otherwise.
Thimm (2018), Definition 3. -/
noncomputable def drastic : Measure α := fun K ↦ if Con K then 0 else 1

variable {Con}

/-- Consistent knowledge bases have the drastic inconsistency value `0`. -/
theorem drastic_of_consistent (h : Con K) : drastic Con K = 0 :=
  -- The first case of the definition.
  ite_eq_left h

/-- Inconsistent knowledge bases have the drastic inconsistency value `1`. -/
theorem drastic_of_not_consistent (h : ¬Con K) : drastic Con K = 1 :=
  -- The second case of the definition.
  ite_eq_right h

/-! ### Satisfied postulates -/

/-- The drastic measure satisfies consistency. Hunter, Konieczny (2010), Proposition 3. -/
theorem drastic_consistency : (drastic Con).Consistency Con := by
  intro K
  -- Compute the value in both cases.
  by_cases h : Con K
  · simp [drastic_of_consistent h, h]
  · simp [drastic_of_not_consistent h, h]

/-- The drastic measure satisfies normalization. Thimm (2018), Table 2. -/
theorem drastic_normalization : (drastic Con).Normalization := by
  intro K
  -- The values are `0` and `1`.
  by_cases h : Con K
  · simp [drastic_of_consistent h]
  · simp [drastic_of_not_consistent h]

/-- In a monotonic logic, the drastic measure satisfies monotony.
Hunter, Konieczny (2010), Proposition 3. -/
theorem drastic_monotony (hanti : Antitone Con) : (drastic Con).Monotony := by
  intro K K' hKK'
  by_cases h : Con K
  · -- If `K` is consistent, its value is `0`.
    simp [drastic_of_consistent h]
  · -- If `K` is inconsistent, then so is its superset `K'`, and both values are `1`.
    have h' : ¬Con K' := fun hcon ↦ h (hanti (Finset.coe_subset.2 hKK') hcon)
    rw [drastic_of_not_consistent h, drastic_of_not_consistent h']

/-- In a monotonic logic, the drastic measure satisfies free-formula independence.
Hunter, Konieczny (2010), Proposition 3. -/
theorem drastic_freeFormulaIndependence [DecidableEq α] (hanti : Antitone Con) :
    (drastic Con).FreeFormulaIndependence Con := by
  intro K φ hφ
  -- `K` and `K \ {φ}` have the same minimal inconsistent subsets, so both are consistent or both
  -- are inconsistent.
  have h : Con K ↔ Con (K.erase φ : Finset α) := by
    rw [← not_iff_not, not_consistent_iff_minInconsistent_nonempty hanti,
      not_consistent_iff_minInconsistent_nonempty hanti, minInconsistent_erase_of_mem_free hφ]
  -- So the values agree in both cases.
  by_cases hK : Con K
  · rw [drastic_of_consistent hK, drastic_of_consistent (h.1 hK)]
  · rw [drastic_of_not_consistent hK, drastic_of_not_consistent (mt h.2 hK)]

/-- The drastic measure satisfies MI-normalization. Thimm (2018), Table 2. -/
theorem drastic_miNormalization : (drastic Con).MINormalization Con := fun _ _ hM ↦
  -- Minimal inconsistent sets are inconsistent.
  drastic_of_not_consistent (mem_minInconsistent.1 hM).prop.2

/-- The drastic measure satisfies dominance, provided that replacing a formula by a consequence
preserves consistency, as in propositional logic. Hunter, Konieczny (2010), Proposition 3. -/
theorem drastic_dominance [DecidableEq α] {Ent : Set α → α → Prop}
    (hent : ∀ (Γ : Set α) (φ ψ : α), Ent {φ} ψ → Con (insert φ Γ) → Con (insert ψ Γ)) :
    (drastic Con).Dominance Con Ent := by
  intro K φ ψ _ hφψ
  by_cases h : Con ↑(insert φ K)
  · -- If `K ∪ {φ}` is consistent, then so is `K ∪ {ψ}`, and its value is `0`.
    have h' : Con ↑(insert ψ K) := by
      rw [Finset.coe_insert] at h ⊢
      exact hent K φ ψ hφψ h
    simp [drastic_of_consistent h']
  · -- Otherwise the value of `K ∪ {φ}` is `1`, the largest value.
    rw [drastic_of_not_consistent h]
    exact drastic_normalization _

/-- The drastic measure satisfies weak dominance, under the same condition as for dominance. -/
theorem drastic_weakDominance [DecidableEq α] {Ent : Set α → α → Prop}
    (hent : ∀ (Γ : Set α) (φ ψ : α), Ent {φ} ψ → Con (insert φ Γ) → Con (insert ψ Γ)) :
    (drastic Con).WeakDominance Con Ent :=
  -- Dominance implies weak dominance.
  (drastic_dominance hent).weakDominance

/-! ### Violated postulates -/

/-- The drastic measure does not satisfy penalty. Thimm (2018), Table 2.

The knowledge base `{a, ¬a, b, ¬b}` remains inconsistent if `a` is removed. -/
theorem drastic_not_penalty :
    ¬(drastic PL.Satisfiable).Penalty (PL.Satisfiable (U := Fin 2)) := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0), atom 1, ∼(atom 1)}
  -- `a` is in the minimal inconsistent subset `{a, ¬a}`, so it is not free.
  have hM : {atom 0, ∼(atom 0)} ∈ minInconsistent Satisfiable K := by decide +kernel
  have hfree : atom 0 ∉ free Satisfiable K := fun ha ↦ (mem_free.1 ha).2 _ hM (by decide)
  -- Both `K` and `K \ {a}` are inconsistent, so both have the value `1`.
  have hK : ¬Satisfiable (K : Set (Formula (Fin 2))) := by decide +kernel
  have hKa : ¬Satisfiable (K.erase (atom 0) : Set (Formula (Fin 2))) := by decide +kernel
  have hlt := h K (atom 0) (by decide) hfree
  rw [drastic_of_not_consistent hK, drastic_of_not_consistent hKa] at hlt
  exact lt_irrefl _ hlt

/-- The drastic measure does not satisfy super-additivity: it satisfies MI-normalization and
normalization. Thimm (2018), Table 2. -/
theorem drastic_not_superAdditivity : ¬(drastic (PL.Satisfiable (U := Fin 2))).SuperAdditivity :=
  fun h ↦ drastic_miNormalization.not_normalization_of_superAdditivity h drastic_normalization

/-- The drastic measure does not satisfy MI-separability: it satisfies MI-normalization and
normalization. Thimm (2018), Table 2. -/
theorem drastic_not_miSeparability :
    ¬(drastic PL.Satisfiable).MISeparability (PL.Satisfiable (U := Fin 2)) :=
  fun h ↦ drastic_miNormalization.not_normalization_of_miSeparability h drastic_normalization

end Inconsistency.Measure

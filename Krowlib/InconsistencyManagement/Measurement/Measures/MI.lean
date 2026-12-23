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
# The MI-inconsistency measure

## Main definitions

* `Inconsistency.Measure.mi Con` (`I_MI` in the literature): the number of minimal inconsistent
  subsets. Thimm (2018), Definition 4; Hunter, Konieczny (2010), Definition 6.

## Main results

* `Inconsistency.Measure.mi_eq_card`: for computing the value of concrete knowledge bases.
* The MI-inconsistency measure satisfies consistency, monotony, free-formula independence, penalty,
  super-additivity, MI-separability and MI-normalization, but not normalization, dominance and weak
  dominance. Thimm (2018), Table 2, except for weak dominance.

## Implementation notes

* The number of elements of a set is `Set.encard`, with values in `ℕ∞`. It is finite here, since a
  knowledge base has finitely many subsets.
* That the measure violates a postulate is shown for propositional logic with two atoms.

## References

* P. Besnard, *Basic postulates for inconsistency measures*, Transactions on Large-Scale Data- and
  Knowledge-Centered Systems 34 (2017).
* A. Hunter, S. Konieczny, *On the measure of conflicts: Shapley inconsistency values*, Artificial
  Intelligence 174 (2010).
* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

open scoped ENNReal

namespace Inconsistency.Measure

variable {α : Type*} (Con : Set α → Prop) {K : Finset α}

/-- The MI-inconsistency measure `I_MI`: the number of minimal inconsistent subsets of `K`.
Thimm (2018), Definition 4. -/
noncomputable def mi : Measure α := fun K ↦ ((minInconsistent Con K).encard : ℝ≥0∞)

variable {Con}

/-- The value of `mi` as the cardinality of a computable finite set, so that it can be determined
with `decide`. -/
theorem mi_eq_card [DecidableEq α] [∀ H : Finset α, Decidable (Con H)] :
    mi Con K = (K.powerset.filter (· ∈ minInconsistent Con K)).card := by
  -- The finite set contains exactly the minimal inconsistent subsets.
  rw [mi, ← ENat.toENNReal_coe, ← Set.encard_coe_eq_coe_finsetCard, coe_filter_minInconsistent]

/-! ### Satisfied postulates -/

/-- In a monotonic logic, the MI-inconsistency measure satisfies consistency.
Hunter, Konieczny (2010), Proposition 4. -/
theorem mi_consistency (hanti : Antitone Con) : (mi Con).Consistency Con := by
  intro K
  -- `K` is consistent iff it has no minimal inconsistent subset.
  rw [← not_iff_not, not_consistent_iff_minInconsistent_nonempty hanti]
  simp [mi]

/-- The MI-inconsistency measure satisfies monotony. Hunter, Konieczny (2010), Proposition 4. -/
theorem mi_monotony : (mi Con).Monotony := fun _ _ hKK' ↦
  -- A larger knowledge base has more minimal inconsistent subsets.
  ENat.toENNReal_le.2 (Set.encard_le_encard (minInconsistent_mono hKK'))

/-- The MI-inconsistency measure satisfies free-formula independence.
Hunter, Konieczny (2010), Proposition 4. -/
theorem mi_freeFormulaIndependence [DecidableEq α] : (mi Con).FreeFormulaIndependence Con := by
  intro K φ hφ
  -- Removing a free formula does not change the minimal inconsistent subsets.
  rw [mi, mi, minInconsistent_erase_of_mem_free hφ]

/-- The MI-inconsistency measure satisfies penalty. Thimm (2018), Table 2. -/
theorem mi_penalty [DecidableEq α] : (mi Con).Penalty Con := by
  intro K φ hφK hφ
  -- A formula `φ` that is not free is in some minimal inconsistent subset `M`.
  obtain ⟨M, hM, hφM⟩ : ∃ M ∈ minInconsistent Con K, φ ∈ M := by
    by_contra! h
    exact hφ (mem_free.2 ⟨hφK, h⟩)
  -- `M` is not a subset of `K \ {φ}`, so `K \ {φ}` has fewer minimal inconsistent subsets.
  have hlt : minInconsistent Con (K.erase φ) ⊂ minInconsistent Con K :=
    ⟨minInconsistent_mono (Finset.erase_subset _ _), fun hle ↦
      Finset.notMem_erase φ K ((mem_minInconsistent.1 (hle hM)).prop.1 hφM)⟩
  -- Since there are finitely many, their number is smaller.
  exact ENat.toENNReal_lt.2 (finite_minInconsistent.subset hlt.subset |>.encard_lt_encard hlt)

/-- The MI-inconsistency measure satisfies super-additivity. Thimm (2018), Table 2.

The hypothesis that `∅` is consistent holds in propositional logic. If `∅` is inconsistent, it is
the only minimal inconsistent subset of every knowledge base, so all values are `1`. -/
theorem mi_superAdditivity [DecidableEq α] (hempty : Con ∅) : (mi Con).SuperAdditivity := by
  intro K K' hKK'
  -- `K` and `K'` have no minimal inconsistent subset in common.
  have hdisj := disjoint_minInconsistent hempty hKK'
  -- So the sum counts the minimal inconsistent subsets of `K` and of `K'`, all of which are minimal
  -- inconsistent subsets of `K ∪ K'`.
  rw [mi, mi, mi, ← ENat.toENNReal_add, ← Set.encard_union_eq hdisj, ENat.toENNReal_le]
  exact Set.encard_le_encard (Set.union_subset (minInconsistent_mono Finset.subset_union_left)
    (minInconsistent_mono Finset.subset_union_right))

/-- The MI-inconsistency measure satisfies MI-separability.
Hunter, Konieczny (2010), Proposition 9. -/
theorem mi_miSeparability [DecidableEq α] : (mi Con).MISeparability Con := by
  intro K K' hunion hinter
  -- The number of elements of a disjoint union is the sum of the numbers of elements.
  rw [mi, mi, mi, hunion, Set.encard_union_eq (Set.disjoint_iff_inter_eq_empty.2 hinter),
    ENat.toENNReal_add]

/-- The MI-inconsistency measure satisfies MI-normalization.
Hunter, Konieczny (2010), Proposition 9. -/
theorem mi_miNormalization : (mi Con).MINormalization Con := by
  intro K M hM
  -- The only minimal inconsistent subset of a minimal inconsistent set `M` is `M` itself.
  have h : minInconsistent Con M = {M} := by
    refine subset_antisymm (fun H hH ↦ ?_) (Set.singleton_subset_iff.2
      (mem_minInconsistent_iff_self.1 hM).2)
    -- Let `H ⊆ M` be minimal inconsistent. Since `M` is minimal, `M ⊆ H`.
    have hHM := (mem_minInconsistent.1 hH).prop
    exact Set.mem_singleton_iff.2 (subset_antisymm hHM.1 ((mem_minInconsistent.1 hM).2
      ⟨hHM.1.trans (mem_minInconsistent.1 hM).prop.1, hHM.2⟩ hHM.1))
  simp [mi, h]

/-! ### Violated postulates -/

/-- The MI-inconsistency measure does not satisfy normalization. Thimm (2018), Table 2.

The knowledge base `{a, ¬a, b, ¬b}` has the value `2`. -/
theorem mi_not_normalization : ¬(mi (PL.Satisfiable (U := Fin 2))).Normalization := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0), atom 1, ∼(atom 1)}
  -- The minimal inconsistent subsets of `K` are `{a, ¬a}` and `{b, ¬b}`.
  have hcard : (K.powerset.filter (· ∈ minInconsistent Satisfiable K)).card = 2 := by
    decide +kernel
  have hle := h K
  rw [mi_eq_card, hcard] at hle
  -- But `2 ≤ 1` is false.
  norm_num at hle

/-- The MI-inconsistency measure does not satisfy weak dominance.
Besnard (2017), Example 2, who attributes the example to Mu, Liu, Jin, Bell (2011).

For `K = {a, a ∧ c, ¬b}`, adding `a ∧ c ∧ (¬a ∨ b)` gives the value `1`, but adding its consequence
`¬a ∨ b` gives the value `2`. -/
theorem mi_not_weakDominance :
    ¬(mi PL.Satisfiable).WeakDominance (PL.Satisfiable (U := Fin 3)) PL.Entails := by
  open PL PL.Formula in
  intro h
  let K : Finset (Formula (Fin 3)) := {atom 0, atom 0 ⊓ atom 2, ∼(atom 1)}
  let φ : Formula (Fin 3) := atom 0 ⊓ atom 2 ⊓ (∼(atom 0) ⊔ atom 1)
  let ψ : Formula (Fin 3) := ∼(atom 0) ⊔ atom 1
  -- Compute both values.
  have hφ : ((insert φ K).powerset.filter
      (· ∈ minInconsistent Satisfiable (insert φ K))).card = 1 := by decide +kernel
  have hψ : ((insert ψ K).powerset.filter
      (· ∈ minInconsistent Satisfiable (insert ψ K))).card = 2 := by decide +kernel
  -- `¬a ∨ b` is a consequence of the added formula.
  have hle := h K φ (by decide) ψ (by decide +kernel) fun J hJ ↦ (hJ _ rfl).2
  rw [mi_eq_card, mi_eq_card, hφ, hψ] at hle
  -- But `2 ≤ 1` is false.
  norm_num at hle

/-- The MI-inconsistency measure does not satisfy dominance. Thimm (2018), Table 2. -/
theorem mi_not_dominance :
    ¬(mi PL.Satisfiable).Dominance (PL.Satisfiable (U := Fin 3)) PL.Entails :=
  -- Dominance implies weak dominance.
  fun h ↦ mi_not_weakDominance h.weakDominance

end Inconsistency.Measure

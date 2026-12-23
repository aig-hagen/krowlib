/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Mathlib.Basic.ENNReal.Operations
public import Krowlib.InconsistencyManagement.Measurement.Postulates.Consistency
public import Krowlib.InconsistencyManagement.Measurement.Postulates.MISeparability
public import Krowlib.InconsistencyManagement.Measurement.Postulates.SuperAdditivity
public import Krowlib.InconsistencyManagement.Measurement.Postulates.WeakDominance
public import Krowlib.Logic.Propositional.Entailment

/-!
# The dominance postulate

## Main definitions

* `Inconsistency.Measure.Dominance I Con Ent` (DO): adding a consistent formula gives at least the
  value of adding one of its consequences. Hunter, Konieczny (2010), Definition 11; Thimm (2018),
  Section 4.

## Main results

* `Inconsistency.Measure.Dominance.weakDominance`: dominance implies weak dominance.
* `Inconsistency.Measure.dominance_iff_of_monotony`: under monotony, dominance means that adding
  consequences of single consistent formulas of the knowledge base does not change the value.
  Besnard (2017), Proposition 1.
* `Inconsistency.Measure.Dominance.not_superAdditivity`,
  `Inconsistency.Measure.Dominance.not_miSeparability`: for measures with finite values, consistency
  and dominance are incompatible with super-additivity and with MI-separability.
  Thimm (2018), Theorem 1(9) and (10).
* `Inconsistency.Measure.exists_dominance_superAdditivity_miSeparability`: if the value `∞` is
  allowed, all four postulates are compatible.

## Implementation notes

* The entailment relation is an explicit argument `Ent`, like the consistency predicate `Con`. For
  propositional logic it is `PL.Entails`.
* Postulates are shown to be incompatible for propositional logic with two atoms, by a concrete
  knowledge base.

## References

* M. Ammoura, Y. Salhi, B. Oukacha, B. Raddaoui, *On an MCS-based inconsistency measure*,
  International Journal of Approximate Reasoning 80 (2017).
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

variable {α : Type*} [DecidableEq α] (I : Measure α) (Con : Set α → Prop) (Ent : Set α → α → Prop)

/-- `I` satisfies dominance (DO): if `φ` is consistent and entails `ψ`, then
`I(K ∪ {φ}) ≥ I(K ∪ {ψ})`. Hunter, Konieczny (2010), Definition 11; Thimm (2018), Section 4. -/
def Dominance : Prop :=
  ∀ K φ ψ, Con {φ} → Ent {φ} ψ → I (insert ψ K) ≤ I (insert φ K)

variable {I Con Ent}

/-! ### Relations to other postulates -/

/-- Dominance implies weak dominance. Besnard (2017), Fact 1. -/
theorem Dominance.weakDominance (h : I.Dominance Con Ent) : I.WeakDominance Con Ent :=
  -- Weak dominance is the case `φ ∉ K`.
  fun K φ _ ψ ↦ h K φ ψ

/-- Under monotony, dominance means that adding a consequence of a consistent formula of `K` does
not change the value. Besnard (2017), Proposition 1. -/
theorem dominance_iff_of_monotony (hMO : I.Monotony) :
    I.Dominance Con Ent ↔ ∀ K, ∀ φ ∈ K, ∀ ψ, Con {φ} → Ent {φ} ψ → I (insert ψ K) = I K := by
  constructor
  · -- (→) Since `φ ∈ K`, dominance says `I(K ∪ {ψ}) ≤ I(K)`. The converse is monotony.
    intro h K φ hφ ψ hcon hent
    refine le_antisymm ?_ (hMO (Finset.subset_insert ψ K))
    simpa [Finset.insert_eq_of_mem hφ] using h K φ ψ hcon hent
  · -- (←) Adding `ψ` to `K ∪ {φ}` does not change the value, and `K ∪ {ψ}` is a subset of the
    -- result.
    intro h K φ ψ hcon hent
    calc I (insert ψ K) ≤ I (insert ψ (insert φ K)) :=
          hMO (Finset.insert_subset_insert ψ (Finset.subset_insert φ K))
      _ = I (insert φ K) := h _ φ (Finset.mem_insert_self φ K) ψ hcon hent

/-- For measures with finite values, consistency, dominance and super-additivity are incompatible.
Thimm (2018), Theorem 1(9); Ammoura et al. (2017), Proposition 3(1).

By dominance, adding `a` and `¬a` to `{a ∧ b, ¬a ∧ b}` does not increase the value.

Deviation: that the values are finite is not mentioned in the papers. It is needed, see
`exists_dominance_superAdditivity_miSeparability`. -/
theorem Dominance.not_superAdditivity {I : Measure (PL.Formula (Fin 2))}
    (hDO : I.Dominance PL.Satisfiable PL.Entails) (hCO : I.Consistency PL.Satisfiable)
    (hfin : ∀ K, I K ≠ ∞) : ¬I.SuperAdditivity := by
  open PL PL.Formula in
  intro hSA
  let K : Finset (Formula (Fin 2)) := {atom 0 ⊓ atom 1, ∼(atom 0) ⊓ atom 1}
  let K' : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0)}
  -- `a` is a consequence of `a ∧ b`, and `¬a` one of `¬a ∧ b`, so adding them does not increase the
  -- value.
  have h₁ : I (insert (∼(atom 0)) K) ≤ I K :=
    hDO K (∼(atom 0) ⊓ atom 1) (∼(atom 0)) (by decide +kernel) fun J hJ ↦ (hJ _ rfl).1
  have h₂ : I (insert (atom 0) (insert (∼(atom 0)) K)) ≤ I (insert (∼(atom 0)) K) :=
    hDO (insert (∼(atom 0)) K) (atom 0 ⊓ atom 1) (atom 0) (by decide +kernel)
      fun J hJ ↦ (hJ _ rfl).1
  -- By super-additivity, the value increases by at least `I({a, ¬a})`.
  have h₃ : I K + I K' ≤ I K := by
    have hunion : K ∪ K' = insert (atom 0) (insert (∼(atom 0)) K) := by decide
    exact (hSA K K' (by decide)).trans (hunion ▸ h₂.trans h₁)
  -- So `I({a, ¬a}) = 0`, since `I(K)` is finite. But `{a, ¬a}` is inconsistent.
  have hzero : I K' = 0 := by
    by_contra hne
    exact h₃.not_gt (ENNReal.lt_add_right (hfin K) hne)
  exact absurd ((hCO K').1 hzero) (by decide +kernel)

/-- For measures with finite values, consistency, dominance and MI-separability are incompatible.
Thimm (2018), Theorem 1(10); Ammoura et al. (2017), Proposition 3(2).

By dominance, adding `a` and `¬a ∨ b` to `{a ∧ (¬a ∨ b), ¬b}` does not increase the value, but it
adds the minimal inconsistent subset `{a, ¬a ∨ b, ¬b}`.

Deviation: that the values are finite is not mentioned in the papers. It is needed, see
`exists_dominance_superAdditivity_miSeparability`. The knowledge base is not the one of Ammoura et
al. (2017): for `{p ∧ r, q ∧ ¬r, ¬p ∨ ¬q}` with `p` and `q` added, the condition of MI-separability
does not hold, since `{p ∧ r, q, ¬p ∨ ¬q}` is a further minimal inconsistent subset. -/
theorem Dominance.not_miSeparability {I : Measure (PL.Formula (Fin 2))}
    (hDO : I.Dominance PL.Satisfiable PL.Entails) (hCO : I.Consistency PL.Satisfiable)
    (hfin : ∀ K, I K ≠ ∞) : ¬I.MISeparability PL.Satisfiable := by
  open PL PL.Formula in
  intro hMI
  let φ : Formula (Fin 2) := atom 0 ⊓ (∼(atom 0) ⊔ atom 1)
  let ψ : Formula (Fin 2) := ∼(atom 0) ⊔ atom 1
  let K : Finset (Formula (Fin 2)) := {φ, ∼(atom 1)}
  let K' : Finset (Formula (Fin 2)) := {atom 0, ψ, ∼(atom 1)}
  -- `a` and `¬a ∨ b` are consequences of `a ∧ (¬a ∨ b)`, so adding them does not increase the
  -- value.
  have h₁ : I (insert ψ K) ≤ I K :=
    hDO K φ ψ (by decide +kernel) fun J hJ ↦ (hJ _ rfl).2
  have h₂ : I (insert (atom 0) (insert ψ K)) ≤ I (insert ψ K) :=
    hDO (insert ψ K) φ (atom 0) (by decide +kernel) fun J hJ ↦ (hJ _ rfl).1
  -- By MI-separability, the value increases by `I({a, ¬a ∨ b, ¬b})`.
  have h₃ : I K + I K' ≤ I K := by
    have hunion : K ∪ K' = insert (atom 0) (insert ψ K) := by decide
    rw [← hMI.eq_add (by decide +kernel) (by decide +kernel), hunion]
    exact h₂.trans h₁
  -- So this value is `0`, since `I(K)` is finite. But `{a, ¬a ∨ b, ¬b}` is inconsistent.
  have hzero : I K' = 0 := by
    by_contra hne
    exact h₃.not_gt (ENNReal.lt_add_right (hfin K) hne)
  exact absurd ((hCO K').1 hzero) (by decide +kernel)

/-- Some measure satisfies consistency, dominance, super-additivity and MI-separability, namely the
one with the value `∞` for all inconsistent knowledge bases. So the hypothesis in
`Dominance.not_superAdditivity` and `Dominance.not_miSeparability` that the values are finite is
needed.

The hypotheses on the logic hold in propositional logic: it is monotonic, and replacing a formula by
a consequence preserves consistency. -/
theorem exists_dominance_superAdditivity_miSeparability (hanti : Antitone Con)
    (hent : ∀ (Γ : Set α) (φ ψ : α), Ent {φ} ψ → Con (insert φ Γ) → Con (insert ψ Γ)) :
    ∃ I : Measure α, I.Consistency Con ∧ I.Dominance Con Ent ∧ I.SuperAdditivity ∧
      I.MISeparability Con := by
  classical
  -- The measure, and its values in both cases.
  let I : Measure α := fun K ↦ if Con K then 0 else ∞
  have h0 : ∀ {K : Finset α}, Con K → I K = 0 := fun h ↦ ite_eq_left h
  have h1 : ∀ {K : Finset α}, ¬Con K → I K = ∞ := fun h ↦ ite_eq_right h
  -- If a union is consistent, then so are its parts.
  have hl : ∀ {K K' : Finset α}, Con ↑(K ∪ K') → Con K := fun h ↦
    hanti (Finset.coe_subset.2 Finset.subset_union_left) h
  have hr : ∀ {K K' : Finset α}, Con ↑(K ∪ K') → Con K' := fun h ↦
    hanti (Finset.coe_subset.2 Finset.subset_union_right) h
  refine ⟨I, fun K ↦ ?_, fun K φ ψ _ hφψ ↦ ?_, fun K K' _ ↦ ?_, fun K K' hunion _ ↦ ?_⟩
  · -- Consistency: the values are `0` and `∞`.
    by_cases h : Con K
    · simp [h0 h, h]
    · simp [h1 h, h]
  · -- Dominance: if `K ∪ {φ}` is consistent, then so is `K ∪ {ψ}`.
    by_cases h : Con ↑(insert φ K)
    · have h' : Con ↑(insert ψ K) := by
        rw [Finset.coe_insert] at h ⊢
        exact hent K φ ψ hφψ h
      simp [h0 h']
    · simp [h1 h]
  · -- Super-additivity: if the union is consistent, all values are `0`.
    by_cases h : Con ↑(K ∪ K')
    · simp [h0 (hl h), h0 (hr h)]
    · simp [h1 h]
  · -- MI-separability: if the union is inconsistent, it has a minimal inconsistent subset, which
    -- makes one of the parts inconsistent.
    by_cases h : Con ↑(K ∪ K')
    · simp [h0 h, h0 (hl h), h0 (hr h)]
    · have hne := (not_consistent_iff_minInconsistent_nonempty hanti).1 h
      rw [hunion, Set.union_nonempty] at hne
      rcases hne with hne | hne
      · simp [h1 h, h1 ((not_consistent_iff_minInconsistent_nonempty hanti).2 hne)]
      · simp [h1 h, h1 ((not_consistent_iff_minInconsistent_nonempty hanti).2 hne)]

end Inconsistency.Measure

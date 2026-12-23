/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Krowlib.InconsistencyManagement.Measurement.Measures.Drastic
public import Krowlib.InconsistencyManagement.Measurement.Measures.MC
public import Krowlib.InconsistencyManagement.Measurement.Measures.MI
public import Krowlib.InconsistencyManagement.Measurement.Measures.MIC
public import Krowlib.InconsistencyManagement.Measurement.Measures.Problematic

/-!
# Sanity checks for inconsistency measures

The values of the inconsistency measures for the knowledge bases of Thimm (2018), Example 1, and the
hypotheses of the general results for propositional logic.

## Main definitions

* `Inconsistency.Measure.Examples.K₈`: the knowledge base `{a, b ∨ c, ¬a ∧ ¬b, d}`.
* `Inconsistency.Measure.Examples.K₉`: the knowledge base `{a, ¬a, b, ¬b}`.

## References

* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

namespace Inconsistency.Measure.Examples

open PL PL.Formula

/-- The atom `a`. -/
abbrev a : Formula (Fin 4) := atom 0

/-- The atom `b`. -/
abbrev b : Formula (Fin 4) := atom 1

/-- The atom `c`. -/
abbrev c : Formula (Fin 4) := atom 2

/-- The atom `d`. -/
abbrev d : Formula (Fin 4) := atom 3

/-- The knowledge base `{a, b ∨ c, ¬a ∧ ¬b, d}`. Thimm (2018), Example 1. -/
abbrev K₈ : Finset (Formula (Fin 4)) := {a, b ⊔ c, ∼a ⊓ ∼b, d}

/-- The knowledge base `{a, ¬a, b, ¬b}`. Thimm (2018), Example 1. -/
abbrev K₉ : Finset (Formula (Fin 4)) := {a, ∼a, b, ∼b}

/-! ### The drastic measure -/

/-- `I_d(K₈) = 1`. Thimm (2018), Example 1. -/
example : drastic Satisfiable K₈ = 1 :=
  -- `K₈` is inconsistent, which is checked by a truth table.
  drastic_of_not_consistent (by decide +kernel)

/-- `I_d(K₉) = 1`. Thimm (2018), Example 1. -/
example : drastic Satisfiable K₉ = 1 :=
  -- `K₉` is inconsistent, which is checked by a truth table.
  drastic_of_not_consistent (by decide +kernel)

/-- `I_d({a, b}) = 0`, since `{a, b}` is consistent. -/
example : drastic Satisfiable ({a, b} : Finset (Formula (Fin 4))) = 0 :=
  -- A model is found by a truth table.
  drastic_of_consistent (by decide +kernel)

/-! ### The MI-inconsistency measure -/

/-- `I_MI(K₈) = 1`. Thimm (2018), Example 1. -/
example : mi Satisfiable K₈ = 1 := by
  -- Count the minimal inconsistent subsets by checking all subsets of `K₈`.
  have h : (K₈.powerset.filter (· ∈ minInconsistent Satisfiable K₈)).card = 1 := by decide +kernel
  rw [mi_eq_card, h, Nat.cast_one]

/-- `I_MI(K₉) = 2`. Thimm (2018), Example 1. -/
example : mi Satisfiable K₉ = 2 := by
  -- Count the minimal inconsistent subsets by checking all subsets of `K₉`.
  have h : (K₉.powerset.filter (· ∈ minInconsistent Satisfiable K₉)).card = 2 := by decide +kernel
  rw [mi_eq_card, h, Nat.cast_ofNat]

/-! ### The MIᶜ-inconsistency measure -/

/-- `I_MIᶜ(K₈) = 1/2`. Thimm (2018), Example 1. -/
example : miC Satisfiable K₈ = 1 / 2 := by
  -- The only minimal inconsistent subset of `K₈` is `{a, ¬a ∧ ¬b}`.
  have h : K₈.powerset.filter (· ∈ minInconsistent Satisfiable K₈) = {{a, ∼a ⊓ ∼b}} := by
    decide +kernel
  rw [miC_eq_sum, h, Finset.sum_singleton, Finset.card_pair (by decide), Nat.cast_ofNat]

/-- `I_MIᶜ(K₉) = 1`. Thimm (2018), Example 1. -/
example : miC Satisfiable K₉ = 1 := by
  -- The minimal inconsistent subsets of `K₉` are `{a, ¬a}` and `{b, ¬b}`.
  have h : K₉.powerset.filter (· ∈ minInconsistent Satisfiable K₉) = {{a, ∼a}, {b, ∼b}} := by
    decide +kernel
  rw [miC_eq_sum, h, Finset.sum_pair (by decide), Finset.card_pair (by decide),
    Finset.card_pair (by decide), Nat.cast_ofNat]
  -- The value is `1/2 + 1/2`.
  exact ENNReal.add_halves 1

/-! ### The problematic inconsistency measure -/

/-- `I_P(K₈) = 2`. Thimm (2018), Example 1. -/
example : problematic Satisfiable K₈ = 2 := by
  -- Count the formulas in minimal inconsistent subsets.
  have h : ((K₈.powerset.filter (· ∈ minInconsistent Satisfiable K₈)).biUnion id).card = 2 := by
    decide +kernel
  rw [problematic_eq_card, h, Nat.cast_ofNat]

/-- `I_P(K₉) = 4`. Thimm (2018), Example 1. -/
example : problematic Satisfiable K₉ = 4 := by
  -- Count the formulas in minimal inconsistent subsets.
  have h : ((K₉.powerset.filter (· ∈ minInconsistent Satisfiable K₉)).biUnion id).card = 4 := by
    decide +kernel
  rw [problematic_eq_card, h, Nat.cast_ofNat]

/-! ### The MC-inconsistency measure -/

/-- `I_mc(K₈) = 1`. Thimm (2018), Example 1. -/
example : mc Satisfiable K₈ = 1 := by
  -- Count the maximal consistent subsets and the self-contradictory formulas.
  have h : (K₈.powerset.filter (· ∈ maxConsistent Satisfiable K₈)).card + (K₈.filter fun φ ↦
      ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 4)))).card - 1 = 1 := by
    decide +kernel
  rw [mc_eq_card, h, Nat.cast_one]

/-- `I_mc(K₉) = 3`. Thimm (2018), Example 1. -/
example : mc Satisfiable K₉ = 3 := by
  -- Count the maximal consistent subsets and the self-contradictory formulas.
  have h : (K₉.powerset.filter (· ∈ maxConsistent Satisfiable K₉)).card + (K₉.filter fun φ ↦
      ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 4)))).card - 1 = 3 := by
    decide +kernel
  rw [mc_eq_card, h, Nat.cast_ofNat]

/-- `I_mc({a ∧ ¬a}) = 1`: the only maximal consistent subset is `∅`, and `a ∧ ¬a` is
self-contradictory. -/
example : mc Satisfiable ({a ⊓ ∼a} : Finset (Formula (Fin 4))) = 1 := by
  -- Count the maximal consistent subsets and the self-contradictory formulas.
  have h : (({a ⊓ ∼a} : Finset (Formula (Fin 4))).powerset.filter
      (· ∈ maxConsistent Satisfiable {a ⊓ ∼a})).card + (({a ⊓ ∼a} : Finset _).filter fun φ ↦
      ¬Satisfiable (({φ} : Finset _) : Set (Formula (Fin 4)))).card - 1 = 1 := by
    decide +kernel
  rw [mc_eq_card, h, Nat.cast_one]

/-! ### The hypotheses of the general results hold in propositional logic -/

/-- The MI-inconsistency measure for propositional logic satisfies consistency. -/
example {U : Type*} : (mi (Satisfiable (U := U))).Consistency Satisfiable :=
  -- Propositional logic is monotonic.
  mi_consistency fun _ _ h hsat ↦ hsat.mono h

/-- The MI-inconsistency measure for propositional logic satisfies super-additivity. -/
example {U : Type*} [DecidableEq U] : (mi (Satisfiable (U := U))).SuperAdditivity :=
  -- The empty set is satisfiable, e.g. by the interpretation `∅`.
  mi_superAdditivity ⟨∅, by simp⟩

/-- The MC-inconsistency measure for propositional logic satisfies consistency. -/
example {U : Type*} : (mc (Satisfiable (U := U))).Consistency Satisfiable :=
  -- Propositional logic is monotonic, and the empty set is satisfiable.
  mc_consistency (fun _ _ h hsat ↦ hsat.mono h) ⟨∅, by simp⟩

/-- In propositional logic, replacing a formula by a consequence preserves consistency. -/
theorem satisfiable_insert_of_entails {U : Type*} (Γ : Set (Formula U)) (φ ψ : Formula U)
    (h : {φ} ⊫ ψ) (hsat : Satisfiable (insert φ Γ)) : Satisfiable (insert ψ Γ) := by
  -- A model `J` of `Γ ∪ {φ}` satisfies `φ`, hence `ψ`, and it satisfies `Γ`.
  obtain ⟨J, hJ⟩ := hsat
  rw [models_insert] at hJ
  refine ⟨J, ?_⟩
  rw [models_insert]
  exact ⟨h J (by simpa using hJ.1), hJ.2⟩

/-- The drastic measure for propositional logic satisfies dominance. -/
example {U : Type*} [DecidableEq U] :
    (drastic (Satisfiable (U := U))).Dominance Satisfiable Entails :=
  drastic_dominance satisfiable_insert_of_entails

/-- For propositional logic, some measure with the value `∞` satisfies consistency, dominance,
super-additivity and MI-separability. -/
example {U : Type*} [DecidableEq U] : ∃ I : Measure (Formula U), I.Consistency Satisfiable ∧
    I.Dominance Satisfiable Entails ∧ I.SuperAdditivity ∧ I.MISeparability Satisfiable :=
  -- Propositional logic is monotonic.
  exists_dominance_superAdditivity_miSeparability (fun _ _ h hsat ↦ hsat.mono h)
    satisfiable_insert_of_entails

end Inconsistency.Measure.Examples

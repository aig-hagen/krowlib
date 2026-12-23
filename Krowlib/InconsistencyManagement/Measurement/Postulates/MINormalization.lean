/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Krowlib.InconsistencyManagement.Measurement.Postulates.MISeparability
public import Krowlib.InconsistencyManagement.Measurement.Postulates.Normalization
public import Krowlib.InconsistencyManagement.Measurement.Postulates.SuperAdditivity
public import Krowlib.Logic.Propositional.Entailment

/-!
# The MI-normalization postulate

## Main definitions

* `Inconsistency.Measure.MINormalization I Con` (MN): minimal inconsistent sets have the value `1`.
  Thimm (2018), Section 4.

## Main results

* `Inconsistency.Measure.MINormalization.not_normalization_of_miSeparability`,
  `Inconsistency.Measure.MINormalization.not_normalization_of_superAdditivity`: MI-normalization and
  normalization are incompatible with MI-separability and with super-additivity.
  Thimm (2018), Theorem 1(7) and (8).

## Implementation notes

* Postulates are shown to be incompatible for propositional logic with two atoms, by a concrete
  knowledge base.

## References

* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

namespace Inconsistency.Measure

variable {α : Type*} (I : Measure α) (Con : Set α → Prop)

/-- `I` satisfies MI-normalization (MN): `I(M) = 1` for all `M ∈ MI(K)`. Thimm (2018), Section 4. -/
def MINormalization : Prop := ∀ K, ∀ M ∈ minInconsistent Con K, I M = 1

/-! ### Relations to other postulates -/

/-- MI-normalization, super-additivity and normalization are incompatible.
Thimm (2018), Theorem 1(8).

By the first two, the knowledge base `{a, ¬a, b, ¬b}` has at least the value `2`. -/
theorem MINormalization.not_normalization_of_superAdditivity {I : Measure (PL.Formula (Fin 2))}
    (hMN : I.MINormalization PL.Satisfiable) (hSA : I.SuperAdditivity) : ¬I.Normalization := by
  open PL PL.Formula in
  intro hNO
  let K : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0)}
  let K' : Finset (Formula (Fin 2)) := {atom 1, ∼(atom 1)}
  -- Both parts are minimal inconsistent, so they have the value `1`.
  have hK : I K = 1 := hMN K K (by decide +kernel)
  have hK' : I K' = 1 := hMN K' K' (by decide +kernel)
  -- They are disjoint, so their union has at least the value `1 + 1`, but at most `1`.
  have hle := (hSA K K' (by decide)).trans (hNO (K ∪ K'))
  rw [hK, hK'] at hle
  norm_num at hle

/-- MI-normalization, MI-separability and normalization are incompatible.
Thimm (2018), Theorem 1(7).

By the first two, the knowledge base `{a, ¬a, b, ¬b}` has the value `2`. -/
theorem MINormalization.not_normalization_of_miSeparability {I : Measure (PL.Formula (Fin 2))}
    (hMN : I.MINormalization PL.Satisfiable) (hMI : I.MISeparability PL.Satisfiable) :
    ¬I.Normalization := by
  open PL PL.Formula in
  intro hNO
  let K : Finset (Formula (Fin 2)) := {atom 0, ∼(atom 0)}
  let K' : Finset (Formula (Fin 2)) := {atom 1, ∼(atom 1)}
  -- Both parts are minimal inconsistent, so they have the value `1`.
  have hK : I K = 1 := hMN K K (by decide +kernel)
  have hK' : I K' = 1 := hMN K' K' (by decide +kernel)
  -- The minimal inconsistent subsets of the union are divided between the parts, so the union has
  -- the value `1 + 1`, but at most `1`.
  have hle := hNO (K ∪ K')
  rw [hMI.eq_add (by decide +kernel) (by decide +kernel), hK, hK'] at hle
  norm_num at hle

end Inconsistency.Measure

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Krowlib.InconsistencyManagement.Measurement.Postulates.Monotony

/-!
# The super-additivity postulate

## Main definitions

* `Inconsistency.Measure.SuperAdditivity I` (SA): the value of a disjoint union is at least the sum
  of the values. Thimm (2018), Section 4.

## Main results

* `Inconsistency.Measure.SuperAdditivity.monotony`: super-additivity implies monotony.
  Thimm (2018), Theorem 1(3).

## References

* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

namespace Inconsistency.Measure

variable {α : Type*} (I : Measure α)

/-- `I` satisfies super-additivity (SA): `I(K ∪ K') ≥ I(K) + I(K')` if `K ∩ K' = ∅`.
Thimm (2018), Section 4. -/
def SuperAdditivity [DecidableEq α] : Prop := ∀ K K', K ∩ K' = ∅ → I K + I K' ≤ I (K ∪ K')

variable {I}

/-! ### Relations to other postulates -/

/-- Super-additivity implies monotony. Thimm (2018), Theorem 1(3). -/
theorem SuperAdditivity.monotony [DecidableEq α] (h : I.SuperAdditivity) : I.Monotony := by
  intro K K' hKK'
  -- `K'` is the disjoint union of `K` and `K' \ K`.
  calc I K ≤ I K + I (K' \ K) := le_self_add
    _ ≤ I (K ∪ K' \ K) := h K (K' \ K) (Finset.inter_sdiff_self K K')
    _ = I K' := by rw [Finset.union_sdiff_of_subset hKK']

end Inconsistency.Measure

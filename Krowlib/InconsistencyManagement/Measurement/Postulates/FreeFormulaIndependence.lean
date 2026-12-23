/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Krowlib.InconsistencyManagement.Measurement.Basic

/-!
# The free-formula independence postulate

## Main definitions

* `Inconsistency.Measure.FreeFormulaIndependence I Con` (IN): removing a free formula does not
  change the value. Thimm (2018), Section 4.

## References

* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

namespace Inconsistency.Measure

variable {α : Type*} (I : Measure α) (Con : Set α → Prop)

/-- `I` satisfies free-formula independence (IN): `I(K) = I(K \ {φ})` for all free formulas `φ` of
`K`. Thimm (2018), Section 4. -/
def FreeFormulaIndependence [DecidableEq α] : Prop := ∀ K, ∀ φ ∈ free Con K, I K = I (K.erase φ)

end Inconsistency.Measure

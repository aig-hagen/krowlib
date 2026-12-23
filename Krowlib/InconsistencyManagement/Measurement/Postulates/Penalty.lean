/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Krowlib.InconsistencyManagement.Measurement.Basic

/-!
# The penalty postulate

## Main definitions

* `Inconsistency.Measure.Penalty I Con` (PY): removing a formula that is not free decreases the
  value. Thimm (2018), Section 4.

## References

* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

namespace Inconsistency.Measure

variable {α : Type*} (I : Measure α) (Con : Set α → Prop)

/-- `I` satisfies penalty (PY): `I(K) > I(K \ {φ})` for all formulas `φ` of `K` that are not free.
Thimm (2018), Section 4.

Deviation: `φ ∈ K` is implicit in Thimm (2018). Without it, no measure satisfies penalty, since
`K \ {φ} = K` if `φ ∉ K`. -/
def Penalty [DecidableEq α] : Prop := ∀ K, ∀ φ ∈ K, φ ∉ free Con K → I (K.erase φ) < I K

end Inconsistency.Measure

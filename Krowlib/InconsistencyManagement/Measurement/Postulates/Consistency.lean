/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Krowlib.InconsistencyManagement.Measurement.Basic

/-!
# The consistency postulate

## Main definitions

* `Inconsistency.Measure.Consistency I Con` (CO): exactly the consistent knowledge bases have the
  value `0`. Thimm (2018), Section 4.

## References

* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

namespace Inconsistency.Measure

variable {α : Type*} (I : Measure α) (Con : Set α → Prop)

/-- `I` satisfies consistency (CO): `I(K) = 0` iff `K` is consistent. Thimm (2018), Section 4. -/
def Consistency : Prop := ∀ K, I K = 0 ↔ Con K

end Inconsistency.Measure

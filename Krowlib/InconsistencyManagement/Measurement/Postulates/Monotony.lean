/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Krowlib.InconsistencyManagement.Measurement.Basic

/-!
# The monotony postulate

## Main definitions

* `Inconsistency.Measure.Monotony I` (MO): larger knowledge bases have larger values. Thimm (2018),
  Section 4.

## Implementation notes

* Monotony is Mathlib's `Monotone`. It has an own name so that all postulates are used in the same
  way. Since it is an `abbrev`, the results of Mathlib on monotone functions apply directly.

## References

* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

namespace Inconsistency.Measure

variable {α : Type*} (I : Measure α)

/-- `I` satisfies monotony (MO): if `K ⊆ K'`, then `I(K) ≤ I(K')`. Thimm (2018), Section 4. -/
abbrev Monotony : Prop := Monotone I

end Inconsistency.Measure

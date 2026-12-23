/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Krowlib.InconsistencyManagement.Measurement.Basic

/-!
# The normalization postulate

## Main definitions

* `Inconsistency.Measure.Normalization I` (NO): all values are at most `1`. Thimm (2018), Section 4.

## References

* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

namespace Inconsistency.Measure

variable {α : Type*} (I : Measure α)

/-- `I` satisfies normalization (NO): `0 ≤ I(K) ≤ 1`. Thimm (2018), Section 4.

Deviation: `0 ≤ I(K)` is omitted, since it holds for all values in `ℝ≥0∞`. -/
def Normalization : Prop := ∀ K, I K ≤ 1

end Inconsistency.Measure

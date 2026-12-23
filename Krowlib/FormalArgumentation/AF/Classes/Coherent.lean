/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Stable

/-!
# Coherent argumentation frameworks

## Main definitions

* `AF.IsCoherent F`: every preferred extension of `F` is stable. Dung (1995), Definition 31(1).

## Main results

* `AF.IsCoherent.exists_isStable`: a coherent AF has a stable extension.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U)

/-- `F` is coherent: each preferred extension of `F` is stable. Dung (1995), Definition 31(1). -/
def IsCoherent : Prop := ∀ E, F.IsPreferred E → F.IsStable E

variable {F}

/-- A coherent AF has a stable extension. Used for `AF.IsLimitedControversial.exists_isStable`. -/
theorem IsCoherent.exists_isStable (hcoh : F.IsCoherent) : ∃ E, F.IsStable E :=
  -- A preferred extension exists (Corollary 12), and it is stable.
  let ⟨E, hpr⟩ := F.exists_isPreferred
  ⟨E, hcoh E hpr⟩

end AF

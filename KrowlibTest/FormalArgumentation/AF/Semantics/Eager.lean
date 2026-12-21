/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.SemiStable

/-!
# Sanity checks for the eager extension

The framework `AF.Examples.caminada2` is also Caminada (2007), Figure 3.

## References

* M. Caminada, *Comparing two unique extension semantics for formal argumentation: ideal and eager*,
  BNAIC 2007.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The eager extension `{B, D}` is larger than the ideal extension `∅`.
Caminada (2007), Figure 3. -/
theorem caminada2_isEager_one_three_isIdeal_empty :
    caminada2.IsEager {1, 3} ∧ caminada2.IsIdeal ∅ := by
  -- Compare with every set of arguments.
  decide

end AF.Examples

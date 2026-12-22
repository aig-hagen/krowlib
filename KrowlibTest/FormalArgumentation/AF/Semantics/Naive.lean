/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Semantics.Naive

/-!
# Sanity checks for naive extensions

## Main definitions

* `AF.Examples.threeCycle`: the odd cycle `0 → 1 → 2 → 0`, van der Torre, Vesic (2018), Figure 1.

## References

* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
-/

@[expose] public section

namespace AF.Examples

/-- The odd cycle `0 → 1 → 2 → 0`. van der Torre, Vesic (2018), Figure 1, with the arguments
`a, b, c` numbered `0, 1, 2`. -/
abbrev threeCycle : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 2), (2, 0)})

/-- `{0}` is a naive extension of the cycle `0 → 1 → 2 → 0`: both other arguments are in conflict
with `0`. -/
theorem threeCycle_isNaive_zero : threeCycle.IsNaive {0} := by
  -- Compare with every set of arguments.
  decide

end AF.Examples

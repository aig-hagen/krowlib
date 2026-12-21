/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Complete
public import Krowlib.FormalArgumentation.AF.Semantics.Grounded

/-!
# Sanity checks for the grounded extension

On the chain `0 → 1 → 2` the grounded extension is `{0, 2}`; on the Nixon diamond `0 ⇄ 1` it is
empty (Dung's Example 22).
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The grounded extension of `0 → 1 → 2` is `{0, 2}`: `0` is unattacked, and it attacks the only
attacker `1` of `2`, so every fixed point of `Γ` contains both. -/
theorem chain_isGrounded_zero_two : chain.IsGrounded {0, 2} := by
  -- Compare with every set of arguments.
  decide

/-- The grounded extension of the Nixon diamond `0 ⇄ 1` is empty. Dung (1995), Example 22. -/
theorem twoCycle_isGrounded_empty : twoCycle.IsGrounded ∅ := by
  -- Compare with every set of arguments.
  decide

end AF.Examples

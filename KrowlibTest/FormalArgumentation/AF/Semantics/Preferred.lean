/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Complete
public import Krowlib.FormalArgumentation.AF.Semantics.Preferred

/-!
# Sanity checks for preferred extensions

The mutual attack `0 ⇄ 1` is Dung's Nixon diamond (Example 9): `{0}` is one of its two preferred
extensions, and `∅` is complete but not preferred (Theorem 25(1), "but not vice versa"). On the
chain `0 → 1 → 2`, `{0, 2}` is preferred. The exchange of Dung's Example 3 has the single preferred
extension of Example 8.

## Main definitions

* `AF.Examples.exchange`: the exchange between `I` and `A` of Dung (1995), Example 3.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- In the Nixon diamond `0 ⇄ 1`, `{0}` is a preferred extension: adding `1` would
create a conflict. Dung (1995), Example 9. -/
theorem twoCycle_isPreferred_zero : twoCycle.IsPreferred {0} := by
  -- Compare with every set of arguments.
  decide

/-- In the Nixon diamond, `∅` is complete but not preferred, so not every complete extension is
preferred. Dung (1995), Theorem 25(1), second half. -/
theorem twoCycle_isComplete_empty_not_isPreferred :
    twoCycle.IsComplete ∅ ∧ ¬twoCycle.IsPreferred ∅ := by
  -- Compare with every set of arguments.
  decide

/-- In `0 → 1 → 2`, `{0, 2}` is preferred: adding `1` would create a conflict with `0`. -/
theorem chain_isPreferred_zero_two : chain.IsPreferred {0, 2} := by
  -- Compare with every set of arguments.
  decide

/-- The exchange between `I` and `A`, with the arguments `i₁ = 0`, `i₂ = 1` and `a = 2`, and the
attacks `i₁ ⇄ a` and `i₂ → a`. Dung (1995), Example 3. -/
abbrev exchange : AF (Fin 3) := .ofList 3 [(0, 2), (2, 0), (1, 2)]

/-- The exchange has exactly one preferred extension, `{i₁, i₂}`. Dung (1995), Example 8. -/
theorem exchange_isPreferred_iff {E : Set (Fin 3)} : exchange.IsPreferred E ↔ E = {0, 1} := by
  -- `E` is a finite set, and there are only finitely many of them.
  lift E to Finset (Fin 3) using E.toFinite
  norm_cast
  -- Check every finite set.
  revert E
  decide

end AF.Examples

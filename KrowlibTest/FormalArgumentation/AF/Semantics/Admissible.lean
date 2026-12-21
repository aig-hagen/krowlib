/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Basic
public import Krowlib.FormalArgumentation.AF.Semantics.Admissible
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for conflict-freeness, defense and admissibility

On the chain `0 → 1 → 2` and the mutual attack `0 ⇄ 1` from
`KrowlibTest.FormalArgumentation.AF.Basic`, we check
that conflict-freeness, admissibility and `Γ` compute what the definitions intend.
-/

@[expose] public section

namespace AF.Examples

open Set

/-! ### The chain `0 → 1 → 2` -/

/-- `0` is unattacked and `0` attacks `2`'s only attacker, so `{0, 2}` is admissible. -/
theorem chain_isAdmissible_zero_two : chain.IsAdmissible {0, 2} := by
  -- Check the definition on the finite framework.
  decide

/-- `1` is attacked by the unattacked `0`, so `{1}` cannot defend itself. -/
theorem chain_not_isAdmissible_one : ¬chain.IsAdmissible {1} := by
  -- Check the definition on the finite framework.
  decide

/-- `{0, 1}` is not conflict-free, since `0` attacks `1`. -/
theorem chain_not_isConflictFree_zero_one : ¬chain.IsConflictFree {0, 1} := by
  -- Check the definition on the finite framework.
  decide

/-- `Γ(∅)` is the set of unattacked arguments: here just `0`. -/
theorem chain_defended_empty : chain.defended ∅ = {0} := by
  ext x
  fin_cases x <;> simp [Defends]

/-- `Γ({0}) = {0, 2}`: `0` defends `2` against `1`. -/
theorem chain_defended_zero : chain.defended {0} = {0, 2} := by
  ext x
  fin_cases x <;> simp [Defends]

/-! ### The mutual attack `0 ⇄ 1` -/

/-- In `0 ⇄ 1`, `a` attacks `b` iff `a ≠ b`. -/
theorem twoCycle_attacks_iff (a b : Fin 2) : twoCycle.Attacks a b ↔ a ≠ b := by
  -- Check every pair of arguments.
  revert a b
  decide

/-- Each side of the mutual attack defends itself. -/
theorem twoCycle_isAdmissible_zero : twoCycle.IsAdmissible {0} := by
  -- Check the definition on the finite framework.
  decide

/-- The set of both arguments is not conflict-free. -/
theorem twoCycle_not_isConflictFree_univ : ¬twoCycle.IsConflictFree univ := by
  -- Check the definition on the finite framework.
  decide

/-- Both arguments are attacked, so `Γ(∅)` is empty. -/
theorem twoCycle_defended_empty : twoCycle.defended ∅ = ∅ := by
  ext x
  fin_cases x <;> simp [Defends]

end AF.Examples

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Basic
public import Krowlib.FormalArgumentation.AF.Decidable
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for the basic AF notions

Small concrete frameworks over `Fin n` on which we check that attacks, `S⁺`, `S⁻`, range,
restriction and the lattice operations compute what the definitions intend.

## Main definitions

* `AF.Examples.chain`: the chain `0 → 1 → 2`.
* `AF.Examples.twoCycle`: the mutual attack `0 ⇄ 1`.
* `AF.Examples.lone`: a single argument `0` inside `Fin 2`, so `1` is not an argument. Used to
  check that definitions only quantify over arguments of the framework.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The chain `0 → 1 → 2`. -/
abbrev chain : AF (Fin 3) := .ofList 3 [(0, 1), (1, 2)]

/-- The mutual attack `0 ⇄ 1`. -/
abbrev twoCycle : AF (Fin 2) := .ofList 2 [(0, 1), (1, 0)]

/-- A single unattacked argument `0` in `Fin 2`; `1` is not an argument. -/
def lone : AF (Fin 2) where
  args := {0}
  att := ∅
  att_subset := by simp

/-- In `0 → 1 → 2`, `{0}` attacks only `1`. -/
theorem chain_attacked_zero : ({0} : Set (Fin 3))⁺_chain = {1} := by
  ext x; fin_cases x <;> simp

/-- In `0 → 1 → 2`, only `0` attacks `{1}`. -/
theorem chain_attackers_one : ({1} : Set (Fin 3))⁻_chain = {0} := by
  ext x; fin_cases x <;> simp

/-- In `0 → 1 → 2`, the range of `{0}` is `{0, 1}`. -/
theorem chain_range_zero : ({0} : Set (Fin 3))⊕_chain = {0, 1} := by
  ext x; fin_cases x <;> simp

/-- Restricting `0 → 1 → 2` to `{1, 2}` keeps exactly the attack `1 → 2`. -/
theorem chain_restrict_attacks (a b : Fin 3) :
    (chain ↓ {1, 2}).Attacks a b ↔ a = 1 ∧ b = 2 := by
  fin_cases a <;> fin_cases b <;> simp

/-- In `0 ⇄ 1`, `{0}` attacks only `1`. -/
theorem twoCycle_attacked_zero : ({0} : Set (Fin 2))⁺_twoCycle = {1} := by
  ext x; fin_cases x <;> simp

/-- The union of `0 → 1` and `1 → 0` is the mutual attack. -/
theorem sup_eq_twoCycle :
    (⟨univ, {(0, 1)}, by simp⟩ ⊔ ⟨univ, {(1, 0)}, by simp⟩ : AF (Fin 2)) = twoCycle := by
  ext x
  · -- Both sides have all arguments.
    simp
  · -- The attacks of the union are `0 → 1` and `1 → 0`.
    simp [ofList, or_comm]

end AF.Examples

/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for the basic AF notions

Small concrete frameworks over `Fin n` on which we check that attacks, `S⁺`, `S⁻`, range,
restriction, reduct and the lattice operations compute what the definitions intend.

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
def chain : AF (Fin 3) where
  args := univ
  att := {(0, 1), (1, 2)}
  att_subset := by simp

/-- The mutual attack `0 ⇄ 1`. -/
def twoCycle : AF (Fin 2) where
  args := univ
  att := {(0, 1), (1, 0)}
  att_subset := by simp

/-- A single unattacked argument `0` in `Fin 2`; `1` is not an argument. -/
def lone : AF (Fin 2) where
  args := {0}
  att := ∅
  att_subset := by simp

@[simp] theorem chain_args : chain.args = univ := rfl

theorem chain_attacks_iff (a b : Fin 3) :
    chain.Attacks a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by
  simp [chain, attacks_iff]

theorem chain_attacked_zero : ({0} : Set (Fin 3))⁺_chain = {1} := by
  ext x; fin_cases x <;> simp [chain_attacks_iff]

theorem chain_attackers_one : ({1} : Set (Fin 3))⁻_chain = {0} := by
  ext x; fin_cases x <;> simp [chain_attacks_iff]

theorem chain_range_zero : ({0} : Set (Fin 3))⊕_chain = {0, 1} := by
  ext x; fin_cases x <;> simp [chain_attacks_iff]

/-- In `0 → 1 → 2`, removing the range `{0, 1}` of `{0}` leaves only `2`, unattacked. -/
theorem chain_reduct_zero : chain ^ {0} = ⟨{2}, ∅, by simp⟩ := by
  ext x
  · fin_cases x <;> simp [chain_args, chain_attacks_iff]
  · obtain ⟨a, b⟩ := x
    simp only [reduct, restrict_att, mem_inter_iff, mem_prod, mem_compl_iff, mem_range,
      mem_singleton_iff, exists_eq_left, mem_empty_iff_false, iff_false, ← attacks_iff]
    fin_cases a <;> fin_cases b <;> simp [chain_attacks_iff]

/-- Restricting `0 → 1 → 2` to `{1, 2}` keeps exactly the attack `1 → 2`. -/
theorem chain_restrict_attacks (a b : Fin 3) :
    (chain ↓ {1, 2}).Attacks a b ↔ a = 1 ∧ b = 2 := by
  fin_cases a <;> fin_cases b <;> simp [chain_attacks_iff]

theorem twoCycle_attacked_zero : ({0} : Set (Fin 2))⁺_twoCycle = {1} := by
  ext x; fin_cases x <;> simp [twoCycle, attacks_iff]

/-- The union of `0 → 1` and `1 → 0` is the mutual attack. -/
theorem sup_eq_twoCycle :
    (⟨univ, {(0, 1)}, by simp⟩ ⊔ ⟨univ, {(1, 0)}, by simp⟩ : AF (Fin 2)) = twoCycle := by
  ext x
  · simp [twoCycle]
  · simp [twoCycle, or_comm]

end AF.Examples

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Basic
public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Reduct
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for the reduct

The reduct computes what the definition intends on a small concrete framework.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- In `0 → 1 → 2`, removing the range `{0, 1}` of `{0}` leaves only `2`, unattacked. -/
theorem chain_reduct_zero : chain ^ {0} = ⟨{2}, ∅, by simp⟩ := by
  ext x
  · fin_cases x <;> simp
  · obtain ⟨a, b⟩ := x
    simp only [reduct, restrict_att, mem_inter_iff, mem_prod, mem_compl_iff, mem_range,
      mem_singleton_iff, exists_eq_left, mem_empty_iff_false, iff_false, ← attacks_iff]
    fin_cases a <;> fin_cases b <;> simp

/-- In the `{0}`-reduct of `0 → 1 → 2`, `{2}` is the only stable extension. -/
theorem chain_reduct_zero_isStable_iff {E : Set (Fin 3)} :
    (chain ^ ({0} : Set (Fin 3))).IsStable E ↔ E = {2} := by
  -- Check every set of arguments.
  decide +revert

end AF.Examples

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Naive
public import Krowlib.FormalArgumentation.AF.Principles.Reinstatement
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for the reinstatement and CF-reinstatement principles

CF-reinstatement does not imply reinstatement.

## References

* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
-/

@[expose] public section

namespace AF.Examples

open Set

/-- Naive semantics satisfies CF-reinstatement but not reinstatement: in the cycle
`0 → 1 → 2 → 0`, `{0}` is maximal conflict-free and defends `2`, which attacks `0`.
van der Torre, Vesic (2018), Figure 1. -/
theorem naive_cfReinstatement_not_reinstatement :
    (Semantics.naive : Semantics (Fin 3)).CFReinstatement ∧
      ¬(Semantics.naive : Semantics (Fin 3)).Reinstatement := by
  constructor
  · rintro F E hE a - ⟨-, hcf⟩
    exact hE.le_of_ge hcf subset_union_left (mem_union_right E rfl)
  · intro h
    have h2 := h threeCycle {0} threeCycle_isNaive_zero 2 (mem_univ 2)
      (by simp [Defends])
    simp at h2

end AF.Examples

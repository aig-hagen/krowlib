/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Admissible
public import Krowlib.FormalArgumentation.AF.Principles.Reinstatement
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for the reinstatement and CF-reinstatement principles

CF-reinstatement does not imply reinstatement.

## Main definitions

* `AF.Examples.threeCycle`: the odd cycle `0 → 1 → 2 → 0`, van der Torre, Vesic (2018), Figure 1.
* `AF.Examples.naive`: the semantics of maximal conflict-free sets, van der Torre, Vesic (2018),
  Definition 3.7.

## References

* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The odd cycle `0 → 1 → 2 → 0`. van der Torre, Vesic (2018), Figure 1, with the arguments
`a, b, c` numbered `0, 1, 2`. -/
def threeCycle : AF (Fin 3) where
  args := univ
  att := {(0, 1), (1, 2), (2, 0)}
  att_subset := by simp

/-- The attacks of the odd cycle are `0 → 1`, `1 → 2` and `2 → 0`. -/
theorem threeCycle_attacks_iff (a b : Fin 3) :
    threeCycle.Attacks a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  simp [threeCycle, attacks_iff]

/-- The semantics of maximal conflict-free sets. van der Torre, Vesic (2018), Definition 3.7. -/
def naive {U : Type*} : Semantics U where
  extensions F := {E | Maximal F.IsConflictFree E}
  subset_args _ _ h := h.prop.subset_args

/-- `{0}` is a maximal conflict-free set of the cycle `0 → 1 → 2 → 0`. -/
theorem threeCycle_naive_zero : {0} ∈ naive threeCycle := by
  refine ⟨⟨subset_univ _, by simp [threeCycle_attacks_iff]⟩, fun T hT h0T x hx ↦ ?_⟩
  have h0 : (0 : Fin 3) ∈ T := h0T rfl
  fin_cases x
  · rfl
  · exact absurd (by simp [threeCycle_attacks_iff]) (hT.not_attacks 0 h0 1 hx)
  · exact absurd (by simp [threeCycle_attacks_iff]) (hT.not_attacks 2 hx 0 h0)

/-- Naive semantics satisfies CF-reinstatement but not reinstatement: in the cycle
`0 → 1 → 2 → 0`, `{0}` is maximal conflict-free and defends `2`, which attacks `0`.
van der Torre, Vesic (2018), Figure 1. -/
theorem naive_cfReinstatement_not_reinstatement :
    (naive : Semantics (Fin 3)).CFReinstatement ∧ ¬(naive : Semantics (Fin 3)).Reinstatement := by
  constructor
  · rintro F E hE a - ⟨-, hcf⟩
    exact hE.le_of_ge hcf subset_union_left (mem_union_right E rfl)
  · intro h
    have h2 := h threeCycle {0} threeCycle_naive_zero 2 (mem_univ 2)
      (by simp [Defends, threeCycle_attacks_iff])
    simp at h2

end AF.Examples

/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Principles.Reinstatement
public import Krowlib.FormalArgumentation.AF.Principles.Modularization
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for the modularization principle

Naive semantics violates modularization.

## References

* R. Baumann, G. Brewka, M. Ulbricht, *Shedding new light on the foundations of abstract
  argumentation: Modularization and weak admissibility*, Artificial Intelligence 310 (2022).
-/

@[expose] public section

namespace AF.Examples

open Set

/-- Naive semantics does not satisfy modularization: in the cycle `0 → 1 → 2 → 0`, `{0}` is naive
and `{2}` is naive in the `{0}`-reduct, but `2` attacks `0`.
Baumann, Brewka, Ulbricht (2022), Example 6.5, with the arguments `a₁, a₂, a₃` numbered
`0, 1, 2`. -/
theorem naive_not_modularization : ¬(naive : Semantics (Fin 3)).Modularization := by
  intro h
  have huniv : threeCycle.args = univ := rfl
  have hargs : (threeCycle ^ ({0} : Set (Fin 3))).args = {2} := by
    ext x; fin_cases x <;> simp [threeCycle_attacks_iff, huniv]
  have h2 : Maximal (threeCycle ^ ({0} : Set (Fin 3))).IsConflictFree {2} :=
    ⟨⟨hargs.ge, by simp [threeCycle_attacks_iff]⟩, fun T hT _ ↦ hT.subset_args.trans hargs.le⟩
  exact (h threeCycle {0} threeCycle_naive_zero {2} h2).prop.not_attacks 2 (by simp) 0 (by simp)
    (by simp [threeCycle_attacks_iff])

end AF.Examples

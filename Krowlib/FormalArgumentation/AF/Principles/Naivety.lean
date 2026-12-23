/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Semantics.Relations

/-!
# The naivety principle

## Main definitions

* `AF.Semantics.Naivety σ`: every extension is a naive extension.
  van der Torre, Vesic (2018), Principle 6.

## Main results

* `AF.Semantics.Naivety.of_le`: naivety carries over to every semantics with fewer extensions.
* Naive, stage and stable semantics satisfy naivety. van der Torre, Vesic (2018), Table 1.
* Grounded, semi-stable, preferred, complete, ideal, eager, admissible and strongly admissible
  semantics do not satisfy naivety. van der Torre, Vesic (2018), Table 1, except for admissible
  and strongly admissible semantics.

## References

* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
-/

@[expose] public section

open Set

namespace AF.Semantics

variable {U : Type*} (σ : Semantics U)

/-! ### Definition -/

/-- `σ` satisfies the naivety principle: every extension is a naive extension, i.e. a maximal
conflict-free set. van der Torre, Vesic (2018), Principle 6. -/
def Naivety : Prop := ∀ F, ∀ E ∈ σ F, F.IsNaive E

variable {σ}

/-! ### Semantics satisfying naivety -/

/-- If every `σ`-extension is a `τ`-extension and `τ` satisfies naivety, then so does `σ`. -/
theorem Naivety.of_le {τ : Semantics U} (hτ : τ.Naivety) (h : σ ≤ τ) : σ.Naivety :=
  fun F E hE ↦ hτ F E (h F hE)

/-- Naive semantics satisfies naivety. van der Torre, Vesic (2018), Table 1. -/
theorem naive_naivety : (naive : Semantics U).Naivety :=
  -- Holds by definition.
  fun _ _ hna ↦ hna

/-- Stage semantics satisfies naivety. van der Torre, Vesic (2018), Table 1. -/
theorem stage_naivety : (stage : Semantics U).Naivety :=
  naive_naivety.of_le stage_le_naive

/-- Stable semantics satisfies naivety. van der Torre, Vesic (2018), Table 1. -/
theorem stable_naivety : (stable : Semantics U).Naivety :=
  stage_naivety.of_le stable_le_stage

/-! ### Semantics not satisfying naivety -/

/-- Grounded semantics does not satisfy naivety: in the cycle `0 → 1 → 2 → 0`, `∅` is the grounded
extension, but it is not naive. van der Torre, Vesic (2018), Table 1.

The paper gives no counterexample. -/
theorem grounded_not_naivety : ¬(grounded : Semantics (Fin 3)).Naivety := by
  intro h
  -- The cycle `0 → 1 → 2 → 0`.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 2), (2, 0)})
  have hgr : F.IsGrounded ∅ := by decide
  have hna : ¬F.IsNaive ∅ := by decide
  exact hna (h _ ∅ hgr)

/-- Semi-stable semantics does not satisfy naivety: in the cycle `0 → 1 → 2 → 0`, `∅` is a
semi-stable extension, but it is not naive. van der Torre, Vesic (2018), Table 1.

The paper gives no counterexample. -/
theorem semiStable_not_naivety : ¬(semiStable : Semantics (Fin 3)).Naivety := by
  intro h
  -- The cycle `0 → 1 → 2 → 0`.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 2), (2, 0)})
  have hss : F.IsSemiStable ∅ := by decide
  have hna : ¬F.IsNaive ∅ := by decide
  exact hna (h _ ∅ hss)

/-- Ideal semantics does not satisfy naivety: in the cycle `0 → 1 → 2 → 0`, `∅` is the ideal
extension, but it is not naive. van der Torre, Vesic (2018), Table 1. -/
theorem ideal_not_naivety : ¬(ideal : Semantics (Fin 3)).Naivety := by
  intro h
  -- The cycle `0 → 1 → 2 → 0`.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 2), (2, 0)})
  have hid : F.IsIdeal ∅ := by decide
  have hna : ¬F.IsNaive ∅ := by decide
  exact hna (h _ ∅ hid)

/-- Eager semantics does not satisfy naivety: in the cycle `0 → 1 → 2 → 0`, `∅` is the eager
extension, but it is not naive. van der Torre, Vesic (2018), Table 1. -/
theorem eager_not_naivety : ¬(eager : Semantics (Fin 3)).Naivety := by
  intro h
  -- The cycle `0 → 1 → 2 → 0`.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 2), (2, 0)})
  have hea : F.IsEager ∅ := by decide
  have hna : ¬F.IsNaive ∅ := by decide
  exact hna (h _ ∅ hea)

/-- Preferred semantics does not satisfy naivety: otherwise semi-stable semantics would satisfy it
too. van der Torre, Vesic (2018), Table 1. -/
theorem preferred_not_naivety : ¬(preferred : Semantics (Fin 3)).Naivety :=
  fun h ↦ semiStable_not_naivety (h.of_le semiStable_le_preferred)

/-- Complete semantics does not satisfy naivety: otherwise preferred semantics would satisfy it too.
van der Torre, Vesic (2018), Table 1. -/
theorem complete_not_naivety : ¬(complete : Semantics (Fin 3)).Naivety :=
  fun h ↦ preferred_not_naivety (h.of_le preferred_le_complete)

/-- Admissible semantics does not satisfy naivety: otherwise complete semantics would satisfy it
too. -/
theorem admissible_not_naivety : ¬(admissible : Semantics (Fin 3)).Naivety :=
  fun h ↦ complete_not_naivety (h.of_le complete_le_admissible)

/-- Strongly admissible semantics does not satisfy naivety: otherwise grounded semantics would
satisfy it too, since the grounded extension is strongly admissible. -/
theorem stronglyAdmissible_not_naivety : ¬(stronglyAdmissible : Semantics (Fin 3)).Naivety :=
  fun h ↦ grounded_not_naivety (h.of_le grounded_le_stronglyAdmissible)

end AF.Semantics

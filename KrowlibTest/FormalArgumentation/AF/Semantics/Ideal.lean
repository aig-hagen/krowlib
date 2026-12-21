/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable

/-!
# Sanity checks for the ideal extension

The two frameworks from Dung, Mancarella, Toni (2007), Example 2.1, with the arguments
`a, b, c, …` numbered `0, 1, 2, …`.

## Main definitions

* `AF.Examples.dmt1`: the first framework, whose ideal extension is larger than the grounded one.
* `AF.Examples.dmt2`: the second framework, whose ideal extension is smaller than the intersection
  of the preferred extensions.

## References

* P. M. Dung, P. Mancarella, F. Toni, *Computing ideal sceptical argumentation*, Artificial
  Intelligence 171 (2007).
-/

@[expose] public section

namespace AF.Examples

open Set

/-! ### The first framework: ideal and grounded extension differ -/

/-- `a = 0, b = 1, c = 2, d = 3` with attacks `a → a`, `a ⇄ b` and `c ⇄ d`.
Dung, Mancarella, Toni (2007), Example 2.1. -/
abbrev dmt1 : AF (Fin 4) := .ofList 4 [(0, 0), (0, 1), (1, 0), (2, 3), (3, 2)]

/-- The ideal extension `{b}` is larger than the grounded extension `∅`.
Dung, Mancarella, Toni (2007), Example 2.1. -/
theorem dmt1_isIdeal_one_isGrounded_empty : dmt1.IsIdeal {1} ∧ dmt1.IsGrounded ∅ := by
  -- Compare with every set of arguments.
  decide

/-! ### The second framework: the intersection of the preferred extensions is not admissible -/

/-- `a = 0, …, f = 5` with the attacks of `dmt1` and `c → e`, `d → e`, `e → f`.
Dung, Mancarella, Toni (2007), Example 2.1. -/
abbrev dmt2 : AF (Fin 6) :=
  .ofList 6 [(0, 0), (0, 1), (1, 0), (2, 3), (3, 2), (2, 4), (3, 4), (4, 5)]

/-- The ideal extension is `{b}`. Dung, Mancarella, Toni (2007), Example 2.1. -/
theorem dmt2_isIdeal_one : dmt2.IsIdeal {1} := by
  -- Compare with every set of arguments.
  decide

/-- The intersection of the preferred extensions is `{b, f}`, so it is strictly larger than the
ideal extension `{b}`. Dung, Mancarella, Toni (2007), Example 2.1. -/
theorem dmt2_sInter_isPreferred : ⋂₀ {P | dmt2.IsPreferred P} = {1, 5} := by
  apply Subset.antisymm
  · -- "⊆": `{b, d, f}` and `{b, c, f}` are preferred, and only `b` and `f` are in both.
    intro a ha
    have h₁ : a ∈ ({1, 3, 5} : Set (Fin 6)) := ha {1, 3, 5} (by decide)
    have h₂ : a ∈ ({1, 2, 5} : Set (Fin 6)) := ha {1, 2, 5} (by decide)
    clear ha
    revert a
    decide
  · -- "⊇": every preferred extension contains `b` and `f`. Check every finite set.
    have h : ∀ P : Finset (Fin 6), dmt2.IsPreferred P →
        ∀ a ∈ ({1, 5} : Set (Fin 6)), a ∈ (P : Set (Fin 6)) := by decide
    refine subset_sInter fun P hP ↦ ?_
    lift P to Finset (Fin 6) using P.toFinite
    exact h P hP

end AF.Examples

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.SecondOrder.FromFirstOrder
public import Krowlib.Logic.SecondOrder.Infinity

/-!
# Sanity checks for second-order logic

Leibniz equality, the infinity axiom on concrete structures over the empty signature, the
fragments, and the embedding of first-order logic.
-/

@[expose] public section

namespace SOL.Examples

open FirstOrder FirstOrder.Language SOL.Formula

/-- `∀x ∀y (x ≐ y ⇔ x = y)`, with `≐` Leibniz equality, holds in every structure. -/
def leibnizIsEq (L : Language.{0, 0}) : Sentence L :=
  all (all (leibniz &0 &1 ⇔ equal &0 &1))

/-- `leibnizIsEq L` holds in every `L`-structure. -/
example (L : Language.{0, 0}) (M : Type) [L.Structure M] : (leibnizIsEq L).Realize M := by
  -- By `realize_leibniz`, for all `x`, `y` the two sides of `⇔` both say `x = y`.
  simp [Sentence.Realize, leibnizIsEq, realize_leibniz]

/-- ℕ is infinite, so it satisfies the infinity axiom. -/
example : letI := Language.emptyStructure (M := ℕ)
    (Sentence.infinite Language.empty).Realize ℕ := by
  -- Use the unique structure of the empty signature on `ℕ`.
  let := Language.emptyStructure (M := ℕ)
  -- `ℕ` is infinite, so the axiom holds by `realize_infinite_iff`.
  exact Sentence.realize_infinite_iff.2 inferInstance

/-- `Fin 3` is finite, so it does not satisfy the infinity axiom. -/
example : letI := Language.emptyStructure (M := Fin 3)
    ¬(Sentence.infinite Language.empty).Realize (Fin 3) := by
  -- Use the unique structure of the empty signature on `Fin 3`.
  let := Language.emptyStructure (M := Fin 3)
  -- By `realize_infinite_iff` the axiom holds iff `Fin 3` is infinite.
  rw [Sentence.realize_infinite_iff]
  -- But `Fin 3` is finite.
  exact not_infinite_iff_finite.2 inferInstance

/-- The infinity axiom is existential second-order (Σ¹₁). -/
example (L : Language) : (Sentence.infinite L).IsExistential :=
  -- It is `∃F` applied to a formula without second-order quantifiers.
  .ex₂ (.firstOrder (by simp))

/-- The infinity axiom is not monadic. -/
example (L : Language) : ¬(Sentence.infinite L).IsMonadic := by
  -- It quantifies over a binary relation, and `2 ≤ 1` fails.
  simp [Sentence.infinite, ex₂, IsMonadic]

/-- Leibniz equality is not first-order (it is monadic, by `isMonadic_leibniz`). -/
example (L : Language) : ¬(leibniz &0 &1 : Formula L Empty 2 []).IsFirstOrder :=
  -- It starts with a second-order quantifier, for which `IsFirstOrder` is `False`.
  id

/-- The embedding of a first-order sentence is first-order and has the same truth value. -/
example (L : Language) (φ : L.Sentence) (M : Type*) [L.Structure M] :
    (Sentence.ofSentence φ).Realize M ↔ M ⊨ φ :=
  -- This is `realize_ofSentence`.
  Sentence.realize_ofSentence φ M

end SOL.Examples

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Mathlib.ModelTheory.Satisfiability

/-!
# First-order logic

krowlib uses Mathlib's formalization of first-order logic (`Mathlib.ModelTheory`) and does not
define its own. This file fixes how krowlib uses it; the other files in `Logic/FirstOrder/` add
translations into first-order logic.

## Mathlib's definitions used in krowlib

* `FirstOrder.Language`: a signature, with function symbols `L.Functions n` and relation symbols
  `L.Relations n` for each arity `n`.
* `L.Structure M`: an `L`-structure on the type `M` (a type class), with `funMap` and `RelMap`.
* `L.BoundedFormula α n`: formulas with free variables in `α` and `n` further variables bound by
  enclosing quantifiers (de Bruijn levels: `∀'` binds the variable `Fin.last n`).
  `L.Formula α := L.BoundedFormula α 0` and `L.Sentence := L.Formula Empty`.
* `φ.Realize v xs`, `M ⊨ φ`: satisfaction of a bounded formula, and truth of a sentence.
* `L.Theory := Set L.Sentence`; `M ⊨ T` (`T.Model M`): `M` is a model of `T`.
* `T.IsSatisfiable`: `T` has a nonempty model. `T ⊨ᵇ φ`: every nonempty model of `T` satisfies
  `φ` under every assignment.
* `T.IsSemanticallyEquivalent φ ψ`: `φ` and `ψ` agree in every model of `T`.

Results available in Mathlib include compactness (`FirstOrder.Language.Theory.isSatisfiable_iff_
isFinitelySatisfiable`) and the Löwenheim–Skolem theorems.

## Conventions

* Signatures `L`; structures `M`, `N`; theories `T`; formulas `φ`, `ψ`; assignments `v` for the
  free variables and `xs` for the bound variables in scope, as in Mathlib.
* The notation of Mathlib is used after `open FirstOrder`: `∼φ`, `φ ⟹ ψ`, `φ ⇔ ψ`, `φ ⊓ ψ`,
  `φ ⊔ ψ`, `∀' φ`, `∃' φ`, `t₁ =' t₂`, `&i` for the bound variable `i`.

## Implementation notes

* Models of theories are nonempty (Mathlib's convention), so `∀x φ → ∃x φ` is valid.
* Mathlib's `T ⊨ᵇ φ` quantifies over models in the universe `max u v` of the signature `L`. By
  the downward Löwenheim–Skolem theorem this is no restriction in first-order logic.

## References

* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press (2001),
  Chapter 2.
-/

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Propositional.Entailment
import Mathlib.Data.Fin.VecNotation

/-!
# Sanity checks for propositional logic

Truth tables, entailment and equivalence on formulas over `Fin 2`, checked with `decide` through
the Boolean evaluator, and a few entailments proved from the definitions.
-/

@[expose] public section

namespace PL.Examples

open PL PL.Formula

/-- The atom `p`. -/
abbrev p : Formula (Fin 2) := atom 0

/-- The atom `q`. -/
abbrev q : Formula (Fin 2) := atom 1

/-! ### Satisfaction -/

/-- `{p}` makes `p` true and `q` false. -/
example : ({0} : Set (Fin 2)) ⊨ p ⊓ ∼q := by
  -- `0 ∈ {0}` and `1 ∉ {0}`.
  simp

/-- `{q}` makes `p` false and `q` true, so it falsifies `p ⊔ ∼q`. -/
example : ¬({1} : Set (Fin 2)) ⊨ p ⊔ ∼q := by
  -- `0 ∉ {1}` and `1 ∈ {1}`.
  simp

/-- The valuation making `p` true and `q` false evaluates `p ⟹ q` to `false`. -/
example : Formula.eval ![true, false] (p ⟹ q) = false :=
  -- The evaluator computes `!true || false = false`.
  rfl

/-! ### Validity, satisfiability and equivalence by truth tables -/

-- All examples in this section are checked by `decide`, which evaluates the formulas under all
-- four valuations of `p` and `q` (the instances in `Entailment.lean`).

/-- Excluded middle is a tautology. -/
example : (p ⊔ ∼p).Valid := by decide

/-- Peirce's law is a tautology. -/
example : (((p ⟹ q) ⟹ p) ⟹ p).Valid := by decide

/-- An atom is not valid. -/
example : ¬p.Valid := by decide

/-- A contradiction is not satisfiable. -/
example : ¬Satisfiable {p ⊓ ∼p} := by decide

/-- `p ⊓ ∼q` is satisfiable. -/
example : Satisfiable {p ⊓ ∼q} := by decide

/-- De Morgan's law. -/
example : ∼(p ⊓ q) ≡ ∼p ⊔ ∼q := by decide

/-- Contraposition. -/
example : (p ⟹ q) ≡ (∼q ⟹ ∼p) := by decide

/-- Material implication. -/
example : (p ⟹ q) ≡ ∼p ⊔ q := by decide

/-- An implication is not equivalent to its converse. -/
example : ¬(p ⟹ q) ≡ (q ⟹ p) := by decide

/-! ### Entailment -/

/-- Modus ponens. -/
example : ({p, p ⟹ q} : Set (Formula (Fin 2))) ⊫ q := fun _ hI ↦
  -- A model satisfies `p ⟹ q` and `p`, both members of the premises; so it satisfies `q`.
  satisfies_imp.1 (hI (p ⟹ q) (by simp)) (hI p (by simp))

/-- The premises of modus ponens are satisfiable, so the entailment above is not vacuous. -/
example : Satisfiable ({p, p ⟹ q} : Set (Formula (Fin 2))) :=
  -- The interpretation making all atoms true satisfies `p` and `p ⟹ q`.
  ⟨Set.univ, by simp⟩

/-- Entailment from an inconsistent set is trivial. -/
example : ({p, ∼p} : Set (Formula (Fin 2))) ⊫ q :=
  -- `{p, ∼p}` has no model: a model would satisfy both `p` and `∼p`.
  entails_of_not_satisfiable fun ⟨_, hI⟩ ↦ (hI (∼p) (by simp)) (hI p (by simp))

/-- `p` does not entail `q`: the interpretation `{0}` is a countermodel. -/
example : ¬({p} : Set (Formula (Fin 2))) ⊫ q := fun h ↦ by
  -- `{0}` is a model of `{p}`, so the entailment would make `q` true in it, but `1 ∉ {0}`.
  simpa using h {0} (by simp)

/-- Substitution: replacing `p` by `q` in the tautology `p ⊔ ∼p` gives a tautology. -/
example : ((p ⊔ ∼p).subst fun _ ↦ q).Valid := by decide

end PL.Examples

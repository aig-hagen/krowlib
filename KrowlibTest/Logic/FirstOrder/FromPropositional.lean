/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.FirstOrder.FromPropositional

/-!
# Sanity checks for the translation of propositional into first-order logic
-/

@[expose] public section

namespace PL.Examples

open FirstOrder FirstOrder.Language PL.Formula

/-- The translation of an atom is the corresponding nullary relation. -/
example (p : Fin 2) :
    (atom p).toSentence = (atomSymbol p).boundedFormula (Fin.elim0 : Fin 0 → _) :=
  -- Holds by definition of `toSentence`.
  rfl

/-- Modus ponens, transferred to first-order logic through the translation. -/
example : toTheory ({atom 0, atom 0 ⟹ atom 1} : Set (Formula (Fin 2))) ⊨ᵇ
    (atom 1 : Formula (Fin 2)).toSentence :=
  -- Transfer the propositional modus ponens: a model satisfies `p ⟹ q` and `p`, hence `q`.
  entails_iff_models_toSentence.1 fun _ hI ↦
    satisfies_imp.1 (hI (atom 0 ⟹ atom 1) (by simp)) (hI (atom 0) (by simp))

/-- A first-order model of the translation of `{p}` on the one-point domain. -/
example : (toTheory ({atom 0} : Set (Formula (Fin 2)))).IsSatisfiable :=
  -- Transfer satisfiability of `{p}`, witnessed by the interpretation `{0}`.
  satisfiable_iff_isSatisfiable_toSentence.1 ⟨{0}, by simp⟩

end PL.Examples

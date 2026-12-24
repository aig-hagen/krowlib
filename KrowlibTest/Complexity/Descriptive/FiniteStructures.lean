/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Complexity.Descriptive.FiniteStructures

/-! # Tests for problems on finite structures

Over the signature with one unary relation symbol: "some element is marked" is definable in FO, and
"element 0 is marked" is not closed under isomorphism, so it is not even definable in SO.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace FinStruct.Examples

/-- One unary relation symbol. -/
inductive MarkRel : ℕ → Type
  /-- The symbol for the marked elements. -/
  | mark : MarkRel 1

/-- The signature with one unary relation symbol. -/
def markLang : Language.{0, 0} := ⟨fun _ ↦ Empty, MarkRel⟩

/-- The relation symbol, as a symbol of the signature. -/
def mark : markLang.Relations 1 := MarkRel.mark

/-- The structure on two elements in which exactly the element `i` is marked. -/
def marked (i : Fin 2) : FinStruct markLang where
  card := 2
  card_pos := by decide
  str := { funMap := fun f ↦ f.elim, RelMap := fun R x ↦ match R with | .mark => x 0 = i }

/-- Exchanging the two elements is an isomorphism between the two structures. -/
def swapEquiv : (marked 0).Dom ≃[markLang] (marked 1).Dom where
  toEquiv := (Equiv.swap 0 1 : Fin 2 ≃ Fin 2)
  -- There are no function symbols.
  map_fun' f := f.elim
  -- An element is 0 iff its image is 1.
  map_rel' R x := by
    cases R
    -- Check this for both elements.
    have h : ∀ a : Fin 2, Equiv.swap (0 : Fin 2) 1 a = 1 ↔ a = 0 := by decide
    exact h (x 0)

/-- The problem "element 0 is marked". -/
def zeroMarked : Set (FinStruct markLang) :=
  {A | A.str.RelMap mark fun _ ↦ ⟨0, A.card_pos⟩}

/-- It contains one of the two isomorphic structures, and not the other one. -/
theorem not_isoClosed_zeroMarked : ¬ IsoClosed zeroMarked := by
  intro h
  -- In `marked 0` the element 0 is marked, so it would be marked in `marked 1` as well.
  have h₁ : marked 1 ∈ zeroMarked := h ⟨swapEquiv⟩ (show (0 : Fin 2) = 0 from rfl)
  exact absurd (show (0 : Fin 2) = 1 from h₁) (by decide)

/-- So it is not definable in second-order logic. -/
example : zeroMarked ∉ SO markLang :=
  -- Definable problems are closed under isomorphism.
  fun h ↦ not_isoClosed_zeroMarked (isoClosed_of_mem_SO h)

/-- The problem "some element is marked". -/
def someMarked : Set (FinStruct markLang) := {A | ∃ a : A.Dom, Structure.RelMap mark ![a]}

/-- It is definable in FO. -/
theorem someMarked_mem_FO : someMarked ∈ FO markLang := by
  -- The sentence is `∃x mark(x)`.
  refine ⟨∃' mark.boundedFormula₁ (&0), ?_⟩
  -- By the semantics of the sentence, it says the same.
  ext A
  simp [someMarked, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₁, Fin.snoc]

/-- So it is definable in ESO and in SO as well. -/
example : someMarked ∈ ESO markLang ∧ someMarked ∈ SO markLang :=
  -- These are the inclusions between the classes.
  ⟨FO_subset_ESO someMarked_mem_FO, ESO_subset_SO (FO_subset_ESO someMarked_mem_FO)⟩

end FinStruct.Examples

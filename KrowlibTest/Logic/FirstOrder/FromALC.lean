/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.FirstOrder.FromALC

/-!
# Sanity checks for the translation of ALC into first-order logic

The translation of a concept name, and the transfer of a subsumption that holds and of one that
fails.
-/

@[expose] public section

namespace ALC.FirstOrderExamples

open DL FirstOrder FirstOrder.Language

/-- Concepts over two concept names, one role name and no individual names. -/
abbrev Con := Concept Bool Unit Empty

/-- The concept name `A`. -/
def A : Con := .atom true

/-- The concept name `B`. -/
def B : Con := .atom false

/-- A concept name is translated into the atomic formula for the variable `x`. -/
example : A.toBounded 0 =
    Relations.boundedFormula₁ (L := language Bool Unit Empty) (FORel.concept true) (&0) :=
  -- Holds by definition of `toBounded`.
  rfl

/-- The sentence of `∃r.(A ⊓ B) ⊑ ∃r.A` is valid in first-order logic. -/
example : (toSentence '' (∅ : TBox Con)) ⊨ᵇ
    toSentence (∃[()] (A ⊓ B) ⊑ ∃[()] A : GCI Con) :=
  -- Transfer the subsumption: a successor in `A ⊓ B` is a successor in `A`.
  entails_iff_models_toSentence.1 fun _ _ _ _ _ ⟨y, hxy, hy⟩ ↦ ⟨y, hxy, hy.1⟩

/-- The sentence of `A ⊑ B` is not valid in first-order logic. -/
example : ¬(toSentence '' (∅ : TBox Con)) ⊨ᵇ toSentence (A ⊑ B : GCI Con) := by
  -- Otherwise `A ⊑ B` would hold in every interpretation.
  intro h
  -- Take one element that is in `A` and not in `B`.
  let I : Interpretation Bool Unit Empty Unit :=
    { concept := fun c ↦ {_x | c = true}, role := fun _ _ _ ↦ False, ind := Empty.elim }
  -- It would also be in `B`, i.e. `false = true`.
  have hB : () ∈ B.ext I := entails_iff_models_toSentence.2 h Unit I (fun _ hg ↦ hg.elim) rfl
  exact Bool.false_ne_true hB

end ALC.FirstOrderExamples

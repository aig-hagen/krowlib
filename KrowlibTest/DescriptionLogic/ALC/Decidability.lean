/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.ALC.Decidability
public import Krowlib.DescriptionLogic.ALC.FiniteModel
-- The tests evaluate the decision procedures at compile time, which needs `meta` imports.
public meta import Krowlib.DescriptionLogic.ALC.Decidability

/-!
# Sanity checks for the decision procedures of ALC

The decision procedures are run on small inputs whose answers are known: concepts that are
satisfiable and unsatisfiable without a TBox, and TBoxes that change the answer.
-/

set_option linter.hashCommand false

@[expose] public section

namespace ALC.DecidabilityExamples

open DL

/-- Concepts over two concept names, one role name and no individual names. -/
abbrev Con := Concept Bool Unit Empty

/-- The concept name `A`. -/
def A : Con := .atom true

/-- The concept name `B`. -/
def B : Con := .atom false

/-- The only role name `r`. -/
def r : Unit := ()

/-! ### Satisfiability without a TBox -/

-- A concept name is satisfiable, and a contradiction is not.
#guard decide (SatisfiableWrt ((∅ : Finset (GCI Con)) : TBox Con) A)
#guard !decide (SatisfiableWrt ((∅ : Finset (GCI Con)) : TBox Con) (A ⊓ ∼A))

-- `∃r.A ⊓ ∃r.¬A` is satisfiable with two successors, but `∃r.A ⊓ ∀r.¬A` is not.
#guard decide (SatisfiableWrt ((∅ : Finset (GCI Con)) : TBox Con) (∃[r] A ⊓ ∃[r] (∼A)))
#guard !decide (SatisfiableWrt ((∅ : Finset (GCI Con)) : TBox Con) (∃[r] A ⊓ ∀[r] (∼A)))

-- `∀r.⊥` is satisfiable by an element without successors.
#guard decide (SatisfiableWrt ((∅ : Finset (GCI Con)) : TBox Con) (∀[r] (⊥ : Con)))

/-! ### TBoxes -/

/-- The TBox `{⊤ ⊑ ∃r.A}`: every element has a successor in `A`. -/
def serial : Finset (GCI Con) := {⊤ ⊑ ∃[r] A}

-- The TBox is consistent, although its models are infinite or cyclic, but excludes `∀r.¬A`.
#guard decide (Consistent (serial : TBox Con))
#guard !decide (SatisfiableWrt (serial : TBox Con) (∀[r] (∼A)))

/-- The TBox `{A ⊑ ∃r.B, B ⊑ ⊥}`: `A` requires a successor that cannot exist. -/
def blocked : Finset (GCI Con) := {A ⊑ ∃[r] B, B ⊑ ⊥}

-- So `A` is unsatisfiable, although no single type shows this: it needs elimination. The TBox
-- itself is consistent.
#guard !decide (SatisfiableWrt (blocked : TBox Con) A)
#guard decide (Consistent (blocked : TBox Con))

-- An inconsistent TBox.
#guard !decide (Consistent (({⊤ ⊑ ⊥} : Finset (GCI Con)) : TBox Con))

/-! ### Subsumption -/

-- Existential restrictions are monotone, and the converse fails.
#guard decide (((∅ : Finset (GCI Con)) : TBox Con) ⊫ ∃[r] (A ⊓ B) ⊑ ∃[r] A)
#guard !decide (((∅ : Finset (GCI Con)) : TBox Con) ⊫ ∃[r] A ⊑ ∃[r] (A ⊓ B))

/-! ### The elimination step is needed -/

/-- The TBox `blocked` has a type that contains `A`, which only the elimination removes. -/
def typesWithA : Finset (Finset Con) :=
  {t ∈ types blocked (closure blocked A) | A ∈ t}

-- There is such a type before the elimination and none afterwards.
#guard typesWithA.card ≠ 0
#guard ((eliminate (closure blocked A) (types blocked (closure blocked A))).filter (A ∈ ·)).card = 0

/-! ### The finite model property -/

/-- `A` is satisfiable in a finite model of `{⊤ ⊑ ∃r.A}`, if it is satisfiable at all. -/
example (h : SatisfiableWrt (serial : TBox Con) A) :
    ∃ (Δ : Type) (_ : Finite Δ) (I : Interpretation Bool Unit Empty Δ),
      I ⊨ (serial : TBox Con) ∧ (A.ext I).Nonempty :=
  -- The finite model property, for a finite TBox.
  (satisfiableWrt_iff_exists_finite serial.finite_toSet).1 h

end ALC.DecidabilityExamples

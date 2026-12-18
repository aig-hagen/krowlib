/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.EL.Completion

/-!
# Sanity checks for the completion rules of EL

A TBox in normal form with a derivation that uses every kind of axiom, a subsumption that is not
derivable, and a TBox that is not in normal form, for which the completion rules are incomplete.
-/

@[expose] public section

namespace EL.CompletionExamples

open DL

/-- The concept names of the example. -/
inductive CN
  /-- Inflammations of the inner lining of the heart. -/
  | Endocarditis
  /-- Inflammations. -/
  | Inflammation
  /-- Diseases. -/
  | Disease
  /-- The heart. -/
  | Heart
  /-- What is located in the heart. -/
  | InHeart
  /-- Heart diseases. -/
  | HeartDisease

/-- The role names of the example. -/
inductive RN
  /-- `hasLocation`: relates a disease to where it occurs. -/
  | hasLocation

open CN RN

/-- The TBox with the axioms `Endocarditis ⊑ Inflammation`, `Inflammation ⊑ Disease`,
`Endocarditis ⊑ ∃hasLocation.Heart`, `∃hasLocation.Heart ⊑ InHeart` and
`Disease ⊓ InHeart ⊑ HeartDisease`. -/
def tbox : TBox (Concept CN RN Empty) :=
  {.atom Endocarditis ⊑ .atom Inflammation,
   .atom Inflammation ⊑ .atom Disease,
   .atom Endocarditis ⊑ ∃[hasLocation] (.atom Heart),
   ∃[hasLocation] (.atom Heart) ⊑ .atom InHeart,
   .atom Disease ⊓ .atom InHeart ⊑ .atom HeartDisease}

/-- The TBox is in normal form. It uses all four forms. -/
theorem tbox_isNormal : ∀ g ∈ tbox, IsNormal g := by
  -- Go through the five axioms and name the form of each.
  rintro g (rfl | rfl | rfl | rfl | rfl)
  exacts [.basic trivial trivial, .basic trivial trivial, .exRight _ trivial trivial,
    .exLeft _ trivial trivial, .inf trivial trivial trivial]

/-- The completion rules derive that endocarditis is a heart disease. -/
theorem tbox_derives : Derives tbox (.atom Endocarditis ⊑ .atom HeartDisease) := by
  -- Endocarditis is an inflammation and therefore a disease.
  have hdis : Derives tbox (.atom Endocarditis ⊑ .atom Disease) :=
    .sub (.sub (.refl trivial) (A' := .atom Endocarditis) (E := .atom Inflammation)
      (by simp [tbox])) (by simp [tbox])
  -- It has a location in the heart, so it is in the heart.
  have hloc : Derives tbox (.atom Endocarditis ⊑ .atom InHeart) :=
    .ex (r := hasLocation) (B := .atom Heart) (B' := .atom Heart)
      (.sub (.refl trivial) (by simp [tbox])) (.refl trivial) (by simp [tbox])
  -- A disease that is in the heart is a heart disease.
  exact .inf hdis hloc (by simp [tbox])

/-- By soundness, the TBox entails that endocarditis is a heart disease. -/
example : tbox ⊫ (.atom Endocarditis : Concept CN RN Empty) ⊑ .atom HeartDisease :=
  -- Soundness of the derivation above.
  tbox_derives.entails

/-- The countermodel: one element that is an inflammation and a disease, without locations. -/
def counter : Interpretation CN RN Empty Unit where
  concept
    | Inflammation | Disease => Set.univ
    | _ => ∅
  role _ _ _ := False
  ind := Empty.elim

/-- The completion rules do not derive that every inflammation is a heart disease. -/
example : ¬Derives tbox (.atom Inflammation ⊑ .atom HeartDisease) := by
  -- If they did, the subsumption would hold in the model `counter` of the TBox.
  intro h
  have hmodel : counter ⊨ tbox := by simp [tbox, counter, Set.subset_def]
  -- The element of `counter` is an inflammation, but not a heart disease.
  exact h.entails Unit counter hmodel (Set.mem_univ ())

/-! ### Normal form is needed for completeness -/

/-- The TBox `{Endocarditis ⊑ Inflammation ⊓ Disease}`, which is not in normal form. -/
def notNormal : TBox (Concept CN RN Empty) :=
  {.atom Endocarditis ⊑ .atom Inflammation ⊓ .atom Disease}

/-- The TBox `notNormal` entails that endocarditis is an inflammation. -/
example : notNormal ⊫ (.atom Endocarditis : Concept CN RN Empty) ⊑ .atom Inflammation :=
  -- In a model, endocarditis is in both conjuncts.
  fun _ _ _ hI _ hx ↦ (hI _ rfl hx).1

/-- The completion rules derive from `notNormal` only right-hand sides that are the left-hand side,
`⊤`, or the conjunction in the axiom. -/
theorem notNormal_derives {g : GCI (Concept CN RN Empty)} (h : Derives notNormal g) :
    g.rhs = g.lhs ∨ g.rhs = ⊤ ∨ g.rhs = .atom Inflammation ⊓ .atom Disease := by
  -- Distinguish the last rule of the derivation.
  cases h with
  -- Initialization gives the first two possibilities.
  | refl => exact .inl rfl
  | top => exact .inr (.inl rfl)
  -- The only axiom has the conjunction as its right-hand side.
  | sub _ hax | inf _ _ hax | ex _ _ hax => exact .inr (.inr (congrArg GCI.rhs hax))

/-- The completion rules do not derive that endocarditis is an inflammation from `notNormal`,
although it is entailed. -/
example : ¬Derives notNormal (.atom Endocarditis ⊑ .atom Inflammation) := by
  -- `Inflammation` is neither `Endocarditis`, nor `⊤`, nor the conjunction.
  intro h
  rcases notNormal_derives h with h | h | h <;> cases h

end EL.CompletionExamples

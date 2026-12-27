/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.EL.CanonicalModel
public import KrowlibTest.DescriptionLogic.EL.Basic

/-!
# Sanity checks for the canonical model of an EL TBox

The canonical model of the TBox about heart diseases of `KrowlibTest/DescriptionLogic/EL/Basic.lean`
decides the two subsumptions examined there: it satisfies the one that holds, and it is a
countermodel for the one that fails.
-/

@[expose] public section

namespace EL.Examples

open DL CN RN

/-- The element `carditis` of the canonical model is in the extension of `HeartDisease`, since the
TBox entails `carditis ⊑ HeartDisease`. -/
example : carditis ∈ (.atom HeartDisease : Concept CN RN Empty).ext (canonicalModel tbox) :=
  -- By the characterization of the extensions of the canonical model.
  mem_ext_canonicalModel.2 tbox_entails

/-- The element `HeartDisease` is not in the extension of `carditis`, since the TBox does not
entail `HeartDisease ⊑ carditis`. -/
example : (.atom HeartDisease : Concept CN RN Empty) ∉ carditis.ext (canonicalModel tbox) :=
  -- By the characterization of the extensions of the canonical model.
  fun h ↦ tbox_not_entails (mem_ext_canonicalModel.1 h)

/-- In the canonical model, `Heart` is a `hasLocation`-successor of `carditis`: the TBox entails
`carditis ⊑ ∃hasLocation.Heart`, already without its axioms. -/
example : (canonicalModel tbox).role hasLocation carditis (.atom Heart) :=
  -- In every interpretation, an element of `(Inflammation ⊓ ∃hasLocation.Heart)^I` is in the
  -- second conjunct.
  fun _ _ _ _ _ hx ↦ hx.2

/-- The canonical model satisfies the subsumption that holds. -/
example : canonicalModel tbox ⊨ carditis ⊑ .atom HeartDisease :=
  -- The canonical model satisfies exactly the entailed inclusions.
  canonicalModel_satisfies_iff.2 tbox_entails

/-- The canonical model is a countermodel for the subsumption that fails: it is a model of the
TBox that does not satisfy `HeartDisease ⊑ carditis`. -/
example : canonicalModel tbox ⊨ tbox ∧ ¬(canonicalModel tbox ⊨ .atom HeartDisease ⊑ carditis) :=
  -- It is a model of the TBox, and it satisfies only the entailed inclusions.
  ⟨canonicalModel_satisfies tbox, fun h ↦ tbox_not_entails (canonicalModel_satisfies_iff.1 h)⟩

/-- Every concept is an element of the canonical model, also one that the TBox does not mention:
`∃hasLocation.⊤` is not in the extension of `Disease`. -/
example : (∃[hasLocation] ⊤ : Concept CN RN Empty) ∉
    (.atom Disease : Concept CN RN Empty).ext (canonicalModel tbox) := by
  -- Otherwise the TBox entails `∃hasLocation.⊤ ⊑ Disease`.
  intro h
  have hent := mem_ext_canonicalModel.1 h
  -- Take the interpretation `I` with one element that is its own location and in no concept
  -- name.
  let I : Interpretation CN RN Empty Unit :=
    { concept := fun _ ↦ ∅, role := fun _ _ _ ↦ True, ind := Empty.elim }
  -- `I` is a model of the TBox: both axioms have an empty left-hand side.
  have hI : I ⊨ tbox := by simp [tbox, I]
  -- Its element is in `(∃hasLocation.⊤)^I`, but `Disease^I` is empty.
  have hmem : () ∈ (∃[hasLocation] ⊤ : Concept CN RN Empty).ext I := ⟨(), trivial, trivial⟩
  exact hent Unit I hI hmem

end EL.Examples

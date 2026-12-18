/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.ALC.FromEL

/-!
# Sanity checks for EL and its embedding into ALC

An EL TBox with a subsumption that holds and one that fails (with an explicit countermodel), and
the transfer of both to ALC by the embedding.
-/

@[expose] public section

namespace EL.Examples

open DL

/-- The concept names of the example. -/
inductive CN
  /-- Inflammations. -/
  | Inflammation
  /-- Diseases. -/
  | Disease
  /-- The heart. -/
  | Heart
  /-- Heart diseases. -/
  | HeartDisease
  deriving DecidableEq

/-- The role names of the example. -/
inductive RN
  /-- `hasLocation`: relates a disease to where it occurs. -/
  | hasLocation
  deriving DecidableEq

open CN RN

/-- `Inflammation ⊓ ∃hasLocation.Heart`: an inflammation of the heart. -/
def carditis : Concept CN RN Empty := .atom Inflammation ⊓ ∃[hasLocation] (.atom Heart)

/-- The TBox `{Inflammation ⊑ Disease, Disease ⊓ ∃hasLocation.Heart ⊑ HeartDisease}`. -/
def tbox : TBox (Concept CN RN Empty) :=
  {.atom Inflammation ⊑ .atom Disease,
   .atom Disease ⊓ ∃[hasLocation] (.atom Heart) ⊑ .atom HeartDisease}

/-! ### A subsumption that holds -/

/-- An inflammation of the heart is a heart disease with respect to the TBox. -/
theorem tbox_entails : tbox ⊫ carditis ⊑ .atom HeartDisease := by
  -- Let `I` be a model of the TBox and `x` an inflammation with a location `y` in `Heart^I`.
  rintro Δ _ I hI x ⟨hx, y, hxy, hy⟩
  -- By the first inclusion, `x` is a disease.
  have hdis : x ∈ (.atom Disease : Concept CN RN Empty).ext I :=
    hI (.atom Inflammation ⊑ .atom Disease) (by simp [tbox]) hx
  -- So `x ∈ (Disease ⊓ ∃hasLocation.Heart)^I`, and the second inclusion applies.
  exact hI (.atom Disease ⊓ ∃[hasLocation] (.atom Heart) ⊑ .atom HeartDisease) (by simp [tbox])
    ⟨hdis, y, hxy, hy⟩

/-! ### A subsumption that fails -/

/-- The countermodel: one element that is a heart disease and nothing else, without locations. -/
def counter : Interpretation CN RN Empty Unit where
  concept
    | HeartDisease => Set.univ
    | _ => ∅
  role _ _ _ := False
  ind := Empty.elim

/-- `counter` is a model of the TBox: both inclusions have an empty left-hand side. -/
theorem counter_satisfies_tbox : counter ⊨ tbox := by
  -- Nothing is an inflammation or a disease in `counter`.
  simp [tbox, counter]

/-- The converse fails: a heart disease need not be an inflammation of the heart. -/
theorem tbox_not_entails : ¬(tbox ⊫ .atom HeartDisease ⊑ carditis) := by
  -- Suppose it holds; then it holds in the model `counter`.
  intro h
  -- The element of `counter` is a heart disease, so it would be an inflammation.
  obtain ⟨hinf, -⟩ := h Unit counter counter_satisfies_tbox (Set.mem_univ ())
  -- But `Inflammation^I` is empty.
  exact hinf

/-! ### Transfer to ALC -/

/-- The embedding of `carditis` is the ALC concept with the same constructors. -/
example : carditis.toALC = .atom Inflammation ⊓ ∃[hasLocation] (.atom Heart) :=
  -- Holds by definition of `toALC`.
  rfl

/-- The subsumption that holds in EL holds for the translations in ALC. -/
example : GCI.map Concept.toALC '' tbox ⊫ carditis.toALC ⊑ .atom HeartDisease :=
  -- The embedding preserves subsumption.
  entails_toALC_iff.2 tbox_entails

/-- The subsumption that fails in EL fails for the translations in ALC. -/
example : ¬(GCI.map Concept.toALC '' tbox ⊫ .atom HeartDisease ⊑ carditis.toALC) :=
  -- The embedding reflects subsumption.
  fun h ↦ tbox_not_entails (entails_toALC_iff.1 h)

/-- In ALC, but not in EL, the TBox can be made inconsistent: adding `⊤ ⊑ ⊥` leaves no model. -/
example : ¬Consistent (insert (⊤ ⊑ ⊥) (GCI.map Concept.toALC '' tbox)) := by
  -- A model has a nonempty domain; take an element `x`.
  rintro ⟨Δ, ⟨x⟩, I, hI⟩
  -- By `⊤ ⊑ ⊥`, `x ∈ ⊤^I` is in `⊥^I = ∅`.
  exact hI (⊤ ⊑ ⊥) (Set.mem_insert _ _) (Set.mem_univ x)

end EL.Examples

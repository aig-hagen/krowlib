/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.ALC.Basic
public import Krowlib.DescriptionLogic.KnowledgeBase

/-!
# Sanity checks for ALC

A small TBox about persons and parents, with a subsumption that holds, a subsumption that fails
(with an explicit countermodel), a consistent and an inconsistent knowledge base, and instance
checking.
-/

@[expose] public section

namespace ALC.Examples

open DL

/-- The concept names of the example. -/
inductive CN
  /-- Persons. -/
  | Person
  /-- Parents. -/
  | Parent
  deriving DecidableEq

/-- The role names of the example. -/
inductive RN
  /-- `hasChild`: relates a parent to a child. -/
  | hasChild
  deriving DecidableEq

/-- The individual names of the example. -/
inductive IN
  /-- The individual Anna. -/
  | anna
  /-- The individual Ben. -/
  | ben
  deriving DecidableEq

open CN RN IN

/-- The concept name `Person` as a concept. -/
def person : Concept CN RN IN := .atom Person

/-- The concept name `Parent` as a concept. -/
def parent : Concept CN RN IN := .atom Parent

/-- The TBox `{Parent ⊑ Person ⊓ ∃hasChild.Person, Person ⊓ ∃hasChild.⊤ ⊑ Parent}`. -/
def tbox : TBox (Concept CN RN IN) :=
  {parent ⊑ person ⊓ ∃[hasChild] person, person ⊓ ∃[hasChild] ⊤ ⊑ parent}

/-! ### A subsumption that holds -/

/-- `Parent ⊑ ∃hasChild.⊤` follows from the TBox: a parent has a child that is a person, in
particular a child. -/
example : tbox ⊫ parent ⊑ ∃[hasChild] ⊤ := by
  -- Let `I` be a model of the TBox and `x ∈ Parent^I`.
  intro Δ _ I hI x hx
  -- By the first inclusion, `x` has a `hasChild`-successor `y` (which is a person).
  obtain ⟨-, y, hxy, -⟩ := hI (parent ⊑ person ⊓ ∃[hasChild] person) (by simp [tbox]) hx
  -- This `y` is in `⊤^I`, so `x ∈ (∃hasChild.⊤)^I`.
  exact ⟨y, hxy, trivial⟩

/-! ### A subsumption that fails -/

/-- The countermodel: two elements `0` and `1`, where `1` is the only `hasChild`-successor of
`0`, and nobody is a person or a parent. -/
def counter : Interpretation CN RN IN (Fin 2) where
  concept _ := ∅
  role _ x y := x = 0 ∧ y = 1
  ind _ := 0

/-- `counter` is a model of the TBox: both inclusions have an empty left-hand side. -/
theorem counter_satisfies_tbox : counter ⊨ tbox := by
  -- Unfold the TBox into its two inclusions and compute the extensions: no element is a person
  -- or a parent, so `Parent^I` and `(Person ⊓ ∃hasChild.⊤)^I` are empty.
  simp [tbox, parent, person, counter]

/-- `∃hasChild.⊤ ⊑ Parent` does not follow from the TBox: somebody who has a child but is not a
person need not be a parent. -/
example : ¬(tbox ⊫ (∃[hasChild] ⊤ : Concept CN RN IN) ⊑ parent) := by
  -- Suppose it follows; then it holds in the model `counter`.
  intro h
  have hsub := h (Fin 2) counter counter_satisfies_tbox
  -- The element `0` has the `hasChild`-successor `1`, so it is in `(∃hasChild.⊤)^I`.
  have h0 : (0 : Fin 2) ∈ (∃[hasChild] ⊤ : Concept CN RN IN).ext counter :=
    ⟨1, ⟨rfl, rfl⟩, trivial⟩
  -- But `Parent^I` is empty.
  exact hsub h0

/-! ### Satisfiability of concepts -/

/-- `Person ⊓ ¬Person` is unsatisfiable, already with respect to the empty TBox. -/
example : ¬SatisfiableWrt (∅ : TBox (Concept CN RN IN)) (person ⊓ ∼person) := by
  -- An element of its extension would be in `Person^I` and in its complement.
  rintro ⟨Δ, I, -, x, hx, hnx⟩
  exact hnx hx

/-- `∀hasChild.⊥` is satisfiable with respect to the TBox: in `counter`, the element `1` has no
`hasChild`-successor. A value restriction does not require a successor. -/
example : SatisfiableWrt tbox (∀[hasChild] ⊥ : Concept CN RN IN) := by
  -- `counter` is a model of the TBox; we show that `1` is in the extension.
  refine ⟨Fin 2, counter, counter_satisfies_tbox, 1, ?_⟩
  -- A `hasChild`-successor of `1` would require `1 = 0`.
  rintro y ⟨h, -⟩
  exact absurd h (by decide)

/-! ### Knowledge bases -/

/-- The knowledge base with the TBox above and the ABox `{anna : Person, (anna, ben) : hasChild}`.
Its RBox is empty. -/
def kb : KB (Concept CN RN IN) RN IN where
  tbox := tbox
  abox := {.concept anna person, .role anna ben hasChild}

/-- Instance checking: the knowledge base entails `anna : Parent`, since Anna is a person with a
child. -/
example : kb ⊫ (.concept anna parent : Assertion (Concept CN RN IN) RN IN) := by
  -- Let `I` be a model of the knowledge base: of its TBox and of its ABox.
  rintro Δ _ I ⟨hT, hA, -⟩
  -- By the ABox, `anna^I` is a person and has the `hasChild`-successor `ben^I`.
  have hperson : I.ind anna ∈ person.ext I := hA (.concept anna person) (by simp [kb])
  have hchild : I.role hasChild (I.ind anna) (I.ind ben) :=
    hA (.role anna ben hasChild) (by simp [kb])
  -- So `anna^I ∈ (Person ⊓ ∃hasChild.⊤)^I`, and the second inclusion of the TBox applies.
  exact hT (person ⊓ ∃[hasChild] ⊤ ⊑ parent) (by simp [kb, tbox])
    ⟨hperson, I.ind ben, hchild, trivial⟩

/-- A model of the knowledge base: Anna (`0`) and Ben (`1`) are persons, Ben is the child of
Anna, and Anna is the only parent. -/
def family : Interpretation CN RN IN (Fin 2) where
  concept
    | Person => Set.univ
    | Parent => {0}
  role _ x y := x = 0 ∧ y = 1
  ind
    | anna => 0
    | ben => 1

/-- The knowledge base is consistent: `family` is a model. -/
example : Consistent kb := by
  -- The domain `Fin 2` is nonempty; it remains to check the TBox, the ABox and the RBox.
  refine ⟨Fin 2, inferInstance, family, ?_, ?_, ?_⟩
  · -- TBox: the only parent `0` is a person with the child `1`, a person; and the only element
    -- with a child is `0`, a parent.
    simp [kb, tbox, parent, person, family]
  · -- ABox: Anna is a person, and Ben is a child of Anna.
    simp [kb, person, family]
  · -- RBox: there are no role axioms.
    simp [kb]

/-- Adding `anna : ¬Parent` makes the knowledge base inconsistent, since it entails
`anna : Parent`. -/
example : ¬Consistent ({ kb with abox := insert (.concept anna ∼parent) kb.abox } :
    KB (Concept CN RN IN) RN IN) := by
  -- Let `I` be a model of the extended knowledge base.
  rintro ⟨Δ, _, I, hT, hA, -⟩
  -- By the ABox, `anna^I` is a person with the `hasChild`-successor `ben^I`, and not a parent.
  have hperson : I.ind anna ∈ person.ext I := hA (.concept anna person) (by simp [kb])
  have hchild : I.role hasChild (I.ind anna) (I.ind ben) :=
    hA (.role anna ben hasChild) (by simp [kb])
  have hnot : I.ind anna ∉ parent.ext I := hA (.concept anna ∼parent) (by simp)
  -- But the second inclusion of the TBox makes `anna^I` a parent.
  exact hnot (hT (person ⊓ ∃[hasChild] ⊤ ⊑ parent) (by simp [kb, tbox])
    ⟨hperson, I.ind ben, hchild, trivial⟩)

/-! ### Role axioms -/

/-- In `family`, `hasChild` is transitive: no element is both a child and a parent, so there are
no two consecutive steps. -/
example : (RoleAxiom.trans hasChild).SatisfiedBy family := by
  -- Two consecutive steps `x → y → z` would require `y = 1` and `y = 0`.
  rintro x y z ⟨-, hy⟩ ⟨hy', -⟩
  exact absurd (hy.symm.trans hy') (by decide)

end ALC.Examples

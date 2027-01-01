/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Mathlib.Order.BooleanAlgebra.Set

/-!
# Description logics: interpretations, concept inclusions and entailment

The semantics shared by all description logics (DLs) of krowlib. A DL fixes a language of concepts
(and possibly of roles); everything else is the same for all DLs: interpretations, general concept
inclusions (GCIs), TBoxes, models, consistency and entailment. These notions are defined here once,
for every type of concepts that has an extension in each interpretation. Baader, Nutt (2007),
Section 2.2.

Assertions, ABoxes, RBoxes and knowledge bases are in `DescriptionLogic/KnowledgeBase.lean`; the
concept languages are in their own folders (`DescriptionLogic/EL/`, `DescriptionLogic/ALC/`).

## Main definitions

* `DL.Interpretation NC NR NI Δ`: an interpretation with domain `Δ` of the concept names `NC`, the
  role names `NR` and the individual names `NI`.
* `DL.RoleLanguage R NR`: `R` is a type of role expressions over the role names `NR`; each
  `r : R` has an extension `I.roleExt r` (`r^I`), a binary relation on the domain.
* `DL.ConceptLanguage 𝒞 NC NR NI`: `𝒞` is a type of concepts over the signature; each `C : 𝒞` has
  an extension `ext I C` (`C^I`), a subset of the domain.
* `DL.Semantics α NC NR NI`: the elements of `α` (axioms, sets of axioms, knowledge bases) are
  satisfied or not by an interpretation, `I ⊨ a`.
* `DL.GCI 𝒞`: a general concept inclusion `C ⊑ D`; `DL.TBox 𝒞`: a set of GCIs.
* `DL.Consistent Γ`: `Γ` has a model.
* `DL.Entails Γ a` (`Γ ⊫ a`): every model of `Γ` satisfies `a`. Subsumption with respect to a
  TBox is `T ⊫ C ⊑ D`.
* `DL.SatisfiableWrt Γ C`: the concept `C` is satisfiable with respect to `Γ`.

## Main results

* `DL.Entails.mono`, `DL.Entails.trans`: monotonicity and cut for entailment.
* `DL.entails_gci_refl`, `DL.entails_gci_trans`: subsumption is reflexive and transitive.

## Conventions

* Concept names `A`, `B : NC`; role names and role expressions `r`, `s`; individual names
  `a`, `b : NI`; concepts `C`, `D`, `E : 𝒞`; interpretations `I`, `J` with domains `Δ` and elements
  `x`, `y`, `z`; TBoxes `T`; sets of axioms and knowledge bases `Γ`, `K`.
* Notation, available inside `namespace DL` or after `open DL`: `C ⊑ D` for a GCI, `I ⊨ a` for
  satisfaction, `Γ ⊫ a` for entailment, and for the concept constructors `∃[r] C` (`∃r.C`),
  `∀[r] C` (`∀r.C`) and `∼C` (`¬C`); `⊤`, `⊥`, `C ⊓ D` and `C ⊔ D` are Mathlib's.

## Implementation notes

* **Shared layer.** Each DL has its own inductive type of concepts. What they share is stated over
  the class `ConceptLanguage`, so a new DL only has to define its concepts and their extension.
* **Signature.** The three kinds of names are type parameters. A type of concepts determines all
  three (they are `outParam`s of `ConceptLanguage`), so that `T ⊫ C ⊑ D` knows which
  interpretations it ranges over. For this reason concept types carry the individual names `NI`
  even if their constructors do not use them (they will with nominals).
* **Roles.** Concept languages take the type `R` of role expressions as a parameter, and
  `RoleLanguage R NR` says how role expressions are interpreted. Role names are a role language
  over themselves (`roleNames`), which is the case of DLs without role constructors. The instance
  has low priority, so a type of role expressions with its own instance is never read as a type
  of role names.
* **Domain.** The domain is a type `Δ`, not a set in a universe type as in other areas of krowlib:
  Mathlib's structures and CSLib's transition systems are over types, and the constructions on
  interpretations (quotients, unravellings, canonical models) change the carrier anyway. Domains
  are nonempty in the literature; here this is a hypothesis `[Nonempty Δ]` of `Consistent` and
  `Entails`, not a field of `Interpretation`.
* **Universe.** `Consistent` and `Entails` quantify over the domains in the universe
  `max u₁ u₂ u₃` of the three kinds of names (for names in `Type`: over all `Δ : Type`). For EL and
  ALC this is no restriction for larger universes: both translate into first-order logic, where a
  countermodel can be chosen of the cardinality of the signature (Löwenheim–Skolem). A smaller
  universe would be one: a TBox can force as many elements as there are concept names.
* **One satisfaction relation.** `I ⊨ a` is the method of the class `Semantics`, with instances for
  GCIs, sets, assertions and knowledge bases, so entailment `Γ ⊫ a` is defined once. Entailment is
  written `⊫` and not `⊨`, as in krowlib's propositional logic: overloading one symbol for
  both makes terms ambiguous.
* **Unique name assumption.** It is not built in: `ind` need not be injective. Where it is needed,
  it is the hypothesis `Function.Injective I.ind` on the interpretations considered.

## References

* F. Baader, W. Nutt, *Basic Description Logics*, Chapter 2 of F. Baader, D. Calvanese,
  D. L. McGuinness, D. Nardi, P. F. Patel-Schneider (eds.), *The Description Logic Handbook*, 2nd
  ed., Cambridge University Press (2007).
* F. Baader, S. Brandt, C. Lutz, *Pushing the EL envelope*, IJCAI 2005.
-/

@[expose] public section

namespace DL

universe u₁ u₂ u₃ v v' v'' w

/-! ### Interpretations -/

/-- An interpretation `I = (Δ, ·^I)` of the concept names `NC`, the role names `NR` and the
individual names `NI` in the domain `Δ`. Baader, Nutt (2007), Sections 2.2.1.1 (concept and role
names) and 2.2.3.1 (individual names).

Deviation: the domain is a type, and it is not required to be nonempty here; `Consistent` and
`Entails` consider nonempty domains only. The unique name assumption of the source is not made:
different individual names may denote the same element. -/
structure Interpretation (NC : Type u₁) (NR : Type u₂) (NI : Type u₃) (Δ : Type w) where
  /-- `A^I`: the extension of the concept name `A`, a subset of the domain. -/
  concept : NC → Set Δ
  /-- `r^I`: the extension of the role name `r`, a binary relation on the domain. `role r x y`
  means `(x, y) ∈ r^I`: `y` is an `r`-successor of `x`. -/
  role : NR → Δ → Δ → Prop
  /-- `a^I`: the element of the domain named by the individual name `a`. -/
  ind : NI → Δ

/-! ### Role languages -/

/-- `R` is a type of role expressions over the role names `NR`: every interpretation of the role
names extends to the role expressions. -/
class RoleLanguage (R : Type v) (NR : outParam (Type u₂)) where
  /-- The extension of the role expression `r`, given the extensions `ρ` of the role names. -/
  ext {Δ : Type w} (ρ : NR → Δ → Δ → Prop) : R → Δ → Δ → Prop

/-- Role names are role expressions, interpreted as the interpretation says. This is the role
language of DLs without role constructors. -/
instance (priority := low) roleNames (NR : Type u₂) : RoleLanguage NR NR where
  ext ρ r := ρ r

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {Δ : Type w} {R : Type v}

/-- `r^I`: the extension of the role expression `r` in `I`. `I.roleExt r x y` means
`(x, y) ∈ r^I`. -/
abbrev Interpretation.roleExt [RoleLanguage R NR] (I : Interpretation NC NR NI Δ) (r : R) :
    Δ → Δ → Prop :=
  RoleLanguage.ext I.role r

/-- The extension of a role name is the one given by the interpretation. -/
@[simp] theorem Interpretation.roleExt_name (I : Interpretation NC NR NI Δ) (r : NR) :
    I.roleExt r = I.role r :=
  -- Holds by definition of the role language `roleNames`.
  rfl

/-! ### Concept languages -/

/-- `𝒞` is a type of concepts over the concept names `NC`, the role names `NR` and the individual
names `NI`: every concept has an extension in every interpretation. -/
class ConceptLanguage (𝒞 : Type v) (NC : outParam (Type u₁)) (NR : outParam (Type u₂))
    (NI : outParam (Type u₃)) where
  /-- `C^I`: the extension of the concept `C` in `I`, a subset of the domain. -/
  ext {Δ : Type w} (I : Interpretation NC NR NI Δ) : 𝒞 → Set Δ

export ConceptLanguage (ext)

/-- Notation class for existential restrictions `∃[r] C` over the role expressions `R`. -/
class HasEx (R : outParam (Type v')) (𝒞 : Type v) where
  /-- `∃[r] C`: the existential restriction `∃r.C`. -/
  ex : R → 𝒞 → 𝒞

/-- Notation class for value restrictions `∀[r] C` over the role expressions `R`. -/
class HasAll (R : outParam (Type v')) (𝒞 : Type v) where
  /-- `∀[r] C`: the value restriction `∀r.C`. -/
  all : R → 𝒞 → 𝒞

/-- Notation class for the negation `∼C` of concepts. -/
class HasNeg (𝒞 : Type v) where
  /-- `∼C`: the negation `¬C`. -/
  neg : 𝒞 → 𝒞

/-- `∃[r] C`: the existential restriction `∃r.C`, the elements with an `r`-successor in `C`. -/
scoped notation:max "∃[" r "] " C:max => HasEx.ex r C

/-- `∀[r] C`: the value restriction `∀r.C`, the elements all of whose `r`-successors are in
`C`. -/
scoped notation:max "∀[" r "] " C:max => HasAll.all r C

/-- `∼C`: the negation `¬C` of the concept `C`. -/
scoped prefix:max "∼" => HasNeg.neg

/-! ### Satisfaction -/

/-- The elements of `α` are statements about interpretations of the signature `NC`, `NR`, `NI`:
axioms, sets of axioms, knowledge bases. -/
class Semantics (α : Type v) (NC : outParam (Type u₁)) (NR : outParam (Type u₂))
    (NI : outParam (Type u₃)) where
  /-- `I ⊨ a`: the interpretation `I` satisfies `a` (is a model of `a`). -/
  Satisfies {Δ : Type w} (I : Interpretation NC NR NI Δ) : α → Prop

/-- `I ⊨ a`: the interpretation `I` satisfies `a` (is a model of `a`). -/
scoped infix:51 " ⊨ " => Semantics.Satisfies

/-- An interpretation satisfies a set of statements if it satisfies each of them. -/
instance {α : Type v} [Semantics α NC NR NI] : Semantics (Set α) NC NR NI where
  Satisfies I Γ := ∀ a ∈ Γ, I ⊨ a

/-- `I` is a model of a set iff it satisfies every member. -/
@[simp] theorem satisfies_set {α : Type v} [Semantics α NC NR NI]
    {I : Interpretation NC NR NI Δ} {Γ : Set α} : I ⊨ Γ ↔ ∀ a ∈ Γ, I ⊨ a :=
  -- Holds by definition of satisfaction for sets.
  Iff.rfl

/-! ### General concept inclusions and TBoxes -/

/-- A general concept inclusion (GCI) `C ⊑ D` between two concepts. Baader, Nutt
(2007), Section 2.2.2.1 (inclusions). -/
@[ext]
structure GCI (𝒞 : Type v) where
  /-- The subsumed concept `C` of `C ⊑ D`. -/
  lhs : 𝒞
  /-- The subsuming concept `D` of `C ⊑ D`. -/
  rhs : 𝒞
  deriving DecidableEq

/-- `C ⊑ D`: the general concept inclusion of `C` in `D`. -/
scoped infix:55 " ⊑ " => GCI.mk

/-- A TBox: a set of GCIs. Baader, Brandt, Lutz (2005), Section 2 (general TBox).

Deviation: the set may be infinite; results that need a finite TBox assume it. -/
abbrev TBox (𝒞 : Type v) := Set (GCI 𝒞)

/-- The GCI obtained by translating both sides with `f`. -/
def GCI.map {𝒞 : Type v} {𝒟 : Type v'} (f : 𝒞 → 𝒟) (g : GCI 𝒞) : GCI 𝒟 := f g.lhs ⊑ f g.rhs

/-- Translating `C ⊑ D` gives `f C ⊑ f D`. -/
@[simp] theorem GCI.map_mk {𝒞 : Type v} {𝒟 : Type v'} (f : 𝒞 → 𝒟) (C D : 𝒞) :
    (C ⊑ D).map f = f C ⊑ f D :=
  -- Holds by definition of `GCI.map`.
  rfl

variable {𝒞 : Type v} [ConceptLanguage 𝒞 NC NR NI]

/-- `I` satisfies `C ⊑ D` if `C^I ⊆ D^I`. Baader, Nutt (2007), Section 2.2.2.1. -/
instance : Semantics (GCI 𝒞) NC NR NI where
  Satisfies I g := ext I g.lhs ⊆ ext I g.rhs

/-- `I ⊨ C ⊑ D` iff `C^I ⊆ D^I`. -/
@[simp] theorem satisfies_gci {I : Interpretation NC NR NI Δ} {C D : 𝒞} :
    I ⊨ C ⊑ D ↔ ext I C ⊆ ext I D :=
  -- Holds by definition of satisfaction for GCIs.
  Iff.rfl

/-! ### Consistency and entailment -/

section Entailment

variable {κ : Type v''} {β : Type v'} [Semantics κ NC NR NI] [Semantics β NC NR NI]

/-- `Γ` is consistent: it has a model with a nonempty domain. Baader, Nutt (2007), Section 2.2.4.3.

Deviation: the source defines the consistency of an ABox with respect to a TBox; here `Γ` is
anything with a satisfaction relation, such as a TBox or a knowledge base. The domain ranges over
the types in the universe of the signature. -/
def Consistent (Γ : κ) : Prop :=
  ∃ (Δ : Type (max u₁ u₂ u₃)) (_ : Nonempty Δ) (I : Interpretation NC NR NI Δ), I ⊨ Γ

/-- `Γ` entails `a`: every model of `Γ` with a nonempty domain satisfies `a`. For a TBox `T`,
`Entails T (C ⊑ D)` says that `C` is subsumed by `D` with respect to `T`. Baader, Nutt (2007),
Section 2.2.4.1 (Subsumption).

Deviation: stated for all axioms and sets of axioms with a satisfaction relation. The domain ranges
over the types in the universe of the signature. -/
def Entails (Γ : κ) (a : β) : Prop :=
  ∀ (Δ : Type (max u₁ u₂ u₃)) [Nonempty Δ] (I : Interpretation NC NR NI Δ), I ⊨ Γ → I ⊨ a

/-- `Γ ⊫ a`: `Γ` entails `a`. -/
scoped infix:51 " ⊫ " => Entails

/-- The concept `C` is satisfiable with respect to `Γ`: some model of `Γ` has an element in
`C^I`. Baader, Nutt (2007), Section 2.2.4.1 (Satisfiability). -/
def SatisfiableWrt (Γ : κ) (C : 𝒞) : Prop :=
  ∃ (Δ : Type (max u₁ u₂ u₃)) (I : Interpretation NC NR NI Δ), I ⊨ Γ ∧ (ext I C).Nonempty

end Entailment

variable {α : Type v} {β : Type v'} [Semantics α NC NR NI] [Semantics β NC NR NI]
  {Γ Γ' : Set α} {a : α} {b : β} {T : TBox 𝒞} {C D E : 𝒞}

/-- A set of statements entails each of its members. -/
theorem Entails.of_mem (ha : a ∈ Γ) : Γ ⊫ a :=
  -- A model of `Γ` satisfies every member of `Γ`, in particular `a`.
  fun _ _ _ hI ↦ hI a ha

/-- Entailment is monotone: a larger set entails more. -/
theorem Entails.mono (h : Γ ⊆ Γ') (hb : Γ ⊫ b) : Γ' ⊫ b :=
  -- A model of `Γ'` is a model of the subset `Γ`, hence satisfies `b`.
  fun Δ _ I hI ↦ hb Δ I fun a ha ↦ hI a (h ha)

/-- Cut: if `Γ` entails every member of `Γ'`, it entails what `Γ'` entails. -/
theorem Entails.trans (h : ∀ a ∈ Γ', Γ ⊫ a) (hb : Γ' ⊫ b) : Γ ⊫ b :=
  -- A model of `Γ` satisfies every member of `Γ'`, so it is a model of `Γ'` and satisfies `b`.
  fun Δ _ I hI ↦ hb Δ I fun a ha ↦ h a ha Δ I hI

/-- A consistent set has consistent subsets. -/
theorem Consistent.mono (h : Γ ⊆ Γ') (hΓ' : Consistent Γ') : Consistent Γ := by
  -- Take a model `I` of `Γ'`.
  obtain ⟨Δ, hΔ, I, hI⟩ := hΓ'
  -- It satisfies every member of the subset `Γ`.
  exact ⟨Δ, hΔ, I, fun a ha ↦ hI a (h ha)⟩

/-- Subsumption is reflexive: every concept is subsumed by itself. -/
theorem entails_gci_refl (T : TBox 𝒞) (C : 𝒞) : T ⊫ C ⊑ C :=
  -- `C^I ⊆ C^I` holds in every interpretation.
  fun _ _ _ _ ↦ subset_rfl

/-- Subsumption is transitive. -/
theorem entails_gci_trans (h₁ : T ⊫ C ⊑ D) (h₂ : T ⊫ D ⊑ E) : T ⊫ C ⊑ E :=
  -- In a model `I` of `T` we have `C^I ⊆ D^I ⊆ E^I`.
  fun Δ _ I hI ↦ (h₁ Δ I hI).trans (h₂ Δ I hI)

/-- If `C` is satisfiable with respect to `Γ`, then `Γ` is consistent. -/
theorem SatisfiableWrt.consistent (h : SatisfiableWrt Γ C) : Consistent Γ := by
  -- Take a model `I` of `Γ` and an element `x` of `C^I`.
  obtain ⟨Δ, I, hI, x, -⟩ := h
  -- The domain of `I` contains `x`, so it is nonempty, and `I` is a model of `Γ`.
  exact ⟨Δ, ⟨x⟩, I, hI⟩

end DL

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.Basic

/-!
# Description logics: ABoxes, RBoxes and knowledge bases

Assertions about named individuals, axioms about roles, and knowledge bases, for every concept
language and every role language. Baader, Nutt (2007), Section 2.2.3 (ABoxes); Baader, Brandt, Lutz
(2005), Section 2 (role hierarchies and transitive roles).

## Main definitions

* `DL.Assertion 𝒞 R NI`: a concept assertion `a : C` or a role assertion `(a, b) : r`;
  `DL.ABox 𝒞 R NI`: a set of assertions.
* `DL.RoleAxiom R`: a role inclusion `r ⊑ s` or a transitivity axiom `Trans(r)`; `DL.RBox R`: a
  set of role axioms.
* `DL.KB 𝒞 R NI`: a knowledge base, consisting of a TBox, an ABox and an RBox.
* `I ⊨ K` for assertions, ABoxes and knowledge bases; with `DL.Consistent` and `DL.Entails` from
  `DescriptionLogic/Basic.lean` this gives consistency of knowledge bases, `K ⊫ C ⊑ D`
  (subsumption) and `K ⊫ .concept a C` (instance checking).

## Main results

* `DL.KB.entails_of_tbox`: a knowledge base entails what its TBox entails.

## Implementation notes

* A knowledge base has an RBox from the start, so that role hierarchies and transitive roles do
  not change its type. For ALC and EL the RBox is empty; results that need this state
  `K.rbox = ∅`.
* `RoleAxiom` has no instance of `Semantics`: a type of role expressions determines the role
  names, but not the concept and individual names of the interpretations. Its satisfaction is
  the plain definition `RoleAxiom.SatisfiedBy`, which the instance for knowledge bases uses.
* Assertions use role expressions, so `(a, b) : r⁻` is available once inverse roles are.
* TBoxes, ABoxes and RBoxes are sets and may be infinite. Results that need finiteness state it
  as a hypothesis (`T.Finite`).

## References

* F. Baader, W. Nutt, *Basic Description Logics*, Chapter 2 of F. Baader, D. Calvanese,
  D. L. McGuinness, D. Nardi, P. F. Patel-Schneider (eds.), *The Description Logic Handbook*, 2nd
  ed., Cambridge University Press (2007).
* F. Baader, S. Brandt, C. Lutz, *Pushing the EL envelope*, IJCAI 2005.
-/

@[expose] public section

namespace DL

universe u₁ u₂ u₃ v v' w

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {Δ : Type w} {𝒞 : Type v} {R : Type v'}

/-! ### Assertions and ABoxes -/

/-- An assertion about named individuals. Baader, Nutt (2007), Section 2.2.3.1. -/
inductive Assertion (𝒞 : Type v) (R : Type v') (NI : Type u₃) where
  /-- The concept assertion `a : C`: the individual `a` is an instance of `C`. -/
  | concept (a : NI) (C : 𝒞)
  /-- The role assertion `(a, b) : r`: the individual `b` is an `r`-successor of `a`. -/
  | role (a b : NI) (r : R)

/-- An ABox: a set of assertions. Baader, Nutt (2007), Section 2.2.3.1.

Deviation: the set may be infinite. -/
abbrev ABox (𝒞 : Type v) (R : Type v') (NI : Type u₃) := Set (Assertion 𝒞 R NI)

/-- `I` satisfies `a : C` if `a^I ∈ C^I`, and `(a, b) : r` if `(a^I, b^I) ∈ r^I`.
Baader, Nutt (2007), Section 2.2.3.1. -/
instance [ConceptLanguage 𝒞 NC NR NI] [RoleLanguage R NR] :
    Semantics (Assertion 𝒞 R NI) NC NR NI where
  Satisfies I
    | .concept a C => I.ind a ∈ ext I C
    | .role a b r => I.roleExt r (I.ind a) (I.ind b)

/-- `I ⊨ a : C` iff `a^I ∈ C^I`. -/
@[simp] theorem satisfies_concept [ConceptLanguage 𝒞 NC NR NI] [RoleLanguage R NR]
    {I : Interpretation NC NR NI Δ} {a : NI} {C : 𝒞} :
    I ⊨ (.concept a C : Assertion 𝒞 R NI) ↔ I.ind a ∈ ext I C :=
  -- Holds by definition of satisfaction for assertions.
  Iff.rfl

/-- `I ⊨ (a, b) : r` iff `(a^I, b^I) ∈ r^I`. -/
@[simp] theorem satisfies_role [ConceptLanguage 𝒞 NC NR NI] [RoleLanguage R NR]
    {I : Interpretation NC NR NI Δ} {a b : NI} {r : R} :
    I ⊨ (.role a b r : Assertion 𝒞 R NI) ↔ I.roleExt r (I.ind a) (I.ind b) :=
  -- Holds by definition of satisfaction for assertions.
  Iff.rfl

/-! ### Role axioms and RBoxes -/

/-- An axiom about roles. Baader, Brandt, Lutz (2005), Table 1 (role inclusions).

Deviation: the source has role inclusions `r₁ ∘ ⋯ ∘ rₖ ⊑ r`. Here there are only the two special
cases that it names in Section 2: role hierarchies `r ⊑ s`, and transitive roles, which the source
writes as `r ∘ r ⊑ r`. -/
inductive RoleAxiom (R : Type v') where
  /-- The role inclusion `r ⊑ s`. -/
  | incl (r s : R)
  /-- The transitivity axiom `Trans(r)`. -/
  | trans (r : R)

/-- An RBox: a set of role axioms. -/
abbrev RBox (R : Type v') := Set (RoleAxiom R)

/-- `I` satisfies `r ⊑ s` if `r^I ⊆ s^I`, and `Trans(r)` if `r^I` is transitive.
Baader, Brandt, Lutz (2005), Table 1 (the semantics of role inclusions). -/
def RoleAxiom.SatisfiedBy [RoleLanguage R NR] (I : Interpretation NC NR NI Δ) : RoleAxiom R → Prop
  | incl r s => ∀ x y, I.roleExt r x y → I.roleExt s x y
  | trans r => ∀ x y z, I.roleExt r x y → I.roleExt r y z → I.roleExt r x z

/-! ### Knowledge bases -/

/-- A knowledge base `K = (T, A, R)`: a TBox, an ABox and an RBox. Baader, Nutt (2007),
Section 2.2.3.

Deviation: in the source, a knowledge base consists of a TBox and an ABox; the RBox is added for DLs
with role axioms. -/
structure KB (𝒞 : Type v) (R : Type v') (NI : Type u₃) where
  /-- The TBox: the GCIs of the knowledge base. -/
  tbox : TBox 𝒞
  /-- The ABox: the assertions of the knowledge base. -/
  abox : ABox 𝒞 R NI
  /-- The RBox: the role axioms of the knowledge base. Empty in DLs without role axioms. -/
  rbox : RBox R := ∅

variable [ConceptLanguage 𝒞 NC NR NI] [RoleLanguage R NR]

/-- `I` is a model of a knowledge base if it is a model of its TBox and of its ABox and satisfies
the axioms of its RBox. Baader, Nutt (2007), Section 2.2.3.1 (models of an ABox and a TBox). -/
instance : Semantics (KB 𝒞 R NI) NC NR NI where
  Satisfies I K := I ⊨ K.tbox ∧ I ⊨ K.abox ∧ ∀ ax ∈ K.rbox, ax.SatisfiedBy I

/-- `I ⊨ K` iff `I` is a model of the TBox and of the ABox of `K` and satisfies its role
axioms. -/
theorem satisfies_kb {I : Interpretation NC NR NI Δ} {K : KB 𝒞 R NI} :
    I ⊨ K ↔ I ⊨ K.tbox ∧ I ⊨ K.abox ∧ ∀ ax ∈ K.rbox, ax.SatisfiedBy I :=
  -- Holds by definition of satisfaction for knowledge bases.
  Iff.rfl

/-- A knowledge base entails what its TBox entails. -/
theorem KB.entails_of_tbox {β : Type*} [Semantics β NC NR NI] {K : KB 𝒞 R NI} {b : β}
    (h : K.tbox ⊫ b) : K ⊫ b :=
  -- A model of `K` is a model of its TBox, hence satisfies `b`.
  fun Δ _ I hI ↦ h Δ I hI.1

/-- A knowledge base entails what its ABox entails. -/
theorem KB.entails_of_abox {β : Type*} [Semantics β NC NR NI] {K : KB 𝒞 R NI} {b : β}
    (h : K.abox ⊫ b) : K ⊫ b :=
  -- A model of `K` is a model of its ABox, hence satisfies `b`.
  fun Δ _ I hI ↦ h Δ I hI.2.1

end DL

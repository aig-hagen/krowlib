/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.Basic

/-!
# The description logic EL

Syntax and semantics of the concepts of EL, the description logic with the constructors `⊤`,
conjunction and existential restriction. TBoxes, models and subsumption are those of
`DescriptionLogic/Basic.lean`. Baader, Horrocks, Lutz, Sattler (2017), Chapter 6;
Baader, Brandt, Lutz (2005).

## Main definitions

* `EL.Concept NC R NI`: the EL concepts over the concept names `NC` and the role expressions `R`.
* `EL.Concept.ext I C` (`C^I`): the extension of `C` in the interpretation `I`.

## Main results

* `EL.consistent`: every EL TBox is consistent.
* `EL.satisfiableWrt`: every EL concept is satisfiable with respect to every EL TBox.

## Conventions

* The letters of `DescriptionLogic/Basic.lean`: concept names `A`, role expressions `r`, concepts
  `C`, `D`, interpretations `I`.
* Notation after `open DL`: `⊤`, `C ⊓ D`, `∃[r] C`; `Concept.atom A` for a concept name.

## Implementation notes

* EL has its own inductive type and is not a fragment of ALC given by a predicate, so that
  inductions on EL concepts have four cases. The embedding into ALC is in
  `DescriptionLogic/ALC/FromEL.lean`.
* The type of role expressions `R` is a parameter; plain EL is the case `R = NR` of role names.
* The parameter `NI` of individual names is not used by the constructors. It makes the type of
  concepts determine the whole signature (see `DescriptionLogic/Basic.lean`).

## References

* F. Baader, I. Horrocks, C. Lutz, U. Sattler, *An Introduction to Description Logic*, Cambridge
  University Press (2017), Chapter 6.
* F. Baader, S. Brandt, C. Lutz, *Pushing the EL envelope*, IJCAI 2005.
-/

@[expose] public section

namespace EL

open DL

universe u₁ u₂ u₃ v w

/-! ### Syntax -/

/-- The concepts of EL over the concept names `NC` and the role expressions `R`:
`C ::= A | ⊤ | C ⊓ D | ∃r.C`. Baader et al. (2017), Chapter 6. -/
inductive Concept (NC : Type u₁) (R : Type v) (NI : Type u₃) : Type (max u₁ v) where
  /-- A concept name `A`. -/
  | atom (A : NC) : Concept NC R NI
  /-- The top concept `⊤`. -/
  | top : Concept NC R NI
  /-- The conjunction `C ⊓ D`. -/
  | inf (C D : Concept NC R NI) : Concept NC R NI
  /-- The existential restriction `∃r.C`. -/
  | ex (r : R) (C : Concept NC R NI) : Concept NC R NI
  deriving DecidableEq

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {R : Type v} {Δ : Type w}

namespace Concept

/-- `⊤` is the constructor `top`. -/
instance : Top (Concept NC R NI) := ⟨top⟩

/-- `C ⊓ D` is the constructor `inf`. -/
instance : Min (Concept NC R NI) := ⟨inf⟩

/-- `∃[r] C` is the constructor `ex`. -/
instance : HasEx R (Concept NC R NI) := ⟨ex⟩

/-- Induction on EL concepts, with the cases stated in the notation `⊤`, `C ⊓ D`, `∃[r] C`.
This is the principle the `induction` tactic uses. -/
@[induction_eliminator]
protected theorem induction {motive : Concept NC R NI → Prop} (atom : ∀ A, motive (atom A))
    (top : motive ⊤) (inf : ∀ C D, motive C → motive D → motive (C ⊓ D))
    (ex : ∀ r C, motive C → motive (∃[r] C)) : ∀ C, motive C
  -- Structural recursion: each constructor is the notation of the corresponding case.
  | .atom A => atom A
  | .top => top
  | .inf C D => inf C D (Concept.induction atom top inf ex C) (Concept.induction atom top inf ex D)
  | .ex r C => ex r C (Concept.induction atom top inf ex C)

/-- Case distinction on EL concepts, with the cases stated in the notation `⊤`, `C ⊓ D`,
`∃[r] C`. This is the principle the `cases` tactic uses. -/
@[cases_eliminator]
protected theorem cases {motive : Concept NC R NI → Prop} (atom : ∀ A, motive (atom A))
    (top : motive ⊤) (inf : ∀ C D, motive (C ⊓ D)) (ex : ∀ r C, motive (∃[r] C)) :
    ∀ C, motive C :=
  -- Induction in which the induction hypotheses are not used.
  Concept.induction atom top (fun C D _ _ ↦ inf C D) (fun r C _ ↦ ex r C)

/-! ### Semantics -/

variable [RoleLanguage R NR] {I : Interpretation NC NR NI Δ} {C D : Concept NC R NI} {x : Δ}

/-- `C^I`: the extension of the concept `C` in the interpretation `I`.
Baader et al. (2017), Chapter 6. -/
def ext (I : Interpretation NC NR NI Δ) : Concept NC R NI → Set Δ
  | atom A => I.concept A
  | top => Set.univ
  | inf C D => C.ext I ∩ D.ext I
  -- The elements with an `r`-successor in `C^I`.
  | ex r C => {x | ∃ y, I.roleExt r x y ∧ y ∈ C.ext I}

/-- EL concepts are a concept language. -/
instance : ConceptLanguage (Concept NC R NI) NC NR NI := ⟨ext⟩

/-- The extension of the concept language is `Concept.ext`. -/
@[simp] theorem conceptLanguage_ext : DL.ext I C = C.ext I :=
  -- Holds by definition of the instance.
  rfl

/-- `A^I` is the extension the interpretation gives to the concept name `A`. -/
@[simp] theorem ext_atom {A : NC} : (atom A : Concept NC R NI).ext I = I.concept A :=
  -- Holds by definition of `ext`.
  rfl

/-- `⊤^I` is the whole domain. -/
@[simp] theorem ext_top : (⊤ : Concept NC R NI).ext I = Set.univ :=
  -- Holds by definition of `ext`.
  rfl

/-- `(C ⊓ D)^I = C^I ∩ D^I`. -/
@[simp] theorem ext_inf : (C ⊓ D).ext I = C.ext I ∩ D.ext I :=
  -- Holds by definition of `ext`.
  rfl

/-- `x ∈ (∃r.C)^I` iff `x` has an `r`-successor in `C^I`. -/
@[simp] theorem mem_ext_ex {r : R} : x ∈ (∃[r] C).ext I ↔ ∃ y, I.roleExt r x y ∧ y ∈ C.ext I :=
  -- Holds by definition of `ext`.
  Iff.rfl

end Concept

/-! ### Consistency -/

/-- The interpretation with one element that is in every concept name and is its own successor
for every role. -/
def full (NC : Type u₁) (NR : Type u₂) (NI : Type u₃) :
    Interpretation NC NR NI PUnit.{max u₁ u₂ u₃ + 1} where
  concept _ := Set.univ
  role _ _ _ := True
  ind _ := PUnit.unit

/-- In the one-element interpretation `full`, every EL concept over the role names contains the
element. -/
theorem ext_full (C : Concept NC NR NI) : C.ext (full NC NR NI) = Set.univ := by
  -- Induction on `C`.
  induction C with
  -- Concept names and `⊤` are interpreted as the whole domain.
  | atom A => rfl
  | top => rfl
  -- Conjunction: the intersection of the whole domain with itself.
  | inf C D ihC ihD => simp [ihC, ihD]
  -- Existential restriction: every element is its own `r`-successor and is in `C^I`.
  | ex r C ih => exact Set.eq_univ_of_forall fun x ↦ ⟨x, trivial, ih ▸ Set.mem_univ x⟩

/-- The one-element interpretation `full` satisfies every EL concept inclusion. -/
theorem satisfies_full (g : GCI (Concept NC NR NI)) : full NC NR NI ⊨ g := by
  -- Write `g` as `C ⊑ D`; we have to show `C^I ⊆ D^I`.
  obtain ⟨C, D⟩ := g
  rw [satisfies_gci, Concept.conceptLanguage_ext, Concept.conceptLanguage_ext]
  -- `D^I` is the whole domain.
  rw [ext_full D]
  exact Set.subset_univ _

/-- Every EL TBox is consistent: EL cannot express a contradiction.
Baader et al. (2017), Chapter 6. -/
theorem consistent (T : TBox (Concept NC NR NI)) : Consistent T :=
  -- The one-element interpretation `full` satisfies every inclusion of `T`.
  ⟨PUnit, ⟨PUnit.unit⟩, full NC NR NI, fun g _ ↦ satisfies_full g⟩

/-- Every EL concept is satisfiable with respect to every EL TBox. -/
theorem satisfiableWrt (T : TBox (Concept NC NR NI)) (C : Concept NC NR NI) :
    SatisfiableWrt T C := by
  -- `full` is a model of `T`; it remains to give an element of `C^I`.
  refine ⟨PUnit, full NC NR NI, fun g _ ↦ satisfies_full g, PUnit.unit, ?_⟩
  -- `C^I` is the whole domain.
  rw [Concept.conceptLanguage_ext, ext_full C]
  exact Set.mem_univ _

end EL

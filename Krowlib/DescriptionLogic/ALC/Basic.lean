/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.Basic

/-!
# The description logic ALC

Syntax and semantics of the concepts of ALC, the description logic with all Boolean constructors,
existential restriction and value restriction. TBoxes, models and subsumption are those of
`DescriptionLogic/Basic.lean`. Baader, Nutt (2007), Section 2.2.1; the logic was introduced by
Schmidt-Schauß, Smolka (1991).

## Main definitions

* `ALC.Concept NC R NI`: the ALC concepts over the concept names `NC` and the role expressions
  `R`.
* `ALC.Concept.ext I C` (`C^I`): the extension of `C` in the interpretation `I`.

## Main results

* `ALC.Concept.ext_all`, `ALC.Concept.ext_sup`, `ALC.Concept.ext_bot'`: the constructors `∀`, `⊔`
  and `⊥` are definable from `∃`, `⊓`, `⊤` and `¬`.
* `ALC.satisfiableWrt_iff_not_entails`: `C` is satisfiable with respect to `Γ` iff `Γ` does not
  entail `C ⊑ ⊥`.
* `ALC.entails_gci_iff_not_satisfiableWrt`: `Γ` entails `C ⊑ D` iff `C ⊓ ¬D` is unsatisfiable with
  respect to `Γ`.

## Conventions

* The letters of `DescriptionLogic/Basic.lean`: concept names `A`, role expressions `r`, concepts
  `C`, `D`, interpretations `I`.
* Notation after `open DL`: `⊤`, `⊥`, `∼C`, `C ⊓ D`, `C ⊔ D`, `∃[r] C`, `∀[r] C`;
  `Concept.atom A` for a concept name.

## Implementation notes

* All of `⊤`, `⊥`, `¬`, `⊓`, `⊔`, `∃`, `∀` are constructors, as in the source. Negation normal
  form is then a property of concepts of this type, and EL embeds constructor by constructor.
  The price is eight cases in inductions; the lemmas `ext_all`, `ext_sup` and `ext_bot'` reduce
  the cases of the definable constructors to the others.
* The type of role expressions `R` is a parameter; plain ALC is the case `R = NR` of role names.
  With role expressions that have inverses the same type gives the concepts of ALCI.
* The parameter `NI` of individual names is not used by the constructors. It makes the type of
  concepts determine the whole signature (see `DescriptionLogic/Basic.lean`).
* ALC has its own syntax and is not defined through CSLib's modal logic; the translation into
  Hennessy–Milner logic is in `Logic/HML/FromALC.lean`.

## References

* F. Baader, W. Nutt, *Basic Description Logics*, Chapter 2 of F. Baader, D. Calvanese,
  D. L. McGuinness, D. Nardi, P. F. Patel-Schneider (eds.), *The Description Logic Handbook*, 2nd
  ed., Cambridge University Press (2007).
* M. Schmidt-Schauß, G. Smolka, *Attributive concept descriptions with complements*, Artificial
  Intelligence 48 (1991).
-/

@[expose] public section

namespace ALC

open DL

universe u₁ u₂ u₃ v v' w

/-! ### Syntax -/

/-- The concepts of ALC over the concept names `NC` and the role expressions `R`:
`C ::= A | ⊤ | ⊥ | ¬C | C ⊓ D | C ⊔ D | ∃r.C | ∀r.C`. Baader, Nutt (2007), Sections 2.2.1.1 and
2.2.1.2. -/
inductive Concept (NC : Type u₁) (R : Type v) (NI : Type u₃) : Type (max u₁ v) where
  /-- A concept name `A`. -/
  | atom (A : NC) : Concept NC R NI
  /-- The top concept `⊤`. -/
  | top : Concept NC R NI
  /-- The bottom concept `⊥`. -/
  | bot : Concept NC R NI
  /-- The negation `¬C`. -/
  | not (C : Concept NC R NI) : Concept NC R NI
  /-- The conjunction `C ⊓ D`. -/
  | inf (C D : Concept NC R NI) : Concept NC R NI
  /-- The disjunction `C ⊔ D`. -/
  | sup (C D : Concept NC R NI) : Concept NC R NI
  /-- The existential restriction `∃r.C`. -/
  | ex (r : R) (C : Concept NC R NI) : Concept NC R NI
  /-- The value restriction `∀r.C`. -/
  | all (r : R) (C : Concept NC R NI) : Concept NC R NI
  deriving DecidableEq

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {R : Type v} {Δ : Type w}

namespace Concept

/-- `⊤` is the constructor `top`. -/
instance : Top (Concept NC R NI) := ⟨top⟩

/-- `⊥` is the constructor `bot`. -/
instance : Bot (Concept NC R NI) := ⟨bot⟩

/-- `∼C` is the constructor `not`. -/
instance : HasNeg (Concept NC R NI) := ⟨not⟩

/-- `C ⊓ D` is the constructor `inf`. -/
instance : Min (Concept NC R NI) := ⟨inf⟩

/-- `C ⊔ D` is the constructor `sup`. -/
instance : Max (Concept NC R NI) := ⟨sup⟩

/-- `∃[r] C` is the constructor `ex`. -/
instance : HasEx R (Concept NC R NI) := ⟨ex⟩

/-- `∀[r] C` is the constructor `all`. -/
instance : HasAll R (Concept NC R NI) := ⟨all⟩

/-- Induction on ALC concepts, with the cases stated in the notation `⊤`, `⊥`, `∼C`, `C ⊓ D`,
`C ⊔ D`, `∃[r] C`, `∀[r] C`. This is the principle the `induction` tactic uses. -/
@[induction_eliminator]
protected theorem induction {motive : Concept NC R NI → Prop} (atom : ∀ A, motive (atom A))
    (top : motive ⊤) (bot : motive ⊥) (neg : ∀ C, motive C → motive (∼C))
    (inf : ∀ C D, motive C → motive D → motive (C ⊓ D))
    (sup : ∀ C D, motive C → motive D → motive (C ⊔ D))
    (ex : ∀ r C, motive C → motive (∃[r] C)) (all : ∀ r C, motive C → motive (∀[r] C)) :
    ∀ C, motive C
  -- Structural recursion: each constructor is the notation of the corresponding case.
  | .atom A => atom A
  | .top => top
  | .bot => bot
  | .not C => neg C (Concept.induction atom top bot neg inf sup ex all C)
  | .inf C D => inf C D (Concept.induction atom top bot neg inf sup ex all C)
      (Concept.induction atom top bot neg inf sup ex all D)
  | .sup C D => sup C D (Concept.induction atom top bot neg inf sup ex all C)
      (Concept.induction atom top bot neg inf sup ex all D)
  | .ex r C => ex r C (Concept.induction atom top bot neg inf sup ex all C)
  | .all r C => all r C (Concept.induction atom top bot neg inf sup ex all C)

/-- Case distinction on ALC concepts, with the cases stated in the notation of
`Concept.induction`. This is the principle the `cases` tactic uses. -/
@[cases_eliminator]
protected theorem cases {motive : Concept NC R NI → Prop} (atom : ∀ A, motive (atom A))
    (top : motive ⊤) (bot : motive ⊥) (neg : ∀ C, motive (∼C)) (inf : ∀ C D, motive (C ⊓ D))
    (sup : ∀ C D, motive (C ⊔ D)) (ex : ∀ r C, motive (∃[r] C)) (all : ∀ r C, motive (∀[r] C)) :
    ∀ C, motive C :=
  -- Induction in which the induction hypotheses are not used.
  Concept.induction atom top bot (fun C _ ↦ neg C) (fun C D _ _ ↦ inf C D)
    (fun C D _ _ ↦ sup C D) (fun r C _ ↦ ex r C) (fun r C _ ↦ all r C)

/-! ### Semantics -/

variable [RoleLanguage R NR] {I : Interpretation NC NR NI Δ} {C D : Concept NC R NI} {r : R}
  {x : Δ}

/-- `C^I`: the extension of the concept `C` in the interpretation `I`.
Baader, Nutt (2007), Sections 2.2.1.1 and 2.2.1.2. -/
def ext (I : Interpretation NC NR NI Δ) : Concept NC R NI → Set Δ
  | atom A => I.concept A
  | top => Set.univ
  | bot => ∅
  -- The complement is taken in the domain `Δ`.
  | not C => (C.ext I)ᶜ
  | inf C D => C.ext I ∩ D.ext I
  | sup C D => C.ext I ∪ D.ext I
  -- The elements with an `r`-successor in `C^I`.
  | ex r C => {x | ∃ y, I.roleExt r x y ∧ y ∈ C.ext I}
  -- The elements all of whose `r`-successors are in `C^I`.
  | all r C => {x | ∀ y, I.roleExt r x y → y ∈ C.ext I}

/-- ALC concepts are a concept language. -/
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

/-- `⊥^I` is empty. -/
@[simp] theorem ext_bot : (⊥ : Concept NC R NI).ext I = ∅ :=
  -- Holds by definition of `ext`.
  rfl

/-- `(¬C)^I` is the complement of `C^I` in the domain. -/
@[simp] theorem ext_neg : (∼C).ext I = (C.ext I)ᶜ :=
  -- Holds by definition of `ext`.
  rfl

/-- `(C ⊓ D)^I = C^I ∩ D^I`. -/
@[simp] theorem ext_inf : (C ⊓ D).ext I = C.ext I ∩ D.ext I :=
  -- Holds by definition of `ext`.
  rfl

/-- `(C ⊔ D)^I = C^I ∪ D^I`. -/
@[simp] theorem ext_sup : (C ⊔ D).ext I = C.ext I ∪ D.ext I :=
  -- Holds by definition of `ext`.
  rfl

/-- `x ∈ (∃r.C)^I` iff `x` has an `r`-successor in `C^I`. -/
@[simp] theorem mem_ext_ex : x ∈ (∃[r] C).ext I ↔ ∃ y, I.roleExt r x y ∧ y ∈ C.ext I :=
  -- Holds by definition of `ext`.
  Iff.rfl

/-- `x ∈ (∀r.C)^I` iff all `r`-successors of `x` are in `C^I`. -/
@[simp] theorem mem_ext_all : x ∈ (∀[r] C).ext I ↔ ∀ y, I.roleExt r x y → y ∈ C.ext I :=
  -- Holds by definition of `ext`.
  Iff.rfl

/-! ### Definable constructors -/

/-- `⊥` is definable: `⊥^I = (¬⊤)^I`. -/
theorem ext_bot' : (⊥ : Concept NC R NI).ext I = (∼⊤ : Concept NC R NI).ext I := by
  -- The complement of the whole domain is empty.
  simp

/-- `⊔` is definable: `(C ⊔ D)^I = (¬(¬C ⊓ ¬D))^I` (De Morgan). -/
theorem ext_sup' : (C ⊔ D).ext I = (∼(∼C ⊓ ∼D)).ext I := by
  -- De Morgan's law for the complement of an intersection of sets.
  simp

/-- `∀` is definable: `(∀r.C)^I = (¬∃r.¬C)^I`. -/
theorem ext_all : (∀[r] C).ext I = (∼∃[r] ∼C).ext I := by
  -- Compare the elements: all `r`-successors of `x` are in `C^I` iff none is outside of it.
  ext x
  simp

/-- Double negation: `(¬¬C)^I = C^I`. -/
theorem ext_neg_neg : (∼∼C).ext I = C.ext I := by
  -- The complement of the complement of a set is the set.
  simp

end Concept

/-! ### Satisfiability and subsumption -/

variable [RoleLanguage R NR] {κ : Type v'} [Semantics κ NC NR NI] {Γ : κ} {C D : Concept NC R NI}

/-- `C` is satisfiable with respect to `Γ` iff `Γ` does not entail `C ⊑ ⊥`.
Baader, Nutt (2007), Proposition 2.13(1).

Deviation: stated for satisfiability instead of unsatisfiability, and with respect to any `Γ` with a
satisfaction relation instead of a TBox. -/
theorem satisfiableWrt_iff_not_entails : SatisfiableWrt Γ C ↔ ¬(Γ ⊫ C ⊑ ⊥) := by
  constructor
  · -- (→) Let `I` be a model of `Γ` with `x ∈ C^I`, and suppose `Γ` entails `C ⊑ ⊥`.
    rintro ⟨Δ, I, hI, x, hx⟩ h
    -- The domain of `I` is nonempty, since it contains `x`.
    have : Nonempty Δ := ⟨x⟩
    -- Then `x ∈ ⊥^I = ∅`, which is impossible.
    exact h Δ I hI hx
  · -- (←) Suppose `Γ` does not entail `C ⊑ ⊥`: some model `I` of `Γ` has `C^I ⊈ ⊥^I`.
    intro h
    simp only [Entails, not_forall] at h
    obtain ⟨Δ, _, I, hI, hC⟩ := h
    -- So `C^I` is not empty, i.e. it has an element.
    rw [satisfies_gci, Concept.conceptLanguage_ext, Concept.conceptLanguage_ext, Concept.ext_bot,
      Set.subset_empty_iff, ← Ne, Set.ne_empty_iff_nonempty] at hC
    exact ⟨Δ, I, hI, hC⟩

/-- Subsumption reduces to unsatisfiability: `Γ` entails `C ⊑ D` iff `C ⊓ ¬D` is not satisfiable
with respect to `Γ`. Baader, Nutt (2007), Proposition 2.14(1).

Deviation: with respect to any `Γ` with a satisfaction relation instead of a TBox. -/
theorem entails_gci_iff_not_satisfiableWrt : Γ ⊫ C ⊑ D ↔ ¬SatisfiableWrt Γ (C ⊓ ∼D) := by
  constructor
  · -- (→) Let `I` be a model of `Γ` with `x ∈ C^I` and `x ∉ D^I`.
    rintro h ⟨Δ, I, hI, x, hxC, hxD⟩
    -- The domain of `I` is nonempty, since it contains `x`.
    have : Nonempty Δ := ⟨x⟩
    -- But `C^I ⊆ D^I` since `Γ` entails `C ⊑ D`, a contradiction.
    exact hxD (h Δ I hI hxC)
  · -- (←) Let `I` be a model of `Γ` and `x ∈ C^I`; we show `x ∈ D^I` by contradiction.
    intro h Δ _ I hI x hxC
    by_contra hxD
    -- Otherwise `x` is in `(C ⊓ ¬D)^I`, so `C ⊓ ¬D` is satisfiable with respect to `Γ`.
    exact h ⟨Δ, I, hI, x, hxC, hxD⟩

end ALC

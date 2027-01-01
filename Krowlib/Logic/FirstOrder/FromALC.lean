/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.ALC.Basic
public import Krowlib.Logic.FirstOrder.Basic

/-!
# ALC as a fragment of first-order logic

The standard translation of ALC into first-order logic: concept names become unary relation symbols,
role names binary ones and individual names constants. A concept becomes a formula with one free
variable and a GCI `C ⊑ D` the sentence `∀x (π_x(C) → π_x(D))`. The translation preserves extensions
and preserves and reflects entailment. Baader, Nutt (2007), Section 2.2.1.3, for concepts; the
source does not translate GCIs, individual names and entailment there.

## Main definitions

* `ALC.language NC R NI`: the first-order signature of a description logic signature.
* `ALC.structureOf I`, `ALC.interpretationOf M`: interpretations as structures and back.
* `ALC.Concept.toBounded C n`: the standard translation of the concept `C`.
* `ALC.toSentence g`: the sentence of the GCI `g`.

## Main results

* `ALC.Concept.realize_toBounded`: the translation preserves extensions.
* `ALC.satisfies_iff_realize_toSentence`: `I ⊨ g` iff the structure of `I` satisfies the sentence
  of `g`.
* `ALC.entails_iff_models_toSentence`: a TBox entails a GCI iff the sentences of the TBox entail the
  sentence of the GCI in first-order logic.

## Implementation notes

* The free variable of `C.toBounded n` is the last of `n + 1` bound variables in scope (de Bruijn
  levels, as in Mathlib). Two variables that are used alternately would suffice, so ALC lies in the
  two-variable fragment; this is not formalized.
* The preservation of extensions holds for every type `R` of role expressions, each of which becomes
  a relation symbol. Entailment is transferred for role names only, since a structure can interpret
  the symbols of complex role expressions arbitrarily.

## References

* F. Baader, W. Nutt, *Basic Description Logics*, Chapter 2 of F. Baader, D. Calvanese,
  D. L. McGuinness, D. Nardi, P. F. Patel-Schneider (eds.), *The Description Logic Handbook*, 2nd
  ed., Cambridge University Press (2007).
-/

@[expose] public section

namespace ALC

open DL FirstOrder FirstOrder.Language

universe u₁ u₂ u₃ v w

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {R : Type v} {Δ : Type w}

/-! ### Signature and structures -/

/-- The function symbols of the first-order signature: a constant for each individual name. -/
inductive FOFunc (NI : Type u₃) : ℕ → Type u₃ where
  /-- The constant of the individual name `a`. -/
  | ind (a : NI) : FOFunc NI 0

/-- The relation symbols of the first-order signature: a unary one for each concept name and a
binary one for each role expression. -/
inductive FORel (NC : Type u₁) (R : Type v) : ℕ → Type (max u₁ v) where
  /-- The unary relation symbol of the concept name `A`. -/
  | concept (A : NC) : FORel NC R 1
  /-- The binary relation symbol of the role expression `r`. -/
  | role (r : R) : FORel NC R 2

/-- The first-order signature of the description logic signature.
Baader, Nutt (2007), Section 2.2.1.3.

Deviation: the constants for individual names are added. -/
def language (NC : Type u₁) (R : Type v) (NI : Type u₃) : Language.{u₃, max u₁ v} :=
  ⟨FOFunc NI, FORel NC R⟩

/-- The first-order structure of an interpretation. -/
@[instance_reducible]
def structureOf [RoleLanguage R NR] (I : Interpretation NC NR NI Δ) :
    (language NC R NI).Structure Δ where
  -- The constant of `a` denotes `a^I`.
  funMap := fun {_} f _ ↦ match f with
    | .ind a => I.ind a
  -- The relation symbols denote the extensions of the concept names and role expressions.
  RelMap := fun {_} P xs ↦ match P with
    | .concept A => xs 0 ∈ I.concept A
    | .role r => I.roleExt r (xs 0) (xs 1)

/-- The interpretation of a first-order structure. -/
def interpretationOf (M : Type w) [(language NC NR NI).Structure M] :
    Interpretation NC NR NI M where
  concept A := {x | Structure.RelMap (L := language NC NR NI) (FORel.concept A) ![x]}
  role r x y := Structure.RelMap (L := language NC NR NI) (FORel.role r) ![x, y]
  ind a := Structure.funMap (L := language NC NR NI) (FOFunc.ind a) ![]

/-- Every structure is the structure of its interpretation. -/
theorem structureOf_interpretationOf (M : Type w) [S : (language NC NR NI).Structure M] :
    structureOf (R := NR) (interpretationOf M) = S := by
  -- Compare the function symbols and the relation symbols.
  refine Structure.ext ?_ ?_
  · -- A function symbol is a constant, applied to the only tuple of length `0`.
    funext n f xs
    cases f with
    | ind a => exact congrArg (S.funMap (FOFunc.ind a)) (Subsingleton.elim ![] xs)
  · -- A relation symbol is applied to a tuple of length `1` or `2`, which is given by its entries.
    funext n P xs
    cases P with
    | concept A => exact congrArg (S.RelMap (FORel.concept A)) (List.ofFn_inj.1 rfl)
    | role r => exact congrArg (S.RelMap (FORel.role r)) (List.ofFn_inj.1 rfl)

/-! ### The standard translation -/

/-- The standard translation `π_x(C)`: a formula that holds iff the value of the last of the `n + 1`
bound variables in scope is in the extension of `C`. Baader, Nutt (2007), Section 2.2.1.3 (`φ_C`).

Deviation: the new variable of a restriction is given by de Bruijn levels instead of a name. -/
def Concept.toBounded : Concept NC R NI → (n : ℕ) →
    (language NC R NI).BoundedFormula Empty (n + 1)
  -- `A(x)` for a concept name `A`.
  | .atom A, n =>
    Relations.boundedFormula₁ (L := language NC R NI) (FORel.concept A) (&(Fin.last n))
  -- The Boolean constructors are the first-order connectives.
  | .top, _ => ⊤
  | .bot, _ => ⊥
  | .not C, n => BoundedFormula.not (C.toBounded n)
  | .inf C D, n => C.toBounded n ⊓ D.toBounded n
  | .sup C D, n => C.toBounded n ⊔ D.toBounded n
  -- `∃y (r(x, y) ∧ π_y(C))`, where `y` is the new last variable.
  | .ex r C, n => ∃' (Relations.boundedFormula₂ (L := language NC R NI) (FORel.role r)
      (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) ⊓ C.toBounded (n + 1))
  -- `∀y (r(x, y) → π_y(C))`, where `y` is the new last variable.
  | .all r C, n => ∀' (Relations.boundedFormula₂ (L := language NC R NI) (FORel.role r)
      (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) ⟹ C.toBounded (n + 1))

/-- The sentence `∀x (π_x(C) → π_x(D))` of the GCI `C ⊑ D`. -/
def toSentence (g : GCI (Concept NC R NI)) : (language NC R NI).Sentence :=
  ∀' (g.lhs.toBounded 0 ⟹ g.rhs.toBounded 0)

/-- In the structure of `I`, the atomic formula `r(x, y)` for the last two variables holds iff they
are related by `r^I`. -/
theorem realize_role [RoleLanguage R NR] (I : Interpretation NC NR NI Δ) (r : R) (n : ℕ)
    (xs : Fin (n + 1) → Δ) (y : Δ) :
    letI := structureOf (R := R) I
    (Relations.boundedFormula₂ (L := language NC R NI) (α := Empty) (FORel.role r)
      (&(Fin.last n).castSucc) (&(Fin.last (n + 1)))).Realize
        (Empty.elim : Empty → Δ) (Fin.snoc xs y) ↔ I.roleExt r (xs (Fin.last n)) y := by
  let _ := structureOf (R := R) I
  -- The formula says that `r^I` relates the values of the two variables.
  change I.roleExt r _ _ ↔ _
  -- In the extended assignment, these values are the last entry of `xs` and the new value `y`.
  simp

/-- The standard translation preserves extensions: `π_x(C)` holds in the structure of `I` iff the
value of `x` is in `C^I`. Baader, Nutt (2007), Section 2.2.1.3. -/
theorem Concept.realize_toBounded [RoleLanguage R NR] (I : Interpretation NC NR NI Δ)
    (C : Concept NC R NI) (n : ℕ) (xs : Fin (n + 1) → Δ) :
    letI := structureOf (R := R) I
    (C.toBounded n).Realize (Empty.elim : Empty → Δ) xs ↔ xs (Fin.last n) ∈ C.ext I := by
  let _ := structureOf (R := R) I
  -- Induction on `C`, for all numbers of variables and all assignments.
  induction C using Concept.rec generalizing n with
  -- A concept name: the atomic formula `A(x)` says that the value of `x` is in `A^I`.
  | atom A => exact Iff.rfl
  -- The Boolean constructors: first-order connectives have the same meaning.
  | top => simp [Concept.toBounded, Concept.ext]
  | bot => simp [Concept.toBounded, Concept.ext]
  | not C ih => simp [Concept.toBounded, Concept.ext, ih]
  | inf C D ihC ihD => simp [Concept.toBounded, Concept.ext, ihC, ihD]
  | sup C D ihC ihD => simp [Concept.toBounded, Concept.ext, ihC, ihD]
  | ex r C ih =>
    -- Existential restriction: some `y` with `r(x, y)` satisfies `π_y(C)`, i.e. is in `C^I`.
    simp only [Concept.toBounded, BoundedFormula.realize_ex, BoundedFormula.realize_inf, ih,
      Fin.snoc_last]
    exact exists_congr fun y ↦ and_congr (realize_role I r n xs y) Iff.rfl
  | all r C ih =>
    -- Value restriction: every `y` with `r(x, y)` satisfies `π_y(C)`, i.e. is in `C^I`.
    simp only [Concept.toBounded, BoundedFormula.realize_all, BoundedFormula.realize_imp, ih,
      Fin.snoc_last]
    exact forall_congr' fun y ↦ imp_congr (realize_role I r n xs y) Iff.rfl

/-- An interpretation satisfies a GCI iff its structure satisfies the sentence of the GCI. -/
theorem satisfies_iff_realize_toSentence [RoleLanguage R NR] (I : Interpretation NC NR NI Δ)
    (g : GCI (Concept NC R NI)) :
    letI := structureOf (R := R) I
    I ⊨ g ↔ Δ ⊨ toSentence g := by
  let _ := structureOf (R := R) I
  -- The sentence quantifies over one variable `x`, whose value ranges over the domain. For each
  -- value, it says that membership in `C^I` implies membership in `D^I`.
  refine forall_congr' fun x ↦ ?_
  -- The assignment of the sentence is the empty one, extended by the value `x`.
  have hv : (default : Empty → Δ) = Empty.elim := Subsingleton.elim _ _
  rw [hv]
  refine Iff.trans ?_
    (imp_congr (g.lhs.realize_toBounded I 0 _) (g.rhs.realize_toBounded I 0 _)).symm
  -- The value of the last variable is `x`.
  rw [Fin.snoc_last]
  exact Iff.rfl

/-- A structure satisfies the sentence of a GCI iff its interpretation satisfies the GCI. -/
theorem realize_toSentence_iff (M : Type w) [S : (language NC NR NI).Structure M]
    (g : GCI (Concept NC NR NI)) : M ⊨ toSentence g ↔ interpretationOf M ⊨ g := by
  -- This is the previous theorem for the interpretation of `M`, whose structure is `M` itself.
  have h := satisfies_iff_realize_toSentence (interpretationOf M) g
  rw [structureOf_interpretationOf] at h
  exact h.symm

/-! ### Entailment -/

/-- The translation preserves and reflects entailment: a TBox `T` entails `C ⊑ D` iff the sentences
of `T` entail the sentence of `C ⊑ D` in first-order logic. -/
theorem entails_iff_models_toSentence {T : TBox (Concept NC NR NI)} {C D : Concept NC NR NI} :
    T ⊫ C ⊑ D ↔ (toSentence '' T) ⊨ᵇ toSentence (C ⊑ D) := by
  -- First-order entailment of a sentence: truth in every nonempty model of the theory.
  rw [Theory.models_sentence_iff]
  constructor
  · -- (→) Let `M` be a first-order model of the sentences of `T`.
    intro h M
    -- Its interpretation is a model of `T`, so it satisfies `C ⊑ D`.
    refine (realize_toSentence_iff M _).2 (h M (interpretationOf M) fun g hg ↦ ?_)
    exact (realize_toSentence_iff M g).1 (M.is_model.realize_of_mem _ ⟨g, hg, rfl⟩)
  · -- (←) Let `I` be a model of `T` with a nonempty domain, and take its structure.
    intro h Δ _ I hI
    let _ := structureOf (R := NR) I
    -- It is a first-order model of the sentences of `T`.
    have : Δ ⊨ toSentence '' T := by
      refine ⟨?_⟩
      rintro _ ⟨g, hg, rfl⟩
      exact (satisfies_iff_realize_toSentence I g).1 (hI g hg)
    -- So it satisfies the sentence of `C ⊑ D`, and `I` satisfies `C ⊑ D`.
    exact (satisfies_iff_realize_toSentence I _).2 (h (Theory.ModelType.of _ Δ))

end ALC

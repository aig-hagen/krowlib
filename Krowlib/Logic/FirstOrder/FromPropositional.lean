/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.FirstOrder.Basic
public import Krowlib.Logic.Propositional.Entailment

/-!
# Propositional logic as a fragment of first-order logic

Propositional formulas over the atoms `U` are first-order sentences over the signature with one
nullary relation symbol for each atom and no function symbols. The translation preserves truth,
satisfiability and entailment.

## Main definitions

* `PL.language U`: the first-order signature of the propositional atoms `U`.
* `PL.Formula.toSentence φ`: the first-order sentence of the propositional formula `φ`.
* `PL.structureOf I`: the structure on `PUnit` that makes exactly the atoms of `I` true.
* `PL.interpretationOf M`: the atoms true in a `PL.language U`-structure `M`.

## Main results

* `PL.Formula.realize_toSentence`: `M ⊨ φ.toSentence` iff `interpretationOf M ⊨ φ`.
* `PL.entails_iff_models_toSentence`: `Γ ⊫ φ` iff the translations of `Γ` entail the translation of
  `φ` in first-order logic.
* `PL.satisfiable_iff_isSatisfiable_toSentence`: the same for satisfiability.

## Implementation notes

* Atoms become nullary relation symbols, not constants: a structure then interprets each atom as a
  truth value, independently of its domain.

## References

* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press (2001),
  Section 2.1 (sentential logic as the case of 0-place predicate symbols only).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace PL

universe u

variable {U : Type u}

/-- The relation symbols of the signature of the atoms `U`: the atoms, all nullary. -/
def languageRelations (U : Type u) : ℕ → Type u
  -- The nullary relation symbols are the atoms.
  | 0 => U
  -- There are no relation symbols of positive arity.
  | _ + 1 => PEmpty

/-- The first-order signature of the propositional atoms `U`: a nullary relation symbol for each
atom, and no function symbols. -/
def language (U : Type u) : Language.{0, u} where
  Functions _ := Empty
  Relations := languageRelations U

/-- The signature of the atoms is relational: it has no function symbols. -/
instance : (language U).IsRelational :=
  -- The function symbols of every arity form the empty type.
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The atom `p` as a nullary relation symbol. -/
def atomSymbol (p : U) : (language U).Relations 0 := p

namespace Formula

/-- The first-order sentence of a propositional formula: an atom is a nullary relation, and the
connectives are those of first-order logic. -/
def toSentence : Formula U → (language U).Sentence
  -- An atom is its relation symbol, applied to the empty tuple of terms.
  | atom p => (atomSymbol p).boundedFormula Fin.elim0
  -- Each connective is translated to Mathlib's connective of the same name.
  | bot => ⊥
  | top => ⊤
  | not φ => φ.toSentence.not
  | and φ ψ => φ.toSentence ⊓ ψ.toSentence
  | or φ ψ => φ.toSentence ⊔ ψ.toSentence
  | imp φ ψ => φ.toSentence.imp ψ.toSentence

end Formula

/-! ### Structures and interpretations -/

/-- The atoms true in the `language U`-structure `M`. -/
def interpretationOf (M : Type*) [(language U).Structure M] : Set U :=
  {p | Structure.RelMap (atomSymbol p) (Fin.elim0 : Fin 0 → M)}

/-- The structure on `PUnit` in which exactly the atoms of `I` are true. -/
@[instance_reducible]
def structureOf (I : Set U) : (language U).Structure PUnit.{u + 1} where
  -- Only nullary relation symbols exist; the atom `p` holds iff `p ∈ I`.
  RelMap {n} r _ := match n, r with
    | 0, p => p ∈ I

/-- The structure of `I` has `I` as its interpretation. -/
@[simp] theorem interpretationOf_structureOf (I : Set U) :
    letI := structureOf I
    interpretationOf (U := U) PUnit = I :=
  -- Both sides are `{p | p ∈ I}` by definition.
  rfl

/-- Truth of the translation in a structure is truth in the interpretation of the structure. -/
theorem Formula.realize_toSentence (M : Type*) [(language U).Structure M] (φ : Formula U) :
    M ⊨ φ.toSentence ↔ Formula.Satisfies (interpretationOf M) φ := by
  -- Induction on `φ`.
  induction φ with
  | atom p =>
    -- An atom: the sentence holds iff the relation `p` holds of the empty tuple of values.
    simp only [toSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel]
    -- That empty tuple is `Fin.elim0`, as in the definition of `interpretationOf`, since there is
    -- only one function on `Fin 0`.
    exact iff_of_eq (congrArg _ (funext fun i ↦ i.elim0))
  -- `⊥` and `⊤`: both sides are `False`, resp. `True`.
  | bot => simp [toSentence, Formula.Satisfies]
  | top => simp [toSentence, Formula.Satisfies]
  -- The connectives: Mathlib's semantics of `∼`, `⊓`, `⊔`, `⟹` agrees with `Satisfies`, so the
  -- induction hypotheses combine.
  | not φ ih => simp [toSentence, Formula.Satisfies, ih]
  | and φ ψ ihφ ihψ => simp [toSentence, Formula.Satisfies, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [toSentence, Formula.Satisfies, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp [toSentence, Formula.Satisfies, ihφ, ihψ]

/-- `I` satisfies `φ` iff the structure of `I` satisfies the translation of `φ`. -/
theorem Formula.satisfies_iff_realize_toSentence (I : Set U) (φ : Formula U) :
    Formula.Satisfies I φ ↔ (letI := structureOf I; PUnit.{u + 1} ⊨ φ.toSentence) := by
  -- Work in the structure of `I` on `PUnit`.
  let := structureOf I
  -- The translation holds there iff `φ` holds in its interpretation, which is `I`.
  rw [realize_toSentence, interpretationOf_structureOf]

/-! ### Entailment and satisfiability -/

/-- The first-order theory of a set of propositional formulas. -/
def toTheory (Γ : Set (Formula U)) : (language U).Theory := Formula.toSentence '' Γ

/-- A structure is a model of the translation of `Γ` iff its interpretation is a model of `Γ`. -/
theorem model_toTheory_iff (M : Type*) [(language U).Structure M] (Γ : Set (Formula U)) :
    M ⊨ toTheory Γ ↔ interpretationOf M ∈ models Γ := by
  -- A sentence of the translation is `ψ.toSentence` for some `ψ ∈ Γ`, and it holds in `M` iff
  -- `ψ` holds in the interpretation of `M`.
  simp [toTheory, Theory.model_iff, Formula.realize_toSentence]

/-- Propositional entailment is first-order entailment of the translations. -/
theorem entails_iff_models_toSentence {Γ : Set (Formula U)} {φ : Formula U} :
    Entails Γ φ ↔ toTheory Γ ⊨ᵇ φ.toSentence := by
  -- First-order entailment of a sentence: truth in every (nonempty) model of the theory.
  rw [Theory.models_sentence_iff]
  constructor
  · -- (→) Let `M` be a first-order model of the translation of `Γ`.
    intro h M
    -- It suffices that the interpretation of `M` satisfies `φ`.
    rw [Formula.realize_toSentence]
    -- The interpretation of `M` is a model of `Γ`, so it satisfies `φ` by assumption.
    exact h _ ((model_toTheory_iff M Γ).1 M.is_model)
  · -- (←) Let `I` be a model of `Γ`.
    intro h I hI
    -- Take the structure of `I` on the one-point domain `PUnit`.
    let := structureOf I
    -- It is a model of the translation of `Γ`, since its interpretation `I` is a model of `Γ`.
    have : PUnit ⊨ toTheory Γ := (model_toTheory_iff PUnit Γ).2 hI
    -- So it satisfies the translation of `φ`, and `I` satisfies `φ`.
    exact (Formula.satisfies_iff_realize_toSentence I φ).2 (h (Theory.ModelType.of _ PUnit))

/-- `Γ` is satisfiable iff the translations of `Γ` form a satisfiable first-order theory. -/
theorem satisfiable_iff_isSatisfiable_toSentence {Γ : Set (Formula U)} :
    Satisfiable Γ ↔ (toTheory Γ).IsSatisfiable := by
  constructor
  · -- (→) Let `I` be a model of `Γ`; take its structure on the one-point domain.
    rintro ⟨I, hI⟩
    let := structureOf I
    -- That structure is a model of the translation of `Γ`.
    have : PUnit ⊨ toTheory Γ := (model_toTheory_iff PUnit Γ).2 hI
    -- A nonempty model witnesses satisfiability.
    exact Theory.Model.isSatisfiable PUnit
  · -- (←) The interpretation of a first-order model `M` of the translation is a model of `Γ`.
    rintro ⟨M⟩
    exact ⟨_, (model_toTheory_iff M Γ).1 M.is_model⟩

end PL

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Mathlib.Data.Set.Finite.Basic

/-!
# Propositional logic

Formulas of classical propositional logic over a type of atoms `U`, and their two-valued
semantics, following Enderton (2001), Sections 1.1 and 1.2.

## Main definitions

* `PL.Formula U`: propositional formulas over the atoms `U`, built from atoms, `⊥`, `⊤`, `∼`,
  `⊓`, `⊔` and `⟹`; `φ ⇔ ψ` is derived.
* `PL.Formula.Satisfies I φ` (`I ⊨ φ`): the interpretation `I : Set U`, the set of atoms that are
  true, satisfies `φ`.
* `PL.Formula.atoms φ`: the atoms occurring in `φ`.
* `PL.Formula.subst σ φ`: simultaneous substitution of formulas for atoms.
* `PL.Formula.eval v φ`: the truth value of `φ` under a Boolean valuation, for computation.

## Main results

* `PL.Formula.satisfies_congr`: the truth of `φ` depends only on the atoms of `φ`.
* `PL.Formula.satisfies_subst`: the substitution lemma.
* `PL.Formula.satisfies_iff_eval`: satisfaction agrees with the Boolean evaluator.

## Conventions

* Atoms `p`, `q`, `r`; formulas `φ`, `ψ`, `χ`; sets of formulas `Γ`, `Δ`; interpretations `I`,
  `J`; Boolean valuations `v`; substitutions `σ`.
* Notation, available inside `namespace PL` or after `open PL`: `∼φ`, `φ ⟹ ψ`, `φ ⇔ ψ`, `I ⊨ φ`.
  Conjunction and disjunction are `φ ⊓ ψ` and `φ ⊔ ψ`. The symbols and their precedences are those
  of Mathlib's first-order logic (`Mathlib.ModelTheory.Syntax`), so formulas read the same in both.

## Implementation notes

* An interpretation is the set `I : Set U` of true atoms, as in knowledge representation (and as
  answer sets are), rather than a function `U → Bool`. The Boolean evaluator `eval` serves
  computation only; `satisfies_iff_eval` bridges the two.
* All of `⊥`, `⊤`, `∼`, `⊓`, `⊔`, `⟹` are primitive, so that formulas, and definitions by
  recursion on them, can be checked against the literature without unfolding encodings. Only `⇔`
  is derived.

## References

* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press (2001).
-/

@[expose] public section

namespace PL

universe u v

/-- Formulas of propositional logic over the atoms `U`. Enderton (2001), Section 1.1.

Deviation: Enderton takes `¬, ∧, ∨, →, ↔` as primitive; here `⊥` and `⊤` are primitive too and
`⇔` is derived. -/
inductive Formula (U : Type u) : Type u where
  /-- An atom. -/
  | atom (p : U)
  /-- Falsity `⊥`. -/
  | bot
  /-- Truth `⊤`. -/
  | top
  /-- Negation `∼φ`. -/
  | not (φ : Formula U)
  /-- Conjunction `φ ⊓ ψ`. -/
  | and (φ ψ : Formula U)
  /-- Disjunction `φ ⊔ ψ`. -/
  | or (φ ψ : Formula U)
  /-- Implication `φ ⟹ ψ`. -/
  | imp (φ ψ : Formula U)
  deriving DecidableEq

namespace Formula

variable {U : Type u} {V : Type v}

/-- `⊥` is the constructor `bot`. -/
instance : Bot (Formula U) := ⟨bot⟩

/-- `⊤` is the constructor `top`. -/
instance : Top (Formula U) := ⟨top⟩

/-- Conjunction `φ ⊓ ψ` is the constructor `and`, written as in Mathlib's first-order logic. -/
instance : Min (Formula U) := ⟨and⟩

/-- Disjunction `φ ⊔ ψ` is the constructor `or`, written as in Mathlib's first-order logic. -/
instance : Max (Formula U) := ⟨or⟩

/-- Bi-implication `φ ⇔ ψ`, defined as `(φ ⟹ ψ) ⊓ (ψ ⟹ φ)`. -/
def iff (φ ψ : Formula U) : Formula U := (φ.imp ψ) ⊓ (ψ.imp φ)

/-- `∼φ`: the negation of `φ`. -/
scoped prefix:arg "∼" => Formula.not

/-- `φ ⟹ ψ`: the implication from `φ` to `ψ`. -/
scoped infixr:62 " ⟹ " => Formula.imp

/-- `φ ⇔ ψ`: the bi-implication between `φ` and `ψ`. -/
scoped infixl:61 " ⇔ " => Formula.iff

/-- `bot` is written `⊥`; `simp` normalizes to the notation. -/
@[simp] theorem bot_def : (bot : Formula U) = ⊥ :=
  -- Holds by definition of the `Bot` instance.
  rfl

/-- `top` is written `⊤`; `simp` normalizes to the notation. -/
@[simp] theorem top_def : (top : Formula U) = ⊤ :=
  -- Holds by definition of the `Top` instance.
  rfl

/-- `and φ ψ` is written `φ ⊓ ψ`; `simp` normalizes to the notation. -/
@[simp] theorem and_def (φ ψ : Formula U) : and φ ψ = φ ⊓ ψ :=
  -- Holds by definition of the `Min` instance.
  rfl

/-- `or φ ψ` is written `φ ⊔ ψ`; `simp` normalizes to the notation. -/
@[simp] theorem or_def (φ ψ : Formula U) : or φ ψ = φ ⊔ ψ :=
  -- Holds by definition of the `Max` instance.
  rfl

/-! ### Satisfaction -/

/-- The interpretation `I`, the set of true atoms, satisfies `φ`. Enderton (2001), Section 1.2.

Deviation: Enderton uses truth assignments `v : U → {F, T}`; here the set of atoms assigned `T`. -/
def Satisfies (I : Set U) : Formula U → Prop
  -- An atom is true iff it belongs to the interpretation.
  | atom p => p ∈ I
  | bot => False
  | top => True
  -- The connectives are interpreted by the connectives of Lean's logic.
  | not φ => ¬Satisfies I φ
  | and φ ψ => Satisfies I φ ∧ Satisfies I ψ
  | or φ ψ => Satisfies I φ ∨ Satisfies I ψ
  | imp φ ψ => Satisfies I φ → Satisfies I ψ

/-- `I ⊨ φ`: the interpretation `I` satisfies `φ`. -/
scoped infix:51 " ⊨ " => Formula.Satisfies

variable {I J : Set U} {p : U} {φ ψ : Formula U}

/-- An atom is satisfied iff it is in the interpretation. -/
@[simp] theorem satisfies_atom : I ⊨ atom p ↔ p ∈ I :=
  -- Holds by definition of `Satisfies`.
  Iff.rfl

/-- `⊥` is satisfied by no interpretation. -/
@[simp] theorem satisfies_bot : ¬I ⊨ (⊥ : Formula U) :=
  -- `I ⊨ ⊥` is `False` by definition, so its negation is the identity on `False`.
  id

/-- `⊤` is satisfied by every interpretation. -/
@[simp] theorem satisfies_top : I ⊨ (⊤ : Formula U) :=
  -- `I ⊨ ⊤` is `True` by definition.
  trivial

/-- `∼φ` is satisfied iff `φ` is not. -/
@[simp] theorem satisfies_not : I ⊨ ∼φ ↔ ¬I ⊨ φ :=
  -- Holds by definition of `Satisfies`.
  Iff.rfl

/-- `φ ⊓ ψ` is satisfied iff both conjuncts are. -/
@[simp] theorem satisfies_and : I ⊨ φ ⊓ ψ ↔ I ⊨ φ ∧ I ⊨ ψ :=
  -- Holds by definition of `Satisfies`.
  Iff.rfl

/-- `φ ⊔ ψ` is satisfied iff one of the disjuncts is. -/
@[simp] theorem satisfies_or : I ⊨ φ ⊔ ψ ↔ I ⊨ φ ∨ I ⊨ ψ :=
  -- Holds by definition of `Satisfies`.
  Iff.rfl

/-- `φ ⟹ ψ` is satisfied iff satisfying `φ` implies satisfying `ψ`. -/
@[simp] theorem satisfies_imp : I ⊨ φ ⟹ ψ ↔ (I ⊨ φ → I ⊨ ψ) :=
  -- Holds by definition of `Satisfies`.
  Iff.rfl

/-- `φ ⇔ ψ` is satisfied iff `φ` and `ψ` have the same truth value. -/
@[simp] theorem satisfies_iff : I ⊨ φ ⇔ ψ ↔ (I ⊨ φ ↔ I ⊨ ψ) := by
  -- Unfold `⇔` to two implications, and combine them into a logical equivalence.
  simp only [iff, satisfies_and, satisfies_imp, iff_def]

/-- Satisfaction is decidable when membership in the interpretation is. -/
instance decidableSatisfies (I : Set U) [DecidablePred (· ∈ I)] :
    (φ : Formula U) → Decidable (I ⊨ φ)
  -- An atom: decide membership in `I`.
  | atom p => inferInstanceAs (Decidable (p ∈ I))
  -- The constants: `False` and `True` are decidable.
  | bot => inferInstanceAs (Decidable False)
  | top => inferInstanceAs (Decidable True)
  -- The connectives: combine the decisions for the subformulas.
  | not φ => @instDecidableNot _ (decidableSatisfies I φ)
  | and φ ψ => @instDecidableAnd _ _ (decidableSatisfies I φ) (decidableSatisfies I ψ)
  | or φ ψ => @instDecidableOr _ _ (decidableSatisfies I φ) (decidableSatisfies I ψ)
  | imp φ ψ => @instDecidableForall _ _ (decidableSatisfies I φ) (decidableSatisfies I ψ)

/-! ### Atoms -/

/-- The atoms occurring in `φ`. -/
def atoms : Formula U → Set U
  | atom p => {p}
  -- The constants contain no atoms.
  | bot | top => ∅
  | not φ => φ.atoms
  -- A binary connective has the atoms of both subformulas.
  | and φ ψ | or φ ψ | imp φ ψ => φ.atoms ∪ ψ.atoms

/-- The atoms of `p` are `{p}`. -/
@[simp] theorem atoms_atom : (atom p).atoms = {p} :=
  -- Holds by definition of `atoms`.
  rfl

/-- `⊥` has no atoms. -/
@[simp] theorem atoms_bot : (⊥ : Formula U).atoms = ∅ :=
  -- Holds by definition of `atoms`.
  rfl

/-- `⊤` has no atoms. -/
@[simp] theorem atoms_top : (⊤ : Formula U).atoms = ∅ :=
  -- Holds by definition of `atoms`.
  rfl

/-- `∼φ` has the atoms of `φ`. -/
@[simp] theorem atoms_not : (∼φ).atoms = φ.atoms :=
  -- Holds by definition of `atoms`.
  rfl

/-- `φ ⊓ ψ` has the atoms of `φ` and of `ψ`. -/
@[simp] theorem atoms_and : (φ ⊓ ψ).atoms = φ.atoms ∪ ψ.atoms :=
  -- Holds by definition of `atoms`.
  rfl

/-- `φ ⊔ ψ` has the atoms of `φ` and of `ψ`. -/
@[simp] theorem atoms_or : (φ ⊔ ψ).atoms = φ.atoms ∪ ψ.atoms :=
  -- Holds by definition of `atoms`.
  rfl

/-- `φ ⟹ ψ` has the atoms of `φ` and of `ψ`. -/
@[simp] theorem atoms_imp : (φ ⟹ ψ).atoms = φ.atoms ∪ ψ.atoms :=
  -- Holds by definition of `atoms`.
  rfl

/-- A formula has finitely many atoms. -/
theorem atoms_finite (φ : Formula U) : φ.atoms.Finite := by
  -- Induction on `φ`.
  induction φ with
  -- An atom: a singleton is finite.
  | atom p => exact Set.finite_singleton p
  -- `⊥` and `⊤`: the empty set is finite.
  | bot | top => exact Set.finite_empty
  -- Negation: the atoms are those of `φ`, finite by induction.
  | not φ ih => exact ih
  -- Binary connectives: the union of two finite sets is finite.
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ | imp φ ψ ihφ ihψ => exact ihφ.union ihψ

/-- Coincidence lemma: the truth of `φ` depends only on the atoms occurring in `φ`.
Enderton (2001), Section 1.2. -/
theorem satisfies_congr (h : ∀ p ∈ φ.atoms, p ∈ I ↔ p ∈ J) : I ⊨ φ ↔ J ⊨ φ := by
  -- Induction on `φ`; `h` says that `I` and `J` agree on the atoms of the current formula.
  induction φ with
  -- An atom `p`: `I` and `J` agree on `p` by `h`.
  | atom p => exact h p rfl
  -- `⊥` and `⊤` have the same truth value everywhere.
  | bot | top => rfl
  -- Negation: `φ` has the same atoms as `∼φ`, so the induction hypothesis applies.
  | not φ ih => exact not_congr (ih h)
  -- Binary connectives: the atoms of each subformula are atoms of the whole formula (left or
  -- right part of the union), so the induction hypotheses apply to both subformulas.
  | and φ ψ ihφ ihψ =>
    exact and_congr (ihφ fun p hp ↦ h p (.inl hp)) (ihψ fun p hp ↦ h p (.inr hp))
  | or φ ψ ihφ ihψ =>
    exact or_congr (ihφ fun p hp ↦ h p (.inl hp)) (ihψ fun p hp ↦ h p (.inr hp))
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ fun p hp ↦ h p (.inl hp)) (ihψ fun p hp ↦ h p (.inr hp))

/-! ### Substitution -/

/-- Simultaneous substitution: replace every atom `p` of `φ` by the formula `σ p`. -/
def subst (σ : U → Formula V) : Formula U → Formula V
  -- Atoms are replaced.
  | atom p => σ p
  -- Everything else is kept, and substitution proceeds into the subformulas.
  | bot => ⊥
  | top => ⊤
  | not φ => ∼(φ.subst σ)
  | and φ ψ => φ.subst σ ⊓ ψ.subst σ
  | or φ ψ => φ.subst σ ⊔ ψ.subst σ
  | imp φ ψ => φ.subst σ ⟹ ψ.subst σ

/-- Substitution lemma: `φ[σ]` is true in `I` iff `φ` is true in the interpretation that makes
`p` true iff `σ p` is true in `I`. -/
theorem satisfies_subst (σ : U → Formula V) {I : Set V} :
    I ⊨ φ.subst σ ↔ {p | I ⊨ σ p} ⊨ φ := by
  -- Induction on `φ`.
  induction φ with
  -- An atom `p`: both sides say `I ⊨ σ p`.
  | atom p => rfl
  -- `⊥` and `⊤` are unchanged by substitution.
  | bot | top => rfl
  -- The connectives commute with substitution, so the induction hypotheses combine.
  | not φ ih => exact not_congr ih
  | and φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | or φ ψ ihφ ihψ => exact or_congr ihφ ihψ
  | imp φ ψ ihφ ihψ => exact imp_congr ihφ ihψ

/-- Renaming atoms along `f`. -/
def map (f : U → V) (φ : Formula U) : Formula V := φ.subst (atom ∘ f)

/-- A renamed formula is true in `I` iff the original is true in the preimage of `I`. -/
theorem satisfies_map (f : U → V) {I : Set V} : I ⊨ φ.map f ↔ f ⁻¹' I ⊨ φ :=
  -- Renaming is substitution of atoms; the substitution lemma gives the interpretation
  -- `{p | f p ∈ I}`, which is the preimage `f ⁻¹' I`.
  satisfies_subst _

/-! ### Boolean evaluation -/

/-- The truth value of `φ` under the Boolean valuation `v`. Used for computation; reason with
`Satisfies` and bridge with `satisfies_iff_eval`. -/
def eval (v : U → Bool) : Formula U → Bool
  | atom p => v p
  | bot => false
  | top => true
  | not φ => !φ.eval v
  | and φ ψ => φ.eval v && ψ.eval v
  | or φ ψ => φ.eval v || ψ.eval v
  -- `φ → ψ` is evaluated as `¬φ ∨ ψ`.
  | imp φ ψ => !φ.eval v || ψ.eval v

/-- Satisfaction in `I` is evaluation under the characteristic function of `I`. -/
theorem satisfies_iff_eval [DecidablePred (· ∈ I)] :
    I ⊨ φ ↔ φ.eval (fun p ↦ decide (p ∈ I)) = true := by
  -- Induction on `φ`; in each case unfold `eval` and use the Boolean laws of `simp`.
  induction φ with
  -- An atom: `decide (p ∈ I) = true` iff `p ∈ I`.
  | atom p => simp [eval]
  -- `⊥` and `⊤`: `false` and `true`.
  | bot | top => simp [eval]
  -- Negation, conjunction, disjunction: Boolean `!`, `&&`, `||` agree with `¬`, `∧`, `∨`.
  | not φ ih => simp [eval, ih]
  | and φ ψ ihφ ihψ => simp [eval, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [eval, ihφ, ihψ]
  -- Implication: `!a || b` agrees with `a → b`, which is `¬a ∨ b` classically.
  | imp φ ψ ihφ ihψ => simp [eval, ihφ, ihψ, imp_iff_not_or]

/-- Evaluation under `v` is satisfaction in the set of atoms that `v` makes true. -/
theorem eval_eq_true_iff (v : U → Bool) : φ.eval v = true ↔ {p | v p = true} ⊨ φ := by
  -- Membership in `{p | v p = true}` is decidable (classically suffices for the statement).
  classical
  -- By `satisfies_iff_eval`, the right side evaluates `φ` under `p ↦ decide (v p = true)`.
  rw [satisfies_iff_eval]
  -- That valuation is `v` itself.
  simp

end Formula

end PL

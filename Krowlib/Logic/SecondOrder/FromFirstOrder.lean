/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.SecondOrder.Basic

/-!
# First-order logic as a fragment of second-order logic

Mathlib's first-order formulas embed into second-order formulas over the same signature, constructor
by constructor. The embedding preserves satisfaction and entailment, and its image is exactly the
first-order fragment `SOL.Formula.IsFirstOrder` of formulas without relation variables in scope.

## Main definitions

* `SOL.Formula.ofBoundedFormula φ`: the first-order formula `φ` as a second-order formula, in any
  context of relation variables.
* `SOL.Sentence.ofSentence φ`: the same for sentences.

## Main results

* `SOL.Formula.realize_ofBoundedFormula`: the embedding preserves satisfaction.
* `SOL.Formula.isFirstOrder_iff_exists_eq_ofBoundedFormula`: without relation variables in scope,
  the first-order fragment is the image of the embedding.
* `SOL.Theory.entails_ofSentence_iff`: the embedding preserves and reflects entailment.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SOL

universe u v w z

variable {L : Language.{u, v}} {α : Type w} {n : ℕ} {Γ : List ℕ}

namespace Formula

/-- A first-order formula as a second-order formula. -/
def ofBoundedFormula : {n : ℕ} → L.BoundedFormula α n → Formula L α n Γ
  -- Each of Mathlib's constructors is mapped to the constructor of the same name.
  | _, .falsum => falsum
  | _, .equal t₁ t₂ => equal t₁ t₂
  | _, .rel R ts => rel R ts
  | _, .imp φ ψ => imp (ofBoundedFormula φ) (ofBoundedFormula ψ)
  | _, .all φ => all (ofBoundedFormula φ)

variable {φ ψ : L.BoundedFormula α n}

/-- The embedding maps `⊥` to `⊥`. -/
@[simp] theorem ofBoundedFormula_bot :
    (ofBoundedFormula (⊥ : L.BoundedFormula α n) : Formula L α n Γ) = ⊥ :=
  -- Holds by definition of `ofBoundedFormula`.
  rfl

/-- The embedding maps `⟹` to `⟹`. -/
@[simp] theorem ofBoundedFormula_imp :
    (ofBoundedFormula (φ.imp ψ) : Formula L α n Γ) = ofBoundedFormula φ ⟹ ofBoundedFormula ψ :=
  -- Holds by definition of `ofBoundedFormula`.
  rfl

/-- The embedding maps `∼` to `∼`. -/
@[simp] theorem ofBoundedFormula_not :
    (ofBoundedFormula φ.not : Formula L α n Γ) = ∼(ofBoundedFormula φ) :=
  -- Both negations are defined as `· ⟹ ⊥`.
  rfl

/-- The embedding maps `⊤` to `⊤`. -/
@[simp] theorem ofBoundedFormula_top :
    (ofBoundedFormula (⊤ : L.BoundedFormula α n) : Formula L α n Γ) = ⊤ :=
  -- Both `⊤` are defined as `∼⊥`.
  rfl

/-- The embedding maps `⊓` to `⊓`. -/
@[simp] theorem ofBoundedFormula_inf :
    (ofBoundedFormula (φ ⊓ ψ) : Formula L α n Γ) = ofBoundedFormula φ ⊓ ofBoundedFormula ψ :=
  -- Both conjunctions are defined as `∼(φ ⟹ ∼ψ)`.
  rfl

/-- The embedding maps `⊔` to `⊔`. -/
@[simp] theorem ofBoundedFormula_sup :
    (ofBoundedFormula (φ ⊔ ψ) : Formula L α n Γ) = ofBoundedFormula φ ⊔ ofBoundedFormula ψ :=
  -- Both disjunctions are defined as `∼φ ⟹ ψ`.
  rfl

/-- The embedding maps `⇔` to `⇔`. -/
@[simp] theorem ofBoundedFormula_iff :
    (ofBoundedFormula (φ.iff ψ) : Formula L α n Γ) = ofBoundedFormula φ ⇔ ofBoundedFormula ψ :=
  -- Both bi-implications are defined as `(φ ⟹ ψ) ⊓ (ψ ⟹ φ)`.
  rfl

/-- The embedding maps `∃'` to `∃'`. -/
@[simp] theorem ofBoundedFormula_ex {φ : L.BoundedFormula α (n + 1)} :
    (ofBoundedFormula φ.ex : Formula L α n Γ) = (ofBoundedFormula φ).ex :=
  -- Both existential quantifiers are defined as `∼∀'∼φ`.
  rfl

/-- The embedding preserves satisfaction, whatever the relation variables are assigned. -/
@[simp] theorem realize_ofBoundedFormula {M : Type z} [L.Structure M] (φ : L.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) (ρ : RelAssignment M Γ) :
    (ofBoundedFormula φ : Formula L α n Γ).Realize v xs ρ ↔ φ.Realize v xs := by
  -- Induction on `φ`, for all assignments `xs` of the bound variables.
  induction φ with
  -- Atomic formulas: both semantics evaluate the terms in the same way.
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  -- Implication: combine the induction hypotheses.
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ xs) (ihψ xs)
  -- `∀'`: for each value `x`, apply the induction hypothesis to the extended assignment.
  | all φ ih => exact forall_congr' fun x ↦ ih (Fin.snoc xs x)

/-- The image of a first-order formula is first-order. -/
theorem isFirstOrder_ofBoundedFormula (φ : L.BoundedFormula α n) :
    (ofBoundedFormula φ : Formula L α n Γ).IsFirstOrder := by
  -- Induction on `φ`: the embedding never produces a second-order quantifier.
  induction φ with
  -- Atomic formulas are first-order.
  | falsum | equal | rel => trivial
  -- Implication and `∀'`: the subformulas are first-order by induction.
  | imp φ ψ ihφ ihψ => exact ⟨ihφ, ihψ⟩
  | all φ ih => exact ih

/-- Without relation variables in scope, the first-order fragment of second-order logic is the
image of first-order logic. -/
theorem isFirstOrder_iff_exists_eq_ofBoundedFormula {φ : Formula L α n []} :
    φ.IsFirstOrder ↔ ∃ ψ : L.BoundedFormula α n, ofBoundedFormula ψ = φ := by
  -- (←) is `isFirstOrder_ofBoundedFormula`; it remains to find a preimage of a first-order `φ`.
  refine ⟨fun h ↦ ?_, fun ⟨ψ, hψ⟩ ↦ hψ ▸ isFirstOrder_ofBoundedFormula ψ⟩
  -- Generalize the empty context to an arbitrary `Γ` with `Γ = []`, to do induction on `φ`.
  suffices ∀ {n : ℕ} {Γ : List ℕ} (φ : Formula L α n Γ) (hΓ : Γ = []), φ.IsFirstOrder →
      ∃ ψ : L.BoundedFormula α n, ofBoundedFormula ψ = hΓ ▸ φ from this φ rfl h
  intro n Γ φ hΓ h
  -- Induction on `φ`.
  induction φ with
  -- Atomic formulas other than `app`: the Mathlib constructor of the same name is a preimage.
  | falsum => subst hΓ; exact ⟨.falsum, rfl⟩
  | equal t₁ t₂ => subst hΓ; exact ⟨.equal t₁ t₂, rfl⟩
  | rel R ts => subst hΓ; exact ⟨.rel R ts, rfl⟩
  -- `app X _`: there is no relation variable `X` in the empty context.
  | app X => subst hΓ; exact isEmptyElim X
  -- `∀X`: excluded, since `φ` is first-order.
  | all₂ => exact h.elim
  | imp φ ψ ihφ ihψ =>
    -- Implication: take preimages `φ'`, `ψ'` of both sides by induction.
    subst hΓ
    obtain ⟨φ', hφ'⟩ := ihφ rfl h.1
    obtain ⟨ψ', hψ'⟩ := ihψ rfl h.2
    -- Then `φ' ⟹ ψ'` is a preimage of `φ ⟹ ψ`.
    exact ⟨φ'.imp ψ', by rw [ofBoundedFormula_imp, hφ', hψ']⟩
  | all φ ih =>
    -- `∀'`: take a preimage `φ'` of the body by induction; then `∀' φ'` is a preimage.
    subst hΓ
    obtain ⟨φ', hφ'⟩ := ih rfl h
    exact ⟨φ'.all, congrArg Formula.all hφ'⟩

end Formula

/-! ### Sentences and entailment -/

/-- A first-order sentence as a second-order sentence. -/
def Sentence.ofSentence (φ : L.Sentence) : Sentence L := Formula.ofBoundedFormula φ

/-- A first-order sentence and its embedding are true in the same structures. -/
@[simp] theorem Sentence.realize_ofSentence (φ : L.Sentence) (M : Type z) [L.Structure M] :
    (ofSentence φ).Realize M ↔ M ⊨ φ := by
  -- By `realize_ofBoundedFormula`, the embedding is true iff `φ` is, under the same assignments.
  rw [Sentence.Realize, ofSentence, Formula.realize_ofBoundedFormula]
  -- The assignments are functions on `Empty` and `Fin 0`, so they agree with Mathlib's `default`.
  exact iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- A first-order theory as a second-order theory. -/
def Theory.ofTheory (T : L.Theory) : Theory L := Sentence.ofSentence '' T

/-- A structure is a model of the embedded theory iff it is a model of the first-order theory. -/
theorem Theory.model_ofTheory_iff (T : L.Theory) (M : Type z) [L.Structure M] :
    (ofTheory T).Model M ↔ M ⊨ T := by
  -- Each embedded sentence is true in `M` iff the original sentence is.
  simp [Theory.Model, ofTheory, FirstOrder.Language.Theory.model_iff]

/-- The embedding preserves and reflects entailment: first-order consequence is second-order
consequence. -/
theorem Theory.entails_ofSentence_iff (T : L.Theory) (φ : L.Sentence) :
    Theory.ofTheory T ⊨ˢ Sentence.ofSentence φ ↔ T ⊨ᵇ φ := by
  -- First-order entailment of a sentence: truth in every (nonempty) model of the theory. Both
  -- notions quantify over structures in the universe `max u v`.
  rw [FirstOrder.Language.Theory.models_sentence_iff]
  constructor
  · -- (→) A first-order model `M` of `T` is a second-order model of the embedding of `T`, so the
    -- embedding of `φ`, and hence `φ`, is true in `M`.
    intro h M
    exact (Sentence.realize_ofSentence φ M).1 (h M ((model_ofTheory_iff T M).2 M.is_model))
  · -- (←) A nonempty second-order model `M` of the embedding of `T` is a first-order model of `T`.
    intro h M _ _ hM
    have : M ⊨ T := (model_ofTheory_iff T M).1 hM
    -- So `φ` is true in `M`, and so is its embedding.
    exact (Sentence.realize_ofSentence φ M).2 (h (.of T M))

/-- The embedding preserves and reflects satisfiability. -/
theorem Theory.isSatisfiable_ofTheory_iff (T : L.Theory) :
    (Theory.ofTheory T).IsSatisfiable ↔ T.IsSatisfiable := by
  constructor
  · -- (→) A nonempty model of the embedding is a first-order model of `T`.
    rintro ⟨M, _, _, hM⟩
    have : M ⊨ T := (model_ofTheory_iff T M).1 hM
    exact FirstOrder.Language.Theory.Model.isSatisfiable M
  · -- (←) Mathlib's bundled model of `T` is a nonempty model of the embedding.
    rintro ⟨M⟩
    exact ⟨M, inferInstance, inferInstance, (model_ofTheory_iff T M).2 M.is_model⟩

end SOL

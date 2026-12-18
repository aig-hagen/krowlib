/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.FirstOrder.Basic

/-!
# Second-order logic

Formulas of second-order logic over a first-order signature, with quantification over relations of
every arity, and their standard (full) semantics, in which second-order quantifiers range over all
relations on the domain. Enderton (2001), Section 4.1.

## Main definitions

* `SOL.RelVar Γ l`: a relation variable of arity `l` in the context `Γ` of arities.
* `SOL.Formula L α n Γ`: second-order formulas over the signature `L`, with free first-order
  variables in `α`, `n` bound first-order variables in scope and relation variables in `Γ`.
* `SOL.Formula.Realize φ v xs ρ`: satisfaction under assignments `v`, `xs` of the first-order and
  `ρ` of the relation variables.
* `SOL.Sentence L`, `M ⊨ φ`, `SOL.Theory L`, `SOL.Theory.IsSatisfiable`, `T ⊨ˢ φ`.
* `SOL.Formula.IsFirstOrder`, `SOL.Formula.IsMonadic`, `SOL.Formula.IsExistential`: the
  fragments FO, MSO and existential second-order logic (Σ¹₁).
* `SOL.Formula.leibniz t₁ t₂`: Leibniz equality, `∀X (X t₁ → X t₂)`.

## Main results

* `SOL.Formula.realize_leibniz`: equality is definable by Leibniz equality.

## Conventions

* Signatures `L`; structures `M`; formulas `φ`, `ψ`; terms `t`; relation variables `X`, `Y`;
  arities `l`; contexts of relation variables `Γ`. As in Mathlib, `v : α → M` assigns the free
  and `xs : Fin n → M` the bound first-order variables; `ρ : RelAssignment M Γ` assigns the
  relation variables.
* Notation, available inside `namespace SOL` or after `open SOL`: `∼φ`, `φ ⟹ ψ`, `φ ⇔ ψ`,
  `φ ⊓ ψ`, `φ ⊔ ψ`, `M ⊨ φ` for sentences and `T ⊨ˢ φ` for entailment. The symbols and
  precedences are those of Mathlib's first-order logic.

## Implementation notes

* First-order part as in Mathlib's `BoundedFormula`: terms are `L.Term (α ⊕ Fin n)`, and `∀'`
  binds the last bound variable `Fin.last n` (de Bruijn levels). The primitives `⊥`, `=`,
  relation symbols, `⟹` and `∀'` are Mathlib's, and the derived connectives are defined as in
  Mathlib, so that first-order formulas embed constructor by constructor
  (`Logic/SecondOrder/FromFirstOrder.lean`).
* Relation variables are typed de Bruijn indices into a list `Γ` of arities: `.all₂ l φ` binds the
  head of `l :: Γ`. First-order terms do not mention relation variables, so binding a relation
  variable never shifts first-order variables.
* Only relation variables, no function variables: these are definable from relation variables
  (Enderton (2001), Section 4.1 has both).
* Semantics is standard: `∀X` ranges over all `Set (Fin l → M)`. Henkin semantics is not
  formalized.
* As in Mathlib, models of theories are nonempty, and entailment `T ⊨ˢ φ` quantifies over
  structures in the universe `max u v` of the signature. Unlike in first-order logic this is a
  real restriction, since second-order logic has no Löwenheim–Skolem theorem.

## References

* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press (2001),
  Chapter 4.
* S. Shapiro, *Foundations without Foundationalism: A Case for Second-Order Logic*, Oxford
  University Press (1991).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SOL

universe u v w z

/-! ### Relation variables -/

/-- A relation variable of arity `l` in the context `Γ`: a typed de Bruijn index, `zero` is the
innermost bound variable. -/
inductive RelVar : List ℕ → ℕ → Type where
  /-- The innermost relation variable. -/
  | zero {Γ : List ℕ} {l : ℕ} : RelVar (l :: Γ) l
  /-- A relation variable bound further out. -/
  | succ {Γ : List ℕ} {l k : ℕ} (X : RelVar Γ l) : RelVar (k :: Γ) l
  deriving DecidableEq

/-- There are no relation variables in the empty context. -/
instance (l : ℕ) : IsEmpty (RelVar [] l) :=
  -- Neither constructor produces a variable in the empty context `[]`.
  ⟨nofun⟩

/-- An assignment of relations on `M` to the relation variables of the context `Γ`. -/
def RelAssignment (M : Type z) (Γ : List ℕ) : Type z := ∀ l, RelVar Γ l → Set (Fin l → M)

namespace RelAssignment

variable {M : Type z} {Γ : List ℕ} {l : ℕ}

/-- The unique assignment for the empty context. -/
def nil : RelAssignment M [] :=
  -- There is nothing to assign: the context has no variables.
  fun _ X ↦ isEmptyElim X

/-- Extend an assignment by assigning `R` to the new innermost relation variable. -/
def cons (R : Set (Fin l → M)) (ρ : RelAssignment M Γ) : RelAssignment M (l :: Γ)
  -- The new innermost variable gets `R`.
  | _, .zero => R
  -- The variables further out keep their relations.
  | _, .succ X => ρ _ X

/-- The extended assignment gives `R` to the innermost variable. -/
@[simp] theorem cons_zero (R : Set (Fin l → M)) (ρ : RelAssignment M Γ) :
    cons R ρ l .zero = R :=
  -- Holds by definition of `cons`.
  rfl

/-- The extended assignment keeps the relations of the variables further out. -/
@[simp] theorem cons_succ {k : ℕ} (R : Set (Fin k → M)) (ρ : RelAssignment M Γ)
    (X : RelVar Γ l) : cons R ρ l X.succ = ρ l X :=
  -- Holds by definition of `cons`.
  rfl

end RelAssignment

/-! ### Syntax -/

variable (L : Language.{u, v}) (α : Type w)

/-- Formulas of second-order logic over the signature `L`, with free first-order variables in `α`,
`n` bound first-order variables in scope, and relation variables in the context `Γ`.
Enderton (2001), Section 4.1.

Deviation: Enderton has function variables as well, and takes `¬`, `→` and `∀` as primitive; here
the primitives are Mathlib's `⊥`, `⟹` and `∀'`. -/
inductive Formula : ℕ → List ℕ → Type (max u v w) where
  /-- Falsity `⊥`. -/
  | falsum {n : ℕ} {Γ : List ℕ} : Formula n Γ
  /-- Equality of two terms. -/
  | equal {n : ℕ} {Γ : List ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : Formula n Γ
  /-- A relation symbol of `L` applied to terms. -/
  | rel {n : ℕ} {Γ : List ℕ} {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      Formula n Γ
  /-- A relation variable applied to terms: `X t₁ … tₗ`. -/
  | app {n : ℕ} {Γ : List ℕ} {l : ℕ} (X : RelVar Γ l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      Formula n Γ
  /-- Implication `φ ⟹ ψ`. -/
  | imp {n : ℕ} {Γ : List ℕ} (φ ψ : Formula n Γ) : Formula n Γ
  /-- First-order universal quantification `∀' φ`, binding the bound variable `Fin.last n`. -/
  | all {n : ℕ} {Γ : List ℕ} (φ : Formula (n + 1) Γ) : Formula n Γ
  /-- Second-order universal quantification over the relations of arity `l`, binding
  `RelVar.zero`. -/
  | all₂ {n : ℕ} {Γ : List ℕ} (l : ℕ) (φ : Formula n (l :: Γ)) : Formula n Γ

/-- Second-order sentences: no free variables of either order. -/
abbrev Sentence := Formula L Empty 0 []

/-- Second-order theories: sets of sentences. -/
abbrev Theory := Set (Sentence L)

variable {L α} {n : ℕ} {Γ : List ℕ}

namespace Formula

/-- `⊥` is the constructor `falsum`. -/
instance : Bot (Formula L α n Γ) := ⟨falsum⟩

/-- Negation, defined as `φ ⟹ ⊥`. -/
protected def not (φ : Formula L α n Γ) : Formula L α n Γ := φ.imp ⊥

/-- `⊤` is defined, as in Mathlib, as `∼⊥`. -/
instance : Top (Formula L α n Γ) := ⟨Formula.not ⊥⟩

/-- Conjunction, defined as in Mathlib: `∼(φ ⟹ ∼ψ)`. -/
instance : Min (Formula L α n Γ) := ⟨fun φ ψ ↦ (φ.imp ψ.not).not⟩

/-- Disjunction, defined as in Mathlib: `∼φ ⟹ ψ`. -/
instance : Max (Formula L α n Γ) := ⟨fun φ ψ ↦ φ.not.imp ψ⟩

/-- Bi-implication `(φ ⟹ ψ) ⊓ (ψ ⟹ φ)`. -/
protected def iff (φ ψ : Formula L α n Γ) : Formula L α n Γ := φ.imp ψ ⊓ ψ.imp φ

/-- First-order existential quantification, `∼∀'∼φ`. -/
protected def ex (φ : Formula L α (n + 1) Γ) : Formula L α n Γ := φ.not.all.not

/-- Second-order existential quantification over the relations of arity `l`, `∼∀X∼φ`. -/
def ex₂ (l : ℕ) (φ : Formula L α n (l :: Γ)) : Formula L α n Γ := (all₂ l φ.not).not

/-- `∼φ`: the negation of `φ`. -/
scoped[SOL] prefix:arg "∼" => SOL.Formula.not

/-- `φ ⟹ ψ`: the implication from `φ` to `ψ`. -/
scoped[SOL] infixr:62 " ⟹ " => SOL.Formula.imp

/-- `φ ⇔ ψ`: the bi-implication between `φ` and `ψ`. -/
scoped[SOL] infixl:61 " ⇔ " => SOL.Formula.iff

/-! ### Semantics -/

variable {M : Type z} [L.Structure M]

/-- Satisfaction: `φ.Realize v xs ρ` means that `φ` holds in `M` when the free first-order
variables are assigned by `v`, the bound ones in scope by `xs`, and the relation variables by `ρ`.
Standard semantics: `∀X` ranges over all relations of the given arity. Enderton (2001),
Section 4.1. -/
def Realize : {n : ℕ} → {Γ : List ℕ} → Formula L α n Γ → (α → M) → (Fin n → M) →
    RelAssignment M Γ → Prop
  | _, _, falsum, _, _, _ => False
  -- Terms are evaluated under the combined assignment of free (`v`) and bound (`xs`) variables.
  | _, _, equal t₁ t₂, v, xs, _ => t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  -- A relation symbol holds of the tuple of term values as interpreted by the structure.
  | _, _, rel R ts, v, xs, _ => Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs)
  -- A relation variable holds of the tuple of term values if the tuple is in its relation.
  | _, _, app X ts, v, xs, ρ => (fun i ↦ (ts i).realize (Sum.elim v xs)) ∈ ρ _ X
  | _, _, imp φ ψ, v, xs, ρ => φ.Realize v xs ρ → ψ.Realize v xs ρ
  -- `∀'` ranges over the domain; the new bound variable comes last.
  | _, _, all φ, v, xs, ρ => ∀ x : M, φ.Realize v (Fin.snoc xs x) ρ
  -- `∀X` ranges over all relations of the arity of `X`; the new variable is innermost.
  | _, _, all₂ _ φ, v, xs, ρ => ∀ R, φ.Realize v xs (ρ.cons R)

variable {φ ψ : Formula L α n Γ} {v : α → M} {xs : Fin n → M} {ρ : RelAssignment M Γ}

/-- `⊥` is never satisfied. -/
@[simp] theorem realize_bot : (⊥ : Formula L α n Γ).Realize v xs ρ ↔ False :=
  -- Holds by definition of `Realize`.
  Iff.rfl

/-- An equation holds iff both terms have the same value. -/
@[simp] theorem realize_equal {t₁ t₂ : L.Term (α ⊕ Fin n)} :
    (equal t₁ t₂ : Formula L α n Γ).Realize v xs ρ ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) :=
  -- Holds by definition of `Realize`.
  Iff.rfl

/-- A relation symbol holds iff the structure relates the values of the terms. -/
@[simp] theorem realize_rel {l : ℕ} {R : L.Relations l} {ts : Fin l → L.Term (α ⊕ Fin n)} :
    (rel R ts : Formula L α n Γ).Realize v xs ρ ↔
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) :=
  -- Holds by definition of `Realize`.
  Iff.rfl

/-- A relation variable holds iff the values of the terms are in its assigned relation. -/
@[simp] theorem realize_app {l : ℕ} {X : RelVar Γ l} {ts : Fin l → L.Term (α ⊕ Fin n)} :
    (app X ts).Realize v xs ρ ↔ (fun i ↦ (ts i).realize (Sum.elim v xs)) ∈ ρ l X :=
  -- Holds by definition of `Realize`.
  Iff.rfl

/-- `φ ⟹ ψ` holds iff `φ` implies `ψ`. -/
@[simp] theorem realize_imp : (φ ⟹ ψ).Realize v xs ρ ↔ (φ.Realize v xs ρ → ψ.Realize v xs ρ) :=
  -- Holds by definition of `Realize`.
  Iff.rfl

/-- `∼φ` holds iff `φ` does not. -/
@[simp] theorem realize_not : (∼φ).Realize v xs ρ ↔ ¬φ.Realize v xs ρ :=
  -- `∼φ` is `φ ⟹ ⊥`, which holds iff `φ` implies `False`, i.e. `¬φ`.
  Iff.rfl

/-- `⊤` always holds. -/
@[simp] theorem realize_top : (⊤ : Formula L α n Γ).Realize v xs ρ ↔ True := by
  -- `⊤` is `∼⊥`, and `¬False` holds.
  simp [Top.top]

/-- `φ ⊓ ψ` holds iff both conjuncts hold. -/
@[simp] theorem realize_inf : (φ ⊓ ψ).Realize v xs ρ ↔ φ.Realize v xs ρ ∧ ψ.Realize v xs ρ := by
  -- `φ ⊓ ψ` is `∼(φ ⟹ ∼ψ)`, and `¬(a → ¬b)` is `a ∧ b` classically.
  simp [Min.min]

/-- `φ ⊔ ψ` holds iff one of the disjuncts holds. -/
@[simp] theorem realize_sup : (φ ⊔ ψ).Realize v xs ρ ↔ φ.Realize v xs ρ ∨ ψ.Realize v xs ρ := by
  -- `φ ⊔ ψ` is `∼φ ⟹ ψ`, and `¬a → b` is `a ∨ b` classically.
  simp [Max.max, or_iff_not_imp_left]

/-- `φ ⇔ ψ` holds iff `φ` and `ψ` have the same truth value. -/
@[simp] theorem realize_iff : (φ ⇔ ψ).Realize v xs ρ ↔ (φ.Realize v xs ρ ↔ ψ.Realize v xs ρ) := by
  -- `φ ⇔ ψ` is the conjunction of both implications.
  simp [Formula.iff, iff_def]

/-- `∀' φ` holds iff `φ` holds for every value of the new bound variable. -/
@[simp] theorem realize_all {φ : Formula L α (n + 1) Γ} :
    (all φ).Realize v xs ρ ↔ ∀ x : M, φ.Realize v (Fin.snoc xs x) ρ :=
  -- Holds by definition of `Realize`.
  Iff.rfl

/-- `∃' φ` holds iff `φ` holds for some value of the new bound variable. -/
@[simp] theorem realize_ex {φ : Formula L α (n + 1) Γ} :
    φ.ex.Realize v xs ρ ↔ ∃ x : M, φ.Realize v (Fin.snoc xs x) ρ := by
  -- `∃' φ` is `∼∀'∼φ`, and `¬∀x ¬P x` is `∃x P x` classically.
  simp [Formula.ex]

/-- `∀X φ` holds iff `φ` holds for every relation assigned to `X`. -/
@[simp] theorem realize_all₂ {l : ℕ} {φ : Formula L α n (l :: Γ)} :
    (all₂ l φ).Realize v xs ρ ↔ ∀ R : Set (Fin l → M), φ.Realize v xs (ρ.cons R) :=
  -- Holds by definition of `Realize`.
  Iff.rfl

/-- `∃X φ` holds iff `φ` holds for some relation assigned to `X`. -/
@[simp] theorem realize_ex₂ {l : ℕ} {φ : Formula L α n (l :: Γ)} :
    (ex₂ l φ).Realize v xs ρ ↔ ∃ R : Set (Fin l → M), φ.Realize v xs (ρ.cons R) := by
  -- `∃X φ` is `∼∀X∼φ`, and `¬∀R ¬P R` is `∃R P R` classically.
  simp [ex₂]

/-! ### Fragments -/

/-- `φ` is first-order: it has no second-order quantifiers. It may use the relation variables in
scope, i.e. it is a first-order formula over `L` expanded by them. -/
def IsFirstOrder : {n : ℕ} → {Γ : List ℕ} → Formula L α n Γ → Prop
  -- Atomic formulas are first-order, including those with relation variables.
  | _, _, falsum | _, _, equal _ _ | _, _, rel _ _ | _, _, app _ _ => True
  -- A second-order quantifier is not.
  | _, _, all₂ _ _ => False
  | _, _, imp φ ψ => φ.IsFirstOrder ∧ ψ.IsFirstOrder
  | _, _, all φ => φ.IsFirstOrder

/-- `φ` is monadic: it quantifies only over unary relations (sets). Free relation variables of
higher arity are allowed. -/
def IsMonadic : {n : ℕ} → {Γ : List ℕ} → Formula L α n Γ → Prop
  -- Atomic formulas contain no quantifier.
  | _, _, falsum | _, _, equal _ _ | _, _, rel _ _ | _, _, app _ _ => True
  | _, _, imp φ ψ => φ.IsMonadic ∧ ψ.IsMonadic
  | _, _, all φ => φ.IsMonadic
  -- A second-order quantifier must bind a relation of arity at most one.
  | _, _, all₂ l φ => l ≤ 1 ∧ φ.IsMonadic

/-- `φ` is a formula of existential second-order logic (Σ¹₁): a prefix of second-order
existential quantifiers followed by a first-order formula. -/
inductive IsExistential : {n : ℕ} → {Γ : List ℕ} → Formula L α n Γ → Prop where
  /-- A first-order formula is existential. -/
  | firstOrder {n : ℕ} {Γ : List ℕ} {φ : Formula L α n Γ} (h : φ.IsFirstOrder) : IsExistential φ
  /-- The second-order existential quantification of an existential formula is existential. -/
  | ex₂ {n : ℕ} {Γ : List ℕ} {l : ℕ} {φ : Formula L α n (l :: Γ)} (h : IsExistential φ) :
      IsExistential (ex₂ l φ)

/-- An implication is first-order iff both sides are. -/
@[simp] theorem isFirstOrder_imp : (φ ⟹ ψ).IsFirstOrder ↔ φ.IsFirstOrder ∧ ψ.IsFirstOrder :=
  -- Holds by definition of `IsFirstOrder`.
  Iff.rfl

/-- `∼φ` is first-order iff `φ` is. -/
@[simp] theorem isFirstOrder_not : (∼φ).IsFirstOrder ↔ φ.IsFirstOrder :=
  -- `∼φ` is `φ ⟹ ⊥`, so the condition is `φ.IsFirstOrder ∧ True`.
  Iff.of_eq (and_true _)

/-- A conjunction is first-order iff both conjuncts are. -/
@[simp] theorem isFirstOrder_inf : (φ ⊓ ψ).IsFirstOrder ↔ φ.IsFirstOrder ∧ ψ.IsFirstOrder := by
  -- `φ ⊓ ψ` is built from `φ`, `ψ`, `⟹` and `⊥` only.
  simp [Min.min]

/-- Equations are first-order. -/
@[simp] theorem isFirstOrder_equal {t₁ t₂ : L.Term (α ⊕ Fin n)} :
    (equal t₁ t₂ : Formula L α n Γ).IsFirstOrder :=
  -- `IsFirstOrder` is `True` for atomic formulas.
  trivial

/-- Applications of relation variables are first-order. -/
@[simp] theorem isFirstOrder_app {l : ℕ} {X : RelVar Γ l} {ts : Fin l → L.Term (α ⊕ Fin n)} :
    (app X ts).IsFirstOrder :=
  -- `IsFirstOrder` is `True` for atomic formulas.
  trivial

/-- `∀' φ` is first-order iff `φ` is. -/
@[simp] theorem isFirstOrder_all {φ : Formula L α (n + 1) Γ} :
    (all φ).IsFirstOrder ↔ φ.IsFirstOrder :=
  -- Holds by definition of `IsFirstOrder`.
  Iff.rfl

/-- `∃' φ` is first-order iff `φ` is. -/
@[simp] theorem isFirstOrder_ex {φ : Formula L α (n + 1) Γ} :
    φ.ex.IsFirstOrder ↔ φ.IsFirstOrder := by
  -- `∃' φ` is `∼∀'∼φ`, built from `φ` with first-order connectives only.
  simp [Formula.ex]

/-- `∼φ` is monadic iff `φ` is. -/
@[simp] theorem isMonadic_not : (∼φ).IsMonadic ↔ φ.IsMonadic :=
  -- `∼φ` is `φ ⟹ ⊥`, so the condition is `φ.IsMonadic ∧ True`.
  Iff.of_eq (and_true _)

/-- A first-order formula is monadic: it has no second-order quantifier at all. -/
theorem IsFirstOrder.isMonadic (h : φ.IsFirstOrder) : φ.IsMonadic := by
  -- Induction on `φ`.
  induction φ with
  -- Atomic formulas are monadic.
  | falsum | equal | rel | app => trivial
  -- A second-order quantifier cannot occur in a first-order formula.
  | all₂ => exact h.elim
  -- Implication and `∀'`: the subformulas are first-order, hence monadic by induction.
  | imp φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | all φ ih => exact ih h

/-! ### Leibniz equality -/

/-- Leibniz equality of two terms: every set containing `t₁` contains `t₂`. -/
def leibniz (t₁ t₂ : L.Term (α ⊕ Fin n)) : Formula L α n Γ :=
  all₂ 1 (app .zero ![t₁] ⟹ app .zero ![t₂])

/-- Equality is definable in second-order logic: Leibniz equality holds iff the terms are equal.
Enderton (2001), Section 4.1. -/
theorem realize_leibniz {t₁ t₂ : L.Term (α ⊕ Fin n)} :
    (leibniz t₁ t₂ : Formula L α n Γ).Realize v xs ρ ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := by
  -- Unfold: for every set `R` of 1-tuples, if `(t₁)` is in `R` then `(t₂)` is in `R`.
  simp only [leibniz, realize_all₂, realize_imp, realize_app, RelAssignment.cons_zero]
  constructor
  · -- (→) Take for `R` the singleton of the value of `t₁`, which contains `(t₁)`.
    intro h
    have := h {f | f 0 = t₁.realize (Sum.elim v xs)} (by simp)
    -- So `(t₂)` is in it as well, i.e. `t₂` has the value of `t₁`.
    simpa [eq_comm] using this
  · -- (←) If the values are equal, the 1-tuples `(t₁)` and `(t₂)` are equal.
    intro h R hR
    have e : (fun i ↦ (![t₂] i).realize (Sum.elim v xs)) =
        fun i ↦ (![t₁] i).realize (Sum.elim v xs) :=
      -- Compare the tuples at their only index `0`.
      funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; simp [h]
    -- So `(t₂)` is in `R` because `(t₁)` is.
    rwa [e]

/-- Leibniz equality is monadic: it quantifies over a set. -/
theorem isMonadic_leibniz (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (leibniz t₁ t₂ : Formula L α n Γ).IsMonadic :=
  -- The quantified variable has arity `1 ≤ 1`, and the body is quantifier-free.
  ⟨le_rfl, trivial, trivial⟩

end Formula

/-! ### Sentences and theories -/

variable {M : Type z} [L.Structure M]

/-- Truth of a sentence in a structure. -/
def Sentence.Realize (φ : Sentence L) (M : Type z) [L.Structure M] : Prop :=
  Formula.Realize φ (Empty.elim : Empty → M) Fin.elim0 .nil

/-- `M ⊨ φ`: the sentence `φ` is true in `M`. -/
scoped infix:51 " ⊨ " => Sentence.Realize

/-- `M` is a model of the theory `T`: every sentence of `T` is true in `M`. -/
def Theory.Model (T : Theory L) (M : Type z) [L.Structure M] : Prop := ∀ φ ∈ T, φ.Realize M

/-- `T` is satisfiable: it has a nonempty model in the universe of the signature. -/
def Theory.IsSatisfiable (T : Theory L) : Prop :=
  ∃ (M : Type (max u v)) (_ : L.Structure M), Nonempty M ∧ T.Model M

/-- `T` entails `φ`: `φ` is true in every nonempty model of `T` in the universe of the signature.
Enderton (2001), Section 4.1. -/
def Theory.Entails (T : Theory L) (φ : Sentence L) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], T.Model M → φ.Realize M

/-- `T ⊨ˢ φ`: the second-order theory `T` entails `φ`. -/
scoped infix:51 " ⊨ˢ " => Theory.Entails

/-- Entailment reduces to unsatisfiability: `T ⊨ˢ φ` iff `T ∪ {∼φ}` has no model. -/
theorem Theory.entails_iff_not_isSatisfiable {T : Theory L} {φ : Sentence L} :
    T ⊨ˢ φ ↔ ¬(insert (∼φ) T).IsSatisfiable := by
  -- Unfold entailment, satisfiability and models into statements about structures.
  unfold Theory.Entails Theory.IsSatisfiable Theory.Model
  -- A model of `T ∪ {∼φ}` is a model of `T` in which `∼φ` is true.
  simp only [Set.mem_insert_iff, forall_eq_or_imp, not_exists, not_and]
  -- (→) A model of `T` in which `∼φ` is true would also make `φ` true, a contradiction.
  -- (←) If a model of `T` made `φ` false, it would be a model of `T ∪ {∼φ}`.
  refine ⟨fun h M _ hM hφ hT ↦ ?_, fun h M _ _ hT ↦ by_contra fun hφ ↦ h M _ ‹_› hφ hT⟩
  exact hφ (@h M _ hM hT)

end SOL

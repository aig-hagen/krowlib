/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald, Matthias Thimm
-/
module

public import Krowlib.Logic.Propositional.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Models, entailment and equivalence in propositional logic

The semantic notions of propositional logic built on satisfaction: models of a set of formulas,
satisfiability, entailment, validity and logical equivalence. Enderton (2001), Section 1.2.

## Main definitions

* `PL.models Γ` (`Mod(Γ)` in the literature): the interpretations satisfying every formula of `Γ`.
* `PL.Satisfiable Γ`: `Γ` has a model.
* `PL.Entails Γ φ` (`Γ ⊫ φ`): every model of `Γ` satisfies `φ`.
* `PL.Formula.Valid φ`: `φ` is a tautology.
* `PL.Formula.Equivalent φ ψ` (`φ ≡ ψ`): `φ` and `ψ` have the same models.

## Main results

* `PL.entails_mono`, `PL.entails_trans`: monotonicity and cut.
* `PL.entails_insert_iff`: the semantic deduction theorem.
* `PL.entails_iff_not_satisfiable`: entailment reduces to unsatisfiability.
* Decidability of validity, satisfiability and equivalence of single formulas, and of satisfiability
  of finite sets of formulas, over a finite type of atoms, by truth tables.

## Implementation notes

* Entailment is written `Γ ⊫ φ`: `⊨` is taken by satisfaction `I ⊨ φ`, and overloading it makes
  terms ambiguous.
* Sets of formulas `Γ : Set (Formula U)` may be infinite.

## References

* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press (2001).
-/

@[expose] public section

namespace PL

open Formula

universe u

variable {U : Type u} {Γ Δ : Set (Formula U)} {φ ψ χ : Formula U} {I : Set U}

/-! ### Models and satisfiability -/

/-- The models of `Γ`: the interpretations satisfying every formula in `Γ`. -/
def models (Γ : Set (Formula U)) : Set (Set U) := {I | ∀ φ ∈ Γ, I ⊨ φ}

/-- `Γ` is satisfiable if it has a model. Enderton (2001), Section 1.2. -/
def Satisfiable (Γ : Set (Formula U)) : Prop := (models Γ).Nonempty

/-- `Γ` entails `φ` if every model of `Γ` satisfies `φ`. Enderton (2001), Section 1.2
("tautologically implies"). -/
def Entails (Γ : Set (Formula U)) (φ : Formula U) : Prop := ∀ I ∈ models Γ, I ⊨ φ

/-- `Γ ⊫ φ`: `Γ` entails `φ`. -/
scoped infix:51 " ⊫ " => Entails

/-- `I` is a model of `Γ` iff it satisfies every formula of `Γ`. -/
@[simp] theorem mem_models : I ∈ models Γ ↔ ∀ φ ∈ Γ, I ⊨ φ :=
  -- Holds by definition of `models`.
  Iff.rfl

/-- Every interpretation is a model of the empty set. -/
@[simp] theorem models_empty : models (∅ : Set (Formula U)) = Set.univ := by
  -- Compare membership of an arbitrary `I`: the condition on the empty set is vacuous.
  ext; simp

/-- The models of a union are the common models of both parts. -/
theorem models_union : models (Γ ∪ Δ) = models Γ ∩ models Δ := by
  -- For an arbitrary `I`: a condition for all formulas of `Γ ∪ Δ` splits into one for `Γ` and one
  -- for `Δ`.
  ext; simp [or_imp, forall_and]

/-- The models of `Γ ∪ {φ}` are the models of `Γ` that satisfy `φ`. -/
theorem models_insert : models (insert φ Γ) = {I | I ⊨ φ} ∩ models Γ := by
  -- For an arbitrary `I`: the condition for `insert φ Γ` is the one for `φ` and the one for `Γ`.
  ext; simp

/-- The models of `{φ}` are the interpretations satisfying `φ`. -/
theorem models_singleton : models {φ} = {I | I ⊨ φ} := by
  -- For an arbitrary `I`: the condition for all formulas of `{φ}` is the condition for `φ`.
  ext; simp

/-- More formulas have fewer models. -/
theorem models_antitone (h : Γ ⊆ Δ) : models Δ ⊆ models Γ :=
  -- A model of `Δ` satisfies each `φ ∈ Γ`, since `φ ∈ Δ`.
  fun _ hI φ hφ ↦ hI φ (h hφ)

/-- A subset of a satisfiable set is satisfiable. -/
theorem Satisfiable.mono (hΔ : Satisfiable Δ) (h : Γ ⊆ Δ) : Satisfiable Γ :=
  -- A model of `Δ` is a model of `Γ` by `models_antitone`.
  Set.Nonempty.mono (models_antitone h) hΔ

/-! ### Entailment -/

/-- Entailment is inclusion of the model sets. -/
theorem entails_iff_models_subset : Γ ⊫ φ ↔ models Γ ⊆ models {φ} := by
  -- Unfold both sides to statements about all interpretations.
  simp [Entails, Set.subset_def]

/-- A set entails its members. -/
theorem entails_of_mem (h : φ ∈ Γ) : Γ ⊫ φ :=
  -- A model of `Γ` satisfies every member of `Γ`, in particular `φ`.
  fun _ hI ↦ hI φ h

/-- Monotonicity: enlarging the premises preserves entailment. -/
theorem entails_mono (h : Γ ⊫ φ) (hΓ : Γ ⊆ Δ) : Δ ⊫ φ :=
  -- A model of `Δ` is a model of `Γ`, hence satisfies `φ`.
  fun I hI ↦ h I (models_antitone hΓ hI)

/-- Cut: what is entailed by `Γ` together with consequences of `Γ` is entailed by `Γ`. -/
theorem entails_trans (hΔ : ∀ ψ ∈ Δ, Γ ⊫ ψ) (h : Γ ∪ Δ ⊫ φ) : Γ ⊫ φ :=
  -- A model `I` of `Γ` satisfies every `ψ ∈ Δ` by `hΔ`, so it is a model of `Γ ∪ Δ`, and it
  -- satisfies `φ` by `h`.
  fun I hI ↦ h I (models_union ▸ ⟨hI, fun ψ hψ ↦ hΔ ψ hψ I hI⟩)

/-- The semantic deduction theorem: `Γ ∪ {ψ} ⊫ φ` iff `Γ ⊫ ψ ⟹ φ`. -/
theorem entails_insert_iff : insert ψ Γ ⊫ φ ↔ Γ ⊫ ψ ⟹ φ := by
  -- Both sides quantify over interpretations; unfold the models of `Γ ∪ {ψ}` and the implication.
  simp only [Entails, models_insert, Set.mem_inter_iff, Set.mem_ofPred_eq, satisfies_imp]
  -- What remains is currying: `(I ⊨ ψ ∧ I ∈ models Γ) → I ⊨ φ` against
  -- `I ∈ models Γ → I ⊨ ψ → I ⊨ φ`.
  exact ⟨fun h I hI hψ ↦ h I ⟨hψ, hI⟩, fun h I hI ↦ h I hI.2 hI.1⟩

/-- `Γ` entails a conjunction iff it entails both conjuncts. -/
theorem entails_and_iff : Γ ⊫ φ ⊓ ψ ↔ Γ ⊫ φ ∧ Γ ⊫ ψ := by
  -- Unfold entailment and the satisfaction of a conjunction.
  simp only [Entails, satisfies_and]
  -- A universal statement of a conjunction is the conjunction of the universal statements.
  exact ⟨fun h ↦ ⟨fun I hI ↦ (h I hI).1, fun I hI ↦ (h I hI).2⟩,
    fun h I hI ↦ ⟨h.1 I hI, h.2 I hI⟩⟩

/-- Every formula is entailed by an unsatisfiable set (ex falso quodlibet). -/
theorem entails_of_not_satisfiable (h : ¬Satisfiable Γ) : Γ ⊫ φ :=
  -- A model `I` of `Γ` would make `Γ` satisfiable, contradicting `h`.
  fun I hI ↦ (h ⟨I, hI⟩).elim

/-- `Γ` is satisfiable iff it does not entail `⊥`. -/
theorem satisfiable_iff_not_entails_bot : Satisfiable Γ ↔ ¬Γ ⊫ ⊥ := by
  -- `Γ ⊫ ⊥` says that `Γ` has no model, since no interpretation satisfies `⊥`.
  simp [Satisfiable, Entails, Set.Nonempty]

/-- Entailment reduces to unsatisfiability: `Γ ⊫ φ` iff `Γ ∪ {∼φ}` has no model. Enderton
(2001), Section 1.2. -/
theorem entails_iff_not_satisfiable : Γ ⊫ φ ↔ ¬Satisfiable (insert (∼φ) Γ) := by
  -- "`Γ ∪ {∼φ}` has no model" says: no `I` both falsifies `φ` and is a model of `Γ`.
  rw [Satisfiable, models_insert, Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem]
  -- For each `I`: "a model of `Γ` satisfies `φ`" iff "not (`I` falsifies `φ` and models `Γ`)",
  -- where the backward direction argues by contradiction.
  refine forall_congr' fun I ↦ ⟨fun h hI ↦ hI.1 (h hI.2), fun h hI ↦ by_contra fun hφ ↦ h ⟨hφ, hI⟩⟩

/-! ### Validity and equivalence -/

namespace Formula

/-- `φ` is valid (a tautology) if every interpretation satisfies it. Enderton (2001),
Section 1.2. -/
def Valid (φ : Formula U) : Prop := ∀ I : Set U, I ⊨ φ

/-- `φ` and `ψ` are logically equivalent if they are satisfied by the same interpretations.
Enderton (2001), Section 1.2 ("tautologically equivalent"). -/
def Equivalent (φ ψ : Formula U) : Prop := ∀ I : Set U, I ⊨ φ ↔ I ⊨ ψ

/-- `φ ≡ ψ`: `φ` and `ψ` are logically equivalent. -/
scoped infix:50 " ≡ " => Equivalent

/-- A formula is valid iff the empty set entails it. -/
theorem valid_iff_entails_empty : φ.Valid ↔ (∅ : Set (Formula U)) ⊫ φ := by
  -- Every interpretation is a model of `∅`, so both sides quantify over all interpretations.
  simp [Valid, Entails]

/-- Equivalent formulas are those with the same models. -/
theorem equivalent_iff_models_eq : φ ≡ ψ ↔ models {φ} = models {ψ} := by
  -- Sets of interpretations are equal iff they have the same members.
  simp only [Equivalent, models_singleton, Set.ext_iff, Set.mem_ofPred_eq]

/-- `φ` and `ψ` are equivalent iff `φ ⇔ ψ` is valid. -/
theorem equivalent_iff_valid_iff : φ ≡ ψ ↔ (φ ⇔ ψ).Valid := by
  -- `I ⊨ φ ⇔ ψ` is `I ⊨ φ ↔ I ⊨ ψ` by `satisfies_iff`.
  simp [Equivalent, Valid]

/-- Every formula is equivalent to itself. -/
@[refl] theorem Equivalent.refl (φ : Formula U) : φ ≡ φ :=
  -- In every interpretation, `φ` has the same truth value as itself.
  fun _ ↦ Iff.rfl

/-- Equivalence is symmetric. -/
@[symm] theorem Equivalent.symm (h : φ ≡ ψ) : ψ ≡ φ :=
  -- Reverse the logical equivalence in every interpretation.
  fun I ↦ (h I).symm

/-- Equivalence is transitive. -/
@[trans] theorem Equivalent.trans (h₁ : φ ≡ ψ) (h₂ : ψ ≡ χ) : φ ≡ χ :=
  -- Chain the logical equivalences in every interpretation.
  fun I ↦ (h₁ I).trans (h₂ I)

/-- Logical equivalence is an equivalence relation. -/
theorem equivalence_equivalent : Equivalence (Equivalent (U := U)) :=
  -- Reflexivity, symmetry and transitivity are the three lemmas above.
  ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

/-- Equivalent formulas can replace each other as premises and as conclusions. -/
theorem Equivalent.entails_iff (h : φ ≡ ψ) : Γ ⊫ φ ↔ Γ ⊫ ψ :=
  -- In every model of `Γ`, `φ` and `ψ` have the same truth value.
  forall₂_congr fun I _ ↦ h I

/-! ### Decidability by truth tables -/

/-- Validity is checked on all Boolean valuations. -/
theorem valid_iff_forall_eval : φ.Valid ↔ ∀ v : U → Bool, φ.eval v = true := by
  -- Membership in an arbitrary interpretation is decidable classically.
  classical
  -- (→) Evaluation under `v` is satisfaction in the set of atoms `v` makes true.
  -- (←) Satisfaction in `I` is evaluation under the characteristic function of `I`.
  refine ⟨fun h v ↦ (eval_eq_true_iff v).2 (h _), fun h I ↦ ?_⟩
  -- Turn satisfaction in `I` into evaluation, which holds by assumption.
  rw [satisfies_iff_eval]
  exact h _

/-- Equivalence is checked on all Boolean valuations. -/
theorem equivalent_iff_forall_eval : φ ≡ ψ ↔ ∀ v : U → Bool, φ.eval v = ψ.eval v := by
  -- Equivalence is validity of `φ ⇔ ψ`, which is checked on all valuations.
  rw [equivalent_iff_valid_iff, valid_iff_forall_eval]
  -- Compare both sides for one valuation `v`.
  refine forall_congr' fun v ↦ ?_
  -- Turn evaluations into satisfaction in `{p | v p = true}`: `φ ⇔ ψ` holds there iff `φ` and
  -- `ψ` have the same truth value, which is equality of the Boolean values.
  rw [eval_eq_true_iff, satisfies_iff, Bool.eq_iff_iff, eval_eq_true_iff, eval_eq_true_iff]

/-- A formula is satisfiable iff some Boolean valuation makes it true. -/
theorem satisfiable_singleton_iff_exists_eval :
    Satisfiable {φ} ↔ ∃ v : U → Bool, φ.eval v = true := by
  -- Membership in an arbitrary interpretation is decidable classically.
  classical
  -- Satisfiability of `{φ}` is the existence of an interpretation satisfying `φ`.
  simp only [Satisfiable, models_singleton, Set.Nonempty, Set.mem_ofPred_eq]
  -- (→) Use the characteristic function of the interpretation.
  -- (←) Use the set of atoms that the valuation makes true.
  refine ⟨fun ⟨I, hI⟩ ↦ ⟨_, satisfies_iff_eval.1 hI⟩, fun ⟨v, hv⟩ ↦ ⟨_, (eval_eq_true_iff v).1 hv⟩⟩

/-- Validity is decidable for finitely many atoms, by checking the truth table. -/
instance [Fintype U] [DecidableEq U] : DecidablePred (Valid (U := U)) :=
  -- There are finitely many valuations `U → Bool`, and each evaluation is computable.
  fun _ ↦ decidable_of_iff' _ valid_iff_forall_eval

/-- Equivalence is decidable for finitely many atoms, by comparing the truth tables. -/
instance [Fintype U] [DecidableEq U] (φ ψ : Formula U) : Decidable (φ ≡ ψ) :=
  -- There are finitely many valuations `U → Bool`, and each evaluation is computable.
  decidable_of_iff' _ equivalent_iff_forall_eval

/-- Satisfiability of a formula is decidable for finitely many atoms, by the truth table. -/
instance [Fintype U] [DecidableEq U] (φ : Formula U) : Decidable (Satisfiable {φ}) :=
  -- There are finitely many valuations `U → Bool`, and each evaluation is computable.
  decidable_of_iff' _ satisfiable_singleton_iff_exists_eval

end Formula

/-- A finite set of formulas is satisfiable iff some Boolean valuation makes all its members true.
Used for the decidability of satisfiability. -/
theorem satisfiable_coe_iff_exists_eval {K : Finset (Formula U)} :
    Satisfiable (K : Set (Formula U)) ↔ ∃ v : U → Bool, ∀ φ ∈ K, φ.eval v = true := by
  -- Membership in an arbitrary interpretation is decidable classically.
  classical
  -- (→) Use the characteristic function of a model.
  -- (←) Use the set of atoms that the valuation makes true.
  exact ⟨fun ⟨_, hI⟩ ↦ ⟨_, fun φ hφ ↦ satisfies_iff_eval.1 (hI φ hφ)⟩,
    fun ⟨v, hv⟩ ↦ ⟨{p | v p = true}, fun φ hφ ↦ (eval_eq_true_iff v).1 (hv φ hφ)⟩⟩

/-- Satisfiability of a finite set of formulas is decidable for finitely many atoms, by the truth
table. -/
instance [Fintype U] [DecidableEq U] (K : Finset (Formula U)) :
    Decidable (Satisfiable (K : Set (Formula U))) :=
  -- There are finitely many valuations `U → Bool`, and each evaluation is computable.
  decidable_of_iff' _ satisfiable_coe_iff_exists_eval

end PL

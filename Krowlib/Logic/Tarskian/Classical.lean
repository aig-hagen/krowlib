/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Cslib.Foundations.Logic.Operators
public import Krowlib.Logic.Tarskian.Basic

/-!
# Tarskian logics with classical connectives

Logics whose language has the connectives of propositional logic, and in which these connectives
behave classically. These are the assumptions on the underlying logic that are made in belief change
(Alchourrón, Gärdenfors, Makinson 1985) and in nonmonotonic reasoning (Kraus, Lehmann, Magidor
1990). The logic may be stronger than propositional logic, e.g. first-order logic.

## Main definitions

* `Tarskian.Connectives L`: the language `L` has `⊥`, `⊤`, `∼`, `⊓`, `⊔` and `⟹`; `φ ⇔ ψ` is
  derived.
* `Tarskian.Valuation L`: truth values for all formulas of `L` that respect the connectives.
* `Tarskian.TautEntails X φ`: `X` tautologically implies `φ`.
* `Tarskian.SatisfactionSystem.IsClassical`: all models interpret the connectives classically.
* `Tarskian.ConsequenceSystem.IsClassical`: the consequence operator includes tautological
  implication and allows disjunction in the premises.

## Main results

* `Tarskian.ConsequenceSystem.mem_insert_iff`: the deduction theorem.
* `Tarskian.SatisfactionSystem.isClassical_toConsequenceSystem`: classical semantics gives a
  classical consequence operator.
* `Tarskian.SatisfactionSystem.isCompact_iff`: compactness of entailment is compactness of
  satisfiability.

## Conventions

* Notation, available after `open Tarskian`: `∼φ`, `φ ⟹ ψ` and `φ ⇔ ψ`. The symbols and precedences
  are those of `Krowlib.Logic.Propositional.Basic`, whose notation is not opened at the same time.

## Implementation notes

* **Tautological implication without propositional formulas.** Whether `X` tautologically implies
  `φ` is defined by valuations of the formulas of `L` itself. This works for every language with
  connectives, since a valuation is free to choose the truth values of all other formulas, such as
  atoms or quantified formulas. For propositional logic it is the usual entailment
  (`PL.tautEntails_iff`).
* **Proving memberships.** To show `φ ∈ C X`, use `mem_of_taut₀`, `mem_of_taut₁` or `mem_of_taut₂`,
  according to the number of premises; they leave a goal about valuations that `simp` and `tauto`
  solve.
* Compactness is the separate class `ConsequenceSystem.IsCompact`, since many results do not need
  it.

## References

* C. E. Alchourrón, P. Gärdenfors, D. Makinson, *On the logic of theory change: partial meet
  contraction and revision functions*, Journal of Symbolic Logic 50 (1985).
* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990).
-/

@[expose] public section

namespace Tarskian

/-! ### Connectives and valuations -/

/-- A language with the connectives of classical propositional logic. -/
class Connectives (L : Type*) extends Bot L, Top L, Min L, Max L, Cslib.Logic.HasNot L,
  Cslib.Logic.HasImp L

/-- `∼φ`: the negation of `φ`. -/
scoped prefix:arg "∼" => Cslib.Logic.HasNot.not

/-- `φ ⟹ ψ`: the implication from `φ` to `ψ`. -/
scoped infixr:62 " ⟹ " => Cslib.Logic.HasImp.imp

/-- Bi-implication `φ ⇔ ψ`, defined as `(φ ⟹ ψ) ⊓ (ψ ⟹ φ)`. -/
def Connectives.iff {L : Type*} [Connectives L] (φ ψ : L) : L := (φ ⟹ ψ) ⊓ (ψ ⟹ φ)

/-- `φ ⇔ ψ`: the bi-implication between `φ` and `ψ`. -/
scoped infixl:61 " ⇔ " => Connectives.iff

/-- A valuation: an assignment of truth values to all formulas that respects the connectives. -/
structure Valuation (L : Type*) [Connectives L] where
  /-- `v.Holds φ`: the formula `φ` is true. -/
  Holds : L → Prop
  /-- `⊥` is false. -/
  not_holds_bot : ¬Holds ⊥
  /-- `⊤` is true. -/
  holds_top : Holds ⊤
  /-- `∼φ` is true iff `φ` is false. -/
  holds_not : ∀ φ, Holds (∼φ) ↔ ¬Holds φ
  /-- `φ ⊓ ψ` is true iff both conjuncts are. -/
  holds_and : ∀ φ ψ, Holds (φ ⊓ ψ) ↔ Holds φ ∧ Holds ψ
  /-- `φ ⊔ ψ` is true iff one of the disjuncts is. -/
  holds_or : ∀ φ ψ, Holds (φ ⊔ ψ) ↔ Holds φ ∨ Holds ψ
  /-- `φ ⟹ ψ` is true iff the truth of `φ` implies the truth of `ψ`. -/
  holds_imp : ∀ φ ψ, Holds (φ ⟹ ψ) ↔ (Holds φ → Holds ψ)

attribute [simp] Valuation.not_holds_bot Valuation.holds_top Valuation.holds_not
  Valuation.holds_and Valuation.holds_or Valuation.holds_imp

variable {M L : Type*} [Connectives L] {X Y K : Set L} {φ ψ χ : L}

/-- `φ ⇔ ψ` is true iff `φ` and `ψ` have the same truth value. -/
@[simp] theorem Valuation.holds_iff (v : Valuation L) :
    v.Holds (φ ⇔ ψ) ↔ (v.Holds φ ↔ v.Holds ψ) := by
  -- Unfold `⇔` to two implications, and combine them into a logical equivalence.
  simp only [Connectives.iff, holds_and, holds_imp, iff_def]

/-- `X` tautologically implies `φ`: every valuation that makes all of `X` true makes `φ` true. -/
def TautEntails (X : Set L) (φ : L) : Prop :=
  ∀ v : Valuation L, (∀ ψ ∈ X, v.Holds ψ) → v.Holds φ

/-! ### Classical satisfaction systems -/

/-- The models of `S` interpret the connectives classically. Kraus, Lehmann, Magidor (1990),
Section 2.1.

Deviation: the paper takes `∼` and `⊔` as primitive and defines the other connectives; here all
connectives are primitive, so there is one condition for each. -/
class SatisfactionSystem.IsClassical (S : SatisfactionSystem M L) : Prop where
  /-- No model satisfies `⊥`. -/
  not_sat_bot : ∀ m, ¬S.Sat m ⊥
  /-- All models satisfy `⊤`. -/
  sat_top : ∀ m, S.Sat m ⊤
  /-- `∼φ` is satisfied iff `φ` is not. -/
  sat_not : ∀ m φ, S.Sat m (∼φ) ↔ ¬S.Sat m φ
  /-- `φ ⊓ ψ` is satisfied iff both conjuncts are. -/
  sat_and : ∀ m φ ψ, S.Sat m (φ ⊓ ψ) ↔ S.Sat m φ ∧ S.Sat m ψ
  /-- `φ ⊔ ψ` is satisfied iff one of the disjuncts is. -/
  sat_or : ∀ m φ ψ, S.Sat m (φ ⊔ ψ) ↔ S.Sat m φ ∨ S.Sat m ψ
  /-- `φ ⟹ ψ` is satisfied iff satisfying `φ` implies satisfying `ψ`. -/
  sat_imp : ∀ m φ ψ, S.Sat m (φ ⟹ ψ) ↔ (S.Sat m φ → S.Sat m ψ)

attribute [simp] SatisfactionSystem.IsClassical.not_sat_bot SatisfactionSystem.IsClassical.sat_top
  SatisfactionSystem.IsClassical.sat_not SatisfactionSystem.IsClassical.sat_and
  SatisfactionSystem.IsClassical.sat_or SatisfactionSystem.IsClassical.sat_imp

/-! ### Classical consequence systems -/

/-- The conditions on the consequence operator that concern the connectives: it includes classical
tautological implication, and it satisfies the rule of introduction of disjunctions in the premises.
Alchourrón, Gärdenfors, Makinson (1985), end of Section 1; compactness, which is also required
there, is the separate class `ConsequenceSystem.IsCompact`. -/
class ConsequenceSystem.IsClassical (C : ConsequenceSystem L) : Prop where
  /-- Tautological implications are consequences. -/
  mem_of_tautEntails : ∀ {X : Set L} {φ : L}, TautEntails X φ → φ ∈ C X
  /-- What follows from `X` with `φ` and from `X` with `ψ` follows from `X` with `φ ⊔ ψ`. -/
  mem_insert_or : ∀ {X : Set L} {φ ψ χ : L},
    χ ∈ C (insert φ X) → χ ∈ C (insert ψ X) → χ ∈ C (insert (φ ⊔ ψ) X)

namespace ConsequenceSystem

variable {C : ConsequenceSystem L} [C.IsClassical]

/-- A formula that is true under all valuations is a consequence of every set. -/
theorem mem_of_taut₀ (h : ∀ v : Valuation L, v.Holds φ) : φ ∈ C X :=
  -- It is tautologically implied by every set.
  IsClassical.mem_of_tautEntails fun v _ ↦ h v

/-- Consequences are closed under tautological implication with one premise. -/
theorem mem_of_taut₁ (hφ : φ ∈ C X) (h : ∀ v : Valuation L, v.Holds φ → v.Holds ψ) : ψ ∈ C X :=
  -- `ψ` follows from `{φ}`, whose member follows from `X`; conclude by cut.
  mem_trans (IsClassical.mem_of_tautEntails (X := {φ}) fun v hv ↦ h v (hv φ rfl))
    (Set.singleton_subset_iff.2 hφ)

/-- Consequences are closed under tautological implication with two premises. -/
theorem mem_of_taut₂ (hφ : φ ∈ C X) (hψ : ψ ∈ C X)
    (h : ∀ v : Valuation L, v.Holds φ → v.Holds ψ → v.Holds χ) : χ ∈ C X :=
  -- `χ` follows from `{φ, ψ}`, whose members follow from `X`; conclude by cut.
  mem_trans (IsClassical.mem_of_tautEntails (X := {φ, ψ})
      fun v hv ↦ h v (hv φ (.inl rfl)) (hv ψ (.inr rfl)))
    (Set.insert_subset hφ (Set.singleton_subset_iff.2 hψ))

/-- Proof by cases: what follows from `X` with `φ` and from `X` with `∼φ` follows from `X`. -/
theorem mem_of_insert_of_insert_not (h : ψ ∈ C (insert φ X)) (h' : ψ ∈ C (insert (∼φ) X)) :
    ψ ∈ C X :=
  -- `ψ` follows from `X` with the tautology `φ ⊔ ∼φ`, which can be cut.
  mem_trans (IsClassical.mem_insert_or h h') (Set.insert_subset
    (mem_of_taut₀ fun v ↦ by simp [Classical.em]) (C.le_closure X))

/-- The deduction theorem: `ψ` follows from `X` with `φ` iff `φ ⟹ ψ` follows from `X`. -/
theorem mem_insert_iff : ψ ∈ C (insert φ X) ↔ (φ ⟹ ψ) ∈ C X := by
  constructor
  · -- (→) By cases: with `φ`, the implication follows from `ψ`; with `∼φ`, it is a tautological
    -- consequence.
    exact fun h ↦ mem_of_insert_of_insert_not (mem_of_taut₁ h fun v hv ↦ by simp [hv])
      (mem_of_taut₁ (mem_of_mem (Set.mem_insert _ _)) fun v hv ↦ by simp_all)
  · -- (←) Modus ponens with the premise `φ`.
    exact fun h ↦ mem_of_taut₂ (mem_of_mem (Set.mem_insert _ _))
      (mem_mono h (Set.subset_insert _ _)) fun v hφ hi ↦ (v.holds_imp _ _).1 hi hφ

/-- Two formulas are equivalent iff their bi-implication is a tautology. This connects the two ways
in which the literature states extensionality postulates. -/
theorem singleton_eq_iff_iff_mem : C {φ} = C {ψ} ↔ (φ ⇔ ψ) ∈ C ∅ := by
  -- By the deduction theorem, both sides say that `φ ⟹ ψ` and `ψ ⟹ φ` are tautologies.
  rw [singleton_eq_iff, ← insert_empty_eq φ, ← insert_empty_eq ψ, mem_insert_iff, mem_insert_iff]
  exact ⟨fun h ↦ mem_of_taut₂ h.1 h.2 fun v ↦ by simp; tauto,
    fun h ↦ ⟨mem_of_taut₁ h fun v ↦ by simp; tauto, mem_of_taut₁ h fun v ↦ by simp; tauto⟩⟩

/-- Formulas with the same truth value under all valuations are equivalent. -/
theorem singleton_eq_of_taut (h : ∀ v : Valuation L, v.Holds φ ↔ v.Holds ψ) : C {φ} = C {ψ} :=
  -- Their bi-implication is true under all valuations.
  singleton_eq_iff_iff_mem.2 (mem_of_taut₀ fun v ↦ v.holds_iff.2 (h v))

/-- `X` is inconsistent iff `⊥` follows from it. -/
theorem not_consistent_iff : ¬C.Consistent X ↔ ⊥ ∈ C X := by
  -- `⊥` is a formula, and every formula follows from `⊥`.
  refine not_not.trans ⟨fun h ↦ h ▸ Set.mem_univ _, fun h ↦ Set.eq_univ_of_forall fun φ ↦ ?_⟩
  exact mem_of_taut₁ h fun v hv ↦ (v.not_holds_bot hv).elim

/-- `X` is inconsistent with `φ` iff `∼φ` follows from `X`. -/
theorem not_consistent_insert_iff : ¬C.Consistent (insert φ X) ↔ ∼φ ∈ C X := by
  -- By the deduction theorem the left side says that `φ ⟹ ⊥` follows from `X`.
  rw [not_consistent_iff, mem_insert_iff]
  exact ⟨fun h ↦ mem_of_taut₁ h fun v ↦ by simp, fun h ↦ mem_of_taut₁ h fun v ↦ by simp⟩

/-- `X` is consistent with `φ` iff `∼φ` does not follow from `X`. -/
theorem consistent_insert_iff : C.Consistent (insert φ X) ↔ ∼φ ∉ C X := by
  -- The contrapositive of `not_consistent_insert_iff`.
  rw [← not_consistent_insert_iff, not_not]

/-- `φ` is consistent iff `∼φ` is not a tautology. -/
theorem consistent_singleton_iff : C.Consistent {φ} ↔ ∼φ ∉ C ∅ := by
  -- `{φ}` is `∅` with `φ` added.
  rw [← insert_empty_eq φ, consistent_insert_iff]

end ConsequenceSystem

/-! ### Classical semantics -/

namespace SatisfactionSystem

open ConsequenceSystem

variable (S : SatisfactionSystem M L)

/-- A model of a classical satisfaction system as a valuation. -/
def valuation [S.IsClassical] (m : M) : Valuation L where
  Holds := S.Sat m
  not_holds_bot := IsClassical.not_sat_bot m
  holds_top := IsClassical.sat_top m
  holds_not := IsClassical.sat_not m
  holds_and := IsClassical.sat_and m
  holds_or := IsClassical.sat_or m
  holds_imp := IsClassical.sat_imp m

/-- Classical semantics gives a classical consequence operator. -/
instance isClassical_toConsequenceSystem [S.IsClassical] : S.toConsequenceSystem.IsClassical where
  -- Every model is a valuation, so tautological implications hold in all models.
  mem_of_tautEntails h m hm := h (S.valuation m) hm
  -- A model of `φ ⊔ ψ` is a model of `φ` or of `ψ`.
  mem_insert_or {X φ ψ χ} hφ hψ m hm := by
    rw [models_insert, Set.mem_inter_iff, mem_models_singleton, IsClassical.sat_or] at hm
    rcases hm with ⟨h | h, hX⟩
    · -- A model of `φ` and `X` satisfies `χ` by the first assumption.
      exact hφ m (by rw [models_insert]; exact ⟨mem_models_singleton.2 h, hX⟩)
    · -- A model of `ψ` and `X` satisfies `χ` by the second assumption.
      exact hψ m (by rw [models_insert]; exact ⟨mem_models_singleton.2 h, hX⟩)

variable {S}

/-- The models of `∼φ` are the interpretations that are no models of `φ`. -/
theorem models_not [S.IsClassical] : S.models {∼φ} = (S.models {φ})ᶜ := by
  -- Unfold both sides for a single model.
  ext m; simp

/-- `m` is a model of `∼φ` iff it is no model of `φ`. -/
theorem mem_models_not [S.IsClassical] {m : M} : m ∈ S.models {∼φ} ↔ m ∉ S.models {φ} := by
  -- Membership in the complement.
  rw [models_not, Set.mem_compl_iff]

/-- The models of `φ ⊓ ψ` are the common models of both formulas. -/
theorem models_and [S.IsClassical] : S.models {φ ⊓ ψ} = S.models {φ} ∩ S.models {ψ} := by
  -- Unfold both sides for a single model.
  ext m; simp

/-- The models of `φ ⊔ ψ` are the models of one of the formulas. -/
theorem models_or [S.IsClassical] : S.models {φ ⊔ ψ} = S.models {φ} ∪ S.models {ψ} := by
  -- Unfold both sides for a single model.
  ext m; simp

/-- The models of what two theories have in common are the models of one of them. -/
theorem models_inter [S.IsClassical] (hX : S.toConsequenceSystem.IsClosed X)
    (hY : S.toConsequenceSystem.IsClosed Y) : S.models (X ∩ Y) = S.models X ∪ S.models Y := by
  refine subset_antisymm (fun m hm ↦ ?_) (Set.union_subset (models_antitone Set.inter_subset_left)
    (models_antitone Set.inter_subset_right))
  -- If `m` is no model of `X` and no model of `Y`, then it violates some `φ ∈ X` and some `ψ ∈ Y`.
  by_contra h
  rw [Set.mem_union, not_or] at h
  obtain ⟨φ, hφX, hφ⟩ : ∃ φ ∈ X, ¬S.Sat m φ := by simpa using h.1
  obtain ⟨ψ, hψY, hψ⟩ : ∃ ψ ∈ Y, ¬S.Sat m ψ := by simpa using h.2
  -- But `φ ⊔ ψ` is in both theories, so `m` satisfies it, a contradiction.
  have hor := hm (φ ⊔ ψ) ⟨(mem_iff_of_isClosed hX).1 (mem_of_taut₁ (mem_of_mem hφX)
      fun v ↦ by simp; tauto),
    (mem_iff_of_isClosed hY).1 (mem_of_taut₁ (mem_of_mem hψY) fun v ↦ by simp; tauto)⟩
  exact ((IsClassical.sat_or m φ ψ).1 hor).elim hφ hψ

/-- For classical semantics, `X` is consistent iff it has a model. -/
theorem consistent_iff [S.IsClassical] :
    S.toConsequenceSystem.Consistent X ↔ (S.models X).Nonempty := by
  -- `X` is inconsistent iff all its models satisfy `⊥`, i.e. iff it has no model.
  rw [← not_iff_not, not_consistent_iff, mem_toConsequenceSystem_iff, Set.not_nonempty_iff_eq_empty,
    Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun m ↦ by simp

/-- Entailment is compact iff every finitely satisfiable set of formulas is satisfiable. The right
side is the assumption of compactness in Kraus, Lehmann, Magidor (1990), Section 2.1. -/
theorem isCompact_iff [S.IsClassical] : S.toConsequenceSystem.IsCompact ↔
    ∀ X : Set L, (∀ Y ⊆ X, Y.Finite → (S.models Y).Nonempty) → (S.models X).Nonempty := by
  constructor
  · -- (→) If `X` has no model, then `⊥` follows from `X`, hence from a finite subset of `X`.
    intro hC X hX
    by_contra h
    rw [← consistent_iff, not_consistent_iff] at h
    obtain ⟨Y, hYX, hY, hbot⟩ := hC.exists_finite_subset h
    exact not_consistent_iff.2 hbot (consistent_iff.2 (hX Y hYX hY))
  · -- (←) If `φ` follows from `X`, then `X ∪ {∼φ}` has no model, so some finite `Y ⊆ X ∪ {∼φ}`
    -- has none either. Then `φ` follows from the finite set `Y \ {∼φ} ⊆ X`.
    refine fun h ↦ ⟨fun {X φ} hφ ↦ ?_⟩
    have hX : ¬(S.models (insert (∼φ) X)).Nonempty := by
      rintro ⟨m, hm⟩
      rw [models_insert] at hm
      exact (IsClassical.sat_not m φ).1 (mem_models_singleton.1 hm.1) (hφ m hm.2)
    obtain ⟨Y, hYX, hY, hYm⟩ : ∃ Y ⊆ insert (∼φ) X, Y.Finite ∧ ¬(S.models Y).Nonempty := by
      by_contra! hfin
      exact hX (h _ hfin)
    refine ⟨Y \ {∼φ}, by simpa using hYX, hY.subset Set.sdiff_subset, fun m hm ↦ ?_⟩
    -- A model of `Y \ {∼φ}` that does not satisfy `φ` would be a model of `Y`.
    by_contra hmφ
    refine hYm ⟨m, fun ψ hψ ↦ ?_⟩
    by_cases hne : ψ = ∼φ
    · exact hne ▸ (IsClassical.sat_not m φ).2 hmφ
    · exact hm ψ ⟨hψ, hne⟩

omit [Connectives L] in
/-- With finitely many models, entailment is compact. -/
theorem isCompact_of_finite [Finite M] : S.toConsequenceSystem.IsCompact where
  exists_finite_subset {X φ} hφ := by
    -- For each `m` that is not a model of `X`, choose a formula `f m` of `X` that is false in `m`.
    have h : ∀ m, m ∉ S.models X → ∃ ψ ∈ X, ¬S.Sat m ψ := fun m hm ↦ by simpa using hm
    choose f hfX hf using h
    -- These finitely many formulas have the same models as `X`.
    refine ⟨Set.range fun m : {m // m ∉ S.models X} ↦ f m.val m.property,
      Set.range_subset_iff.2 fun m ↦ hfX _ _, Set.finite_range _, fun m hm ↦ hφ m ?_⟩
    by_contra hmX
    exact hf m hmX (hm _ ⟨⟨m, hmX⟩, rfl⟩)

end SatisfactionSystem

end Tarskian

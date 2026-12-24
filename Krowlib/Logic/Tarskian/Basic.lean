/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Mathlib.Order.Closure
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Tarskian logics

A logic in the sense of Tarski, over an arbitrary set of formulas, in three representations: by its
models (satisfaction system), by its consequence operator (consequence system), and by a one-step
derivation operator (derivation system). The definitions and the passages between them follow
Sernadas, Sernadas, Caleiro (1997), Section 2.

## Main definitions

* `Tarskian.SatisfactionSystem M L`: a satisfaction relation between models `M` and formulas `L`.
* `Tarskian.ConsequenceSystem L`: a consequence operator, i.e. a closure operator on sets of
  formulas.
* `Tarskian.DerivationSystem L`: a one-step derivation operator, which is reflexive and monotone,
  but need not be idempotent.
* `Tarskian.SatisfactionSystem.toConsequenceSystem`: semantic entailment.
* `Tarskian.ConsequenceSystem.toSatisfactionSystem`: the theories as models.
* `Tarskian.DerivationSystem.toConsequenceSystem`: iterated derivation, a least fixed point.
* `Tarskian.ConsequenceSystem.toDerivationSystem`: the consequence operator as a single step.
* `Tarskian.DerivationSystem.ofRules`: the derivation system of a set of inference rules.
* `Tarskian.ConsequenceSystem.IsCompact`: consequences follow from finitely many premises.
* `Tarskian.ConsequenceSystem.Consistent`: not every formula is a consequence.
* `Tarskian.SatisfactionSystem.IsExpressive`: every set of models is defined by a single formula;
  `Tarskian.SatisfactionSystem.formOf` chooses one.

## Main results

* `Tarskian.ConsequenceSystem.toConsequenceSystem_toSatisfactionSystem`,
  `Tarskian.ConsequenceSystem.toConsequenceSystem_toDerivationSystem`: a consequence system is
  recovered from its theories, and from its operator read as a derivation step. So every logic has
  all three representations.
* `Tarskian.DerivationSystem.mem_toConsequenceSystem_iff`: the consequences are the formulas that
  have a derivation.
* `Tarskian.DerivationSystem.isCompact_ofRules`: rules with finitely many premises give a compact
  consequence system.

## Conventions

* `L` is the type of formulas and `M` the type of models; formulas `φ`, `ψ`, `χ`; sets of formulas
  `X`, `Y`; theories `K`; models `m`; sets of models `N`; satisfaction systems `S`, consequence
  systems `C`, derivation systems `D`.
* `φ ∈ C X` says that `φ` is a consequence of `X`, usually written `φ ∈ Cn(X)` or `X ⊢ φ`; `φ` is a
  *tautology* of `C` if `φ ∈ C ∅`; `C {φ} = C {ψ}` says that `φ` and `ψ` are equivalent.
* A *theory* of `C`, also called a belief set, is a set of formulas `K` with `C.IsClosed K`.

## Implementation notes

* **Consequence systems are Mathlib's closure operators** on `Set L`, since Definition 2.4 of the
  paper asks for exactly their properties. `ConsequenceSystem` is an abbreviation, so all of
  Mathlib's API applies; the theories are the closed sets `C.Closeds`, and Mathlib shows that they
  form a complete lattice (`ClosureOperator.gi`), which is the theory space of Definition 2.10.
* **No designated formula or model.** The paper equips every language with a formula "true" and
  every class of models with an "improper" model that satisfies all formulas. Both are left out
  here: the usual semantics of propositional or first-order logic has no improper model, and the
  results of this file do not need them.
* The language is an arbitrary type. Connectives are added in `Krowlib.Logic.Tarskian.Classical`.

## References

* A. Sernadas, C. Sernadas, C. Caleiro, *Synchronization of logics*, Studia Logica 59 (1997).
* A. Tarski, *Fundamentale Begriffe der Methodologie der deduktiven Wissenschaften I*, Monatshefte
  für Mathematik und Physik 37 (1930).
-/

@[expose] public section

namespace Tarskian

universe u v

/-! ### The three representations -/

/-- A satisfaction system: a relation between the models `M` and the formulas `L`.
Sernadas, Sernadas, Caleiro (1997), Definition 2.1.

Deviation: the paper also designates a formula that all models satisfy and a model that satisfies
all formulas; see the implementation notes. -/
structure SatisfactionSystem (M : Type u) (L : Type v) where
  /-- `S.Sat m φ`: the model `m` satisfies the formula `φ`. -/
  Sat : M → L → Prop

/-- A consequence system: an operator on sets of formulas that is reflexive (`X ⊆ C X`), idempotent
(`C (C X) = C X`) and monotone. Sernadas, Sernadas, Caleiro (1997), Definition 2.4.

Deviation: the paper also designates a formula `t` with `C {t} ⊆ C ∅`; see the implementation
notes. -/
abbrev ConsequenceSystem (L : Type v) := ClosureOperator (Set L)

/-- A (one-step) derivation system: an operator on sets of formulas that is reflexive and monotone.
`D.step X` contains `X` and what is derivable from `X` in one step.
Sernadas, Sernadas, Caleiro (1997), Definition 2.7.

Deviation: the paper also designates a formula `t` with `D.step {t} ⊆ D.step ∅`; see the
implementation notes. -/
structure DerivationSystem (L : Type v) where
  /-- The formulas derivable from `X` in one step. -/
  step : Set L → Set L
  /-- Reflexivity: premises are derivable. -/
  subset_step : ∀ X, X ⊆ step X
  /-- Monotonicity: more premises derive more formulas. -/
  step_mono : ∀ ⦃X Y⦄, X ⊆ Y → step X ⊆ step Y

variable {M : Type u} {L : Type v}

/-! ### Satisfaction systems -/

namespace SatisfactionSystem

variable (S : SatisfactionSystem M L) {X Y : Set L} {φ : L} {m : M}

/-- The models of `X`: those that satisfy every formula of `X`. Written `Mod(X)` or `⟦X⟧`. -/
def models (X : Set L) : Set M := {m | ∀ φ ∈ X, S.Sat m φ}

/-- The theory of a set of models `N`: the formulas that all of them satisfy. Written `Th(N)`. -/
def theoryOf (N : Set M) : Set L := {φ | ∀ m ∈ N, S.Sat m φ}

/-- `S` is expressive: every set of models is the set of models of a single formula. This holds for
propositional logic with finitely many atoms. -/
class IsExpressive : Prop where
  /-- The defining formula. -/
  exists_models_eq : ∀ N : Set M, ∃ φ : L, S.models {φ} = N

/-- A formula whose models are the members of `N`. Written `form(m₁, m₂, …)` for
`N = {m₁, m₂, …}`. -/
noncomputable def formOf [S.IsExpressive] (N : Set M) : L :=
  (IsExpressive.exists_models_eq (S := S) N).choose

variable {S}

/-- `m` is a model of `X` iff it satisfies every formula of `X`. -/
@[simp] theorem mem_models : m ∈ S.models X ↔ ∀ φ ∈ X, S.Sat m φ :=
  -- Holds by definition of `models`.
  Iff.rfl

/-- `φ` is in the theory of `N` iff all models in `N` satisfy it. -/
@[simp] theorem mem_theoryOf {N : Set M} : φ ∈ S.theoryOf N ↔ ∀ m ∈ N, S.Sat m φ :=
  -- Holds by definition of `theoryOf`.
  Iff.rfl

/-- The models of a single formula are those that satisfy it. -/
theorem mem_models_singleton : m ∈ S.models {φ} ↔ S.Sat m φ := by
  -- The condition for all formulas of `{φ}` is the condition for `φ`.
  simp

/-- The models of `formOf N` are the members of `N`. -/
@[simp] theorem models_formOf [S.IsExpressive] (N : Set M) : S.models {S.formOf N} = N :=
  -- By the choice of the formula.
  (IsExpressive.exists_models_eq N).choose_spec

/-- In an expressive logic, a set of models is recovered from its theory. -/
@[simp] theorem models_theoryOf [S.IsExpressive] (N : Set M) : S.models (S.theoryOf N) = N := by
  refine subset_antisymm (fun m hm ↦ ?_) fun m hm φ hφ ↦ hφ m hm
  -- The formula that defines `N` is in the theory of `N`, so all models of the theory satisfy it.
  rw [← models_formOf (S := S) N, mem_models_singleton]
  exact hm _ fun m' hm' ↦ mem_models_singleton.1 ((models_formOf (S := S) N).symm ▸ hm')

/-- More formulas have fewer models. -/
theorem models_antitone (h : X ⊆ Y) : S.models Y ⊆ S.models X :=
  -- A model of `Y` satisfies each formula of `X`, since it is in `Y`.
  fun _ hm φ hφ ↦ hm φ (h hφ)

/-- The models of `X ∪ {φ}` are the models of `X` that satisfy `φ`. -/
theorem models_insert : S.models (insert φ X) = S.models {φ} ∩ S.models X := by
  -- The condition for `insert φ X` is the one for `φ` and the one for `X`.
  ext m; simp

variable (S)

/-- The consequence system of a satisfaction system, i.e. semantic entailment: `φ` follows from `X`
iff every model of `X` satisfies `φ`. This is the functor `G` of Sernadas, Sernadas, Caleiro (1997),
Prop/Definition 2.14, on objects. -/
def toConsequenceSystem : ConsequenceSystem L :=
  .mk' (fun X ↦ S.theoryOf (S.models X))
    -- Monotone: more premises have fewer models, and fewer models satisfy more formulas in common.
    (fun _ _ h _ hφ m hm ↦ hφ m (models_antitone h hm))
    -- Reflexive: a model of `X` satisfies the members of `X`.
    (fun _ φ hφ _ hm ↦ hm φ hφ)
    -- Idempotent: a model of `X` is a model of all consequences of `X`.
    (fun _ _ hφ m hm ↦ hφ m fun _ hψ ↦ hψ m hm)

variable {S}

/-- `φ` is a semantic consequence of `X` iff every model of `X` satisfies `φ`. -/
theorem mem_toConsequenceSystem_iff :
    φ ∈ S.toConsequenceSystem X ↔ ∀ m ∈ S.models X, S.Sat m φ :=
  -- Holds by definition of `toConsequenceSystem`.
  Iff.rfl

/-- `ψ` is a semantic consequence of the single formula `φ` iff every model of `φ` satisfies
`ψ`. -/
theorem mem_toConsequenceSystem_singleton_iff {ψ : L} :
    ψ ∈ S.toConsequenceSystem {φ} ↔ S.models {φ} ⊆ S.models {ψ} := by
  -- Unfold the consequences and the models of single formulas.
  simp [mem_toConsequenceSystem_iff, Set.subset_def]

/-- A set of formulas and its consequences have the same models. -/
@[simp] theorem models_toConsequenceSystem :
    S.models (S.toConsequenceSystem X) = S.models X :=
  -- "⊆": `X` is contained in its consequences. "⊇": models of `X` satisfy the consequences of `X`.
  subset_antisymm (models_antitone (S.toConsequenceSystem.le_closure X)) fun m hm _ hφ ↦ hφ m hm

/-- The theory of any set of models is a theory of the consequence system. -/
theorem isClosed_theoryOf (N : Set M) : S.toConsequenceSystem.IsClosed (S.theoryOf N) :=
  -- The members of `N` are models of the theory of `N`, so they satisfy its consequences.
  ClosureOperator.isClosed_iff_closure_le.2 fun _ hφ m hm ↦ hφ m fun _ hψ ↦ hψ m hm

/-- One theory is contained in another iff it has more models. Used to translate inclusions of
belief sets into inclusions of sets of models. -/
theorem subset_iff_models_subset (hY : S.toConsequenceSystem.IsClosed Y) :
    X ⊆ Y ↔ S.models Y ⊆ S.models X := by
  refine ⟨models_antitone, fun h φ hφ ↦ ?_⟩
  -- A formula of `X` holds in the models of `X`, hence in those of `Y`; so it follows from `Y`.
  rw [← hY.closure_eq]
  exact fun m hm ↦ h hm φ hφ

/-- Two theories with the same models are equal. -/
theorem eq_iff_models_eq (hX : S.toConsequenceSystem.IsClosed X)
    (hY : S.toConsequenceSystem.IsClosed Y) : X = Y ↔ S.models X = S.models Y := by
  -- Split both equalities into two inclusions.
  rw [subset_antisymm_iff, subset_antisymm_iff, subset_iff_models_subset hY,
    subset_iff_models_subset hX, and_comm]

end SatisfactionSystem

/-! ### Consequence systems -/

namespace ConsequenceSystem

variable (C : ConsequenceSystem L) {X Y K : Set L} {φ ψ : L}

/-- `X` is consistent: some formula is not a consequence of `X`. Tarski (1930). -/
def Consistent (X : Set L) : Prop := C X ≠ Set.univ

/-- `C` is compact: every consequence of `X` is a consequence of a finite subset of `X`. -/
class IsCompact : Prop where
  /-- The finite subset. -/
  exists_finite_subset : ∀ {X : Set L} {φ : L}, φ ∈ C X → ∃ Y ⊆ X, Y.Finite ∧ φ ∈ C Y

/-- The satisfaction system of a consequence system: the models are the theories, and a theory
satisfies its members. This is the functor `F` of Sernadas, Sernadas, Caleiro (1997),
Prop/Definition 2.13, on objects. -/
def toSatisfactionSystem : SatisfactionSystem C.Closeds L where
  Sat K φ := φ ∈ K.val

/-- The derivation system of a consequence system: all consequences are derived in a single step.
This is the functor `Y` of Sernadas, Sernadas, Caleiro (1997), Prop/Definition 2.18, on objects. -/
def toDerivationSystem : DerivationSystem L where
  step := C
  subset_step := C.le_closure
  step_mono _ _ h := C.monotone h

variable {C}

/-- Every formula of `X` is a consequence of `X`. -/
theorem mem_of_mem (h : φ ∈ X) : φ ∈ C X :=
  -- Reflexivity of the consequence operator.
  C.le_closure X h

/-- Consequences are preserved when the premises are enlarged. -/
theorem mem_mono (hφ : φ ∈ C X) (h : X ⊆ Y) : φ ∈ C Y :=
  -- Monotonicity of the consequence operator.
  C.monotone h hφ

/-- Cut: if all premises in `Y` are consequences of `X`, then so are the consequences of `Y`. As the
paper remarks after Definition 2.4, this corresponds to idempotence. -/
theorem mem_trans (hφ : φ ∈ C Y) (h : Y ⊆ C X) : φ ∈ C X :=
  -- `C Y` is the smallest theory that contains `Y`, and `C X` is a theory.
  C.closure_min h (C.isClosed_closure X) hφ

/-- The consequences of a theory are its members. -/
theorem mem_iff_of_isClosed (hK : C.IsClosed K) : φ ∈ C K ↔ φ ∈ K := by
  -- A theory equals the set of its consequences.
  rw [hK.closure_eq]

/-- A theory contains all tautologies. -/
theorem mem_of_mem_empty (hK : C.IsClosed K) (h : φ ∈ C ∅) : φ ∈ K :=
  -- A tautology follows from every set, in particular from the theory `K`.
  (mem_iff_of_isClosed hK).1 (mem_mono h (Set.empty_subset K))

/-- Two formulas are equivalent iff each one is a consequence of the other. -/
theorem singleton_eq_iff : C {φ} = C {ψ} ↔ φ ∈ C {ψ} ∧ ψ ∈ C {φ} := by
  constructor
  · -- (→) Each formula is a consequence of itself, hence of the other one.
    exact fun h ↦ ⟨h ▸ mem_of_mem rfl, h ▸ mem_of_mem rfl⟩
  · -- (←) By cut, the consequences of each formula are consequences of the other one.
    rintro ⟨hφ, hψ⟩
    exact subset_antisymm (fun _ h ↦ mem_trans h (Set.singleton_subset_iff.2 hφ))
      (fun _ h ↦ mem_trans h (Set.singleton_subset_iff.2 hψ))

/-- A subset of a consistent set is consistent. -/
theorem Consistent.mono (hY : C.Consistent Y) (h : X ⊆ Y) : C.Consistent X :=
  -- If all formulas followed from `X`, then they would follow from `Y`.
  fun hX ↦ hY (Set.eq_univ_of_univ_subset (hX ▸ C.monotone h))

/-- A consequence system is the semantic entailment of its own theories: `φ` follows from `X` iff
`φ` is in all theories that contain `X`. Sernadas, Sernadas, Caleiro (1997), Theorem 2.15, part 3 of
the proof. -/
@[simp] theorem toConsequenceSystem_toSatisfactionSystem :
    C.toSatisfactionSystem.toConsequenceSystem = C := by
  ext X φ
  constructor
  · -- "⊆": `C X` is itself a theory that contains `X`.
    exact fun h ↦ h ⟨C X, C.isClosed_closure X⟩ (C.le_closure X)
  · -- "⊇": a theory that contains `X` contains the consequences of `X`.
    exact fun hφ K hK ↦ C.closure_min hK K.property hφ

end ConsequenceSystem

/-! ### Derivation systems -/

namespace DerivationSystem

variable (D : DerivationSystem L) {X Y : Set L} {φ : L}

/-- The derivation step as a monotone map. Used to apply Mathlib's results on fixed points. -/
def stepHom : Set L →o Set L := ⟨D.step, D.step_mono⟩

/-- `D.Derivable X φ`: there is a derivation of `φ` from the premises `X`, built from the premises
by derivation steps. -/
inductive Derivable (X : Set L) : L → Prop
  /-- A premise is derivable. -/
  | premise {φ : L} : φ ∈ X → Derivable X φ
  /-- What one step derives from derivable formulas is derivable. -/
  | step {Y : Set L} {φ : L} : (∀ ψ ∈ Y, Derivable X ψ) → φ ∈ D.step Y → Derivable X φ

/-- The consequence system of a derivation system: the consequences of `X` are the least fixed point
of the derivation step that contains `X`. This is the functor `X` of Sernadas, Sernadas, Caleiro
(1997), Prop/Definition 2.17, on objects.

Deviation: the paper reaches the least fixed point by iterating the step along the ordinals; here it
is Mathlib's `OrderHom.nextFixed`. `exists_lfpApprox_eq` shows that both agree. -/
def toConsequenceSystem : ConsequenceSystem L :=
  .mk₂ (fun X ↦ D.stepHom.nextFixed X (D.subset_step X))
    -- Reflexive: the fixed point contains `X`.
    (fun X ↦ D.stepHom.le_nextFixed (D.subset_step X))
    -- If the fixed point above `Y` contains `X`, then it contains the least one above `X`.
    (fun X _ h ↦ D.stepHom.nextFixed_le (D.subset_step X) h)

variable {D}

/-- The consequences of `X` are closed under derivation steps. -/
theorem step_toConsequenceSystem : D.step (D.toConsequenceSystem X) = D.toConsequenceSystem X :=
  -- They are a fixed point of the derivation step by definition.
  (D.stepHom.nextFixed X (D.subset_step X)).property

/-- The consequences of `X` are contained in every set that contains `X` and is closed under
derivation steps. -/
theorem toConsequenceSystem_subset (hX : X ⊆ Y) (hY : D.step Y ⊆ Y) :
    D.toConsequenceSystem X ⊆ Y :=
  -- By reflexivity `Y` is a fixed point, and the consequences are the least one above `X`.
  D.stepHom.nextFixed_le (D.subset_step X) (y := ⟨Y, subset_antisymm hY (D.subset_step Y)⟩) hX

/-- The theories of the consequence system are the sets closed under derivation steps. -/
theorem isClosed_iff_step_subset : D.toConsequenceSystem.IsClosed X ↔ D.step X ⊆ X := by
  constructor
  · -- (→) A theory is the set of its consequences, which is closed under steps.
    intro h
    rw [← h.closure_eq, step_toConsequenceSystem]
  · -- (←) A set closed under steps contains its consequences, which are the least such set.
    exact fun h ↦
      ClosureOperator.isClosed_iff_closure_le.2 (toConsequenceSystem_subset subset_rfl h)

/-- The consequences of `X` are the formulas derivable from `X`. -/
theorem mem_toConsequenceSystem_iff : φ ∈ D.toConsequenceSystem X ↔ D.Derivable X φ := by
  constructor
  · -- (→) The derivable formulas contain `X` and are closed under derivation steps.
    exact fun h ↦ toConsequenceSystem_subset (Y := {φ | D.Derivable X φ})
      (fun _ hψ ↦ Derivable.premise hψ) (fun _ hφ ↦ Derivable.step (fun _ hψ ↦ hψ) hφ) h
  · -- (←) Induction on the derivation.
    intro h
    induction h with
    -- A premise is a consequence.
    | premise hφ => exact ConsequenceSystem.mem_of_mem hφ
    -- A step from consequences yields a consequence, by monotonicity of the step.
    | step _ hφ ih => exact step_toConsequenceSystem.subset (D.step_mono ih hφ)

/-- The consequences of `X` are reached by iterating the derivation step along the ordinals. This is
the definition of the least fixed point in Sernadas, Sernadas, Caleiro (1997), Theorem 2.16. -/
theorem exists_lfpApprox_eq (X : Set L) :
    ∃ a, OrdinalApprox.lfpApprox D.stepHom X a = D.toConsequenceSystem X := by
  -- The iteration has become stationary at the successor of the cardinality of `Set L`.
  have ha := OrdinalApprox.lfpApprox_ord_mem_fixedPoint D.stepHom (D.subset_step X)
  refine ⟨(Order.succ (Cardinal.mk (Set L))).ord, subset_antisymm ?_ ?_⟩
  · -- "⊆": all stages of the iteration are contained in every fixed point above `X`.
    exact OrdinalApprox.lfpApprox_le_of_mem_fixedPoints D.stepHom step_toConsequenceSystem
      (D.toConsequenceSystem.le_closure X) _
  · -- "⊇": the stationary stage contains `X` and is closed under steps.
    exact toConsequenceSystem_subset (OrdinalApprox.le_lfpApprox D.stepHom) (le_of_eq ha)

/-- A consequence system is recovered from its operator, read as a derivation step.
Sernadas, Sernadas, Caleiro (1997), Theorem 2.19, part 3 of the proof. -/
@[simp] theorem _root_.Tarskian.ConsequenceSystem.toConsequenceSystem_toDerivationSystem
    (C : ConsequenceSystem L) : C.toDerivationSystem.toConsequenceSystem = C := by
  ext1 X
  -- "⊆": `C X` contains `X` and is closed under `C`. "⊇": `C X` is what a single step derives.
  exact subset_antisymm
    (toConsequenceSystem_subset (C.le_closure X) (C.idempotent X).subset)
    (fun φ hφ ↦ mem_toConsequenceSystem_iff.2 (.step (fun _ ↦ .premise) hφ))

/-! ### Inference rules -/

/-- The derivation system of a set of inference rules `R`. A rule `(Y, φ)` has the premises `Y` and
the conclusion `φ`; one step adds the conclusions of all rules whose premises are available. An
axiom is a rule without premises. -/
def ofRules (R : Set (Set L × L)) : DerivationSystem L where
  step X := X ∪ {φ | ∃ Y, (Y, φ) ∈ R ∧ Y ⊆ X}
  subset_step _ := Set.subset_union_left
  step_mono _ _ h := Set.union_subset_union h fun _ ⟨Y, hR, hY⟩ ↦ ⟨Y, hR, hY.trans h⟩

/-- If every rule has finitely many premises, then the consequence system is compact. -/
theorem isCompact_ofRules {R : Set (Set L × L)} (hR : ∀ r ∈ R, r.1.Finite) :
    (ofRules R).toConsequenceSystem.IsCompact where
  exists_finite_subset {X φ} hφ := by
    -- The formulas that follow from finitely many formulas of `X` contain `X` and are closed under
    -- derivation steps, so they contain all consequences of `X`.
    refine toConsequenceSystem_subset
      (Y := {φ | ∃ Y ⊆ X, Y.Finite ∧ φ ∈ (ofRules R).toConsequenceSystem Y}) ?_ ?_ hφ
    · -- A formula of `X` follows from itself.
      exact fun ψ hψ ↦ ⟨{ψ}, Set.singleton_subset_iff.2 hψ, Set.finite_singleton ψ,
        ConsequenceSystem.mem_of_mem rfl⟩
    · rintro ψ (hψ | ⟨Z, hZR, hZ⟩)
      · -- The formula `ψ` was available before the step.
        exact hψ
      · -- The formula `ψ` is the conclusion of a rule with premises `Z`. Each premise `χ` follows
        -- from a finite subset `F χ` of `X`; collect these sets.
        have hZ' : ∀ χ ∈ Z, ∃ Y ⊆ X, Y.Finite ∧ χ ∈ (ofRules R).toConsequenceSystem Y := hZ
        choose! F hFX hF hFC using hZ'
        refine ⟨⋃ χ ∈ Z, F χ, Set.iUnion₂_subset hFX, (hR _ hZR).biUnion hF, ?_⟩
        -- All premises follow from the finite union, so one more step derives `ψ`.
        refine mem_toConsequenceSystem_iff.2
          (.step (Y := Z) (fun χ hχ ↦ ?_) (.inr ⟨Z, hZR, subset_rfl⟩))
        exact mem_toConsequenceSystem_iff.1
          (ConsequenceSystem.mem_mono (hFC χ hχ) (Set.subset_biUnion_of_mem hχ))

end DerivationSystem

end Tarskian

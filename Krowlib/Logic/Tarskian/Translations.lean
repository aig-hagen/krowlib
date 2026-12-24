/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.Basic

/-!
# Translations between Tarskian logics

Translations between logics over different languages, for each of the three representations of a
logic, and the universal properties that connect the representations.

## Main definitions

* `Tarskian.SatisfactionSystem.IsMorphism`, `Tarskian.ConsequenceSystem.IsMorphism`,
  `Tarskian.DerivationSystem.IsMorphism`: translations of formulas that respect satisfaction,
  consequence and derivation steps.

## Main results

* `Tarskian.ConsequenceSystem.existsUnique_isMorphism_iff`: translations from `C` to the semantic
  entailment of `S` correspond to morphisms from the theories of `C` to `S`.
  Sernadas, Sernadas, Caleiro (1997), Theorem 2.15.
* `Tarskian.DerivationSystem.isMorphism_toConsequenceSystem_iff`: a translation respects single
  derivation steps iff it respects derivations.
  Sernadas, Sernadas, Caleiro (1997), Theorem 2.19.

## Implementation notes

* The paper states both results as adjunctions between categories. They are stated here as the
  bijections between morphisms that make up these adjunctions, without setting up the categories. In
  both cases the bijection leaves the translation of formulas unchanged.
* Morphisms are predicates on functions, since both sides of each result speak about the same
  function.

## References

* A. Sernadas, C. Sernadas, C. Caleiro, *Synchronization of logics*, Studia Logica 59 (1997).
-/

@[expose] public section

namespace Tarskian

variable {M M' L L' : Type*}

/-- A morphism of satisfaction systems from `S` to `S'`: a translation `h` of formulas and a
translation `r` of models in the opposite direction, such that `m'` satisfies `h φ` iff `r m'`
satisfies `φ`. Sernadas, Sernadas, Caleiro (1997), Definition 2.2. -/
def SatisfactionSystem.IsMorphism (S : SatisfactionSystem M L) (S' : SatisfactionSystem M' L')
    (h : L → L') (r : M' → M) : Prop :=
  ∀ m' φ, S'.Sat m' (h φ) ↔ S.Sat (r m') φ

/-- A morphism of consequence systems from `C` to `C'`: the translations of the consequences of `X`
are consequences of the translation of `X`.
Sernadas, Sernadas, Caleiro (1997), Definition 2.5. -/
def ConsequenceSystem.IsMorphism (C : ConsequenceSystem L) (C' : ConsequenceSystem L')
    (h : L → L') : Prop :=
  ∀ X, h '' C X ⊆ C' (h '' X)

/-- A morphism of derivation systems from `D` to `D'`: the translation of what one step derives from
`X` is derived by one step from the translation of `X`.
Sernadas, Sernadas, Caleiro (1997), Definition 2.8. -/
def DerivationSystem.IsMorphism (D : DerivationSystem L) (D' : DerivationSystem L')
    (h : L → L') : Prop :=
  ∀ X, h '' D.step X ⊆ D'.step (h '' X)

/-- A translation of formulas from `C` to the semantic entailment of `S` is a morphism iff it
extends to a morphism from the theories of `C` to `S`, and this extension is unique. It sends a
model `m` of `S` to the theory of formulas whose translation `m` satisfies.
Sernadas, Sernadas, Caleiro (1997), Theorem 2.15. -/
theorem ConsequenceSystem.existsUnique_isMorphism_iff (C : ConsequenceSystem L)
    (S : SatisfactionSystem M' L') (h : L → L') :
    (∃! r : M' → C.Closeds, C.toSatisfactionSystem.IsMorphism S h r) ↔
      C.IsMorphism S.toConsequenceSystem h := by
  constructor
  · -- (→) Let `r` be the extension, `φ ∈ C X` and `m` a model of the translation of `X`. Then the
    -- theory `r m` contains `X`, so it contains `φ`; hence `m` satisfies the translation of `φ`.
    rintro ⟨r, hr, -⟩ X _ ⟨φ, hφ, rfl⟩ m hm
    exact (hr m φ).2 (C.closure_min (fun ψ hψ ↦ (hr m ψ).1 (hm _ ⟨ψ, hψ, rfl⟩)) (r m).property hφ)
  · -- (←) Send each model of `S` to the theory of the formulas whose translation it satisfies.
    intro hh
    -- The formulas whose translation `m` satisfies form a theory: `m` is a model of their
    -- translations, hence it satisfies the translations of their consequences.
    have hclosed : ∀ m, C.IsClosed {φ | S.Sat m (h φ)} := fun m ↦
      ClosureOperator.isClosed_iff_closure_le.2 fun φ hφ ↦ hh _ ⟨φ, hφ, rfl⟩ m
        (by rintro _ ⟨ψ, hψ, rfl⟩; exact hψ)
    refine ⟨fun m ↦ ⟨_, hclosed m⟩, fun _ _ ↦ Iff.rfl, fun r hr ↦ ?_⟩
    -- Uniqueness: the condition on morphisms determines the members of each theory `r m`.
    funext m
    exact Subtype.ext (Set.ext fun φ ↦ (hr m φ).symm)

/-- A translation respects derivation steps iff it respects derivations, for every consequence
system as target. Sernadas, Sernadas, Caleiro (1997), Theorem 2.19. -/
theorem DerivationSystem.isMorphism_toConsequenceSystem_iff (D : DerivationSystem L)
    (C' : ConsequenceSystem L') (h : L → L') :
    D.toConsequenceSystem.IsMorphism C' h ↔ D.IsMorphism C'.toDerivationSystem h := by
  constructor
  · -- (→) What one step derives from `X` is a consequence of `X`.
    rintro hh X _ ⟨φ, hφ, rfl⟩
    exact hh X ⟨φ, mem_toConsequenceSystem_iff.2 (.step (fun _ ↦ .premise) hφ), rfl⟩
  · -- (←) Induction on the derivation of `φ` from `X`.
    rintro hh X _ ⟨φ, hφ, rfl⟩
    replace hφ := mem_toConsequenceSystem_iff.1 hφ
    induction hφ with
    -- The translation of a premise is a premise.
    | premise hφ => exact ConsequenceSystem.mem_of_mem ⟨_, hφ, rfl⟩
    -- A step from `Y`: its translation follows from the translation of `Y`, whose members follow
    -- from the translation of `X` by induction. Conclude by cut.
    | step _ hφ ih =>
      refine ConsequenceSystem.mem_trans (hh _ ⟨_, hφ, rfl⟩) ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      exact ih ψ hψ

end Tarskian

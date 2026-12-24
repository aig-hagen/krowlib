/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Propositional.Compactness
public import Krowlib.Logic.Tarskian.Classical

/-!
# Propositional logic as a Tarskian logic

Propositional logic satisfies all assumptions that belief change and nonmonotonic reasoning make on
the underlying logic. So the results of `Krowlib/BeliefChange/` and
`Krowlib/NonmonotonicReasoning/` apply to it.

## Main definitions

* `PL.satisfactionSystem U`: propositional logic over the atoms `U` as a satisfaction system.

## Main results

* `PL.mem_toConsequenceSystem_iff`: its consequence operator is propositional entailment.
* `PL.tautEntails_iff`: so is tautological implication.
* `PL.isCompact_toConsequenceSystem`: it is compact.
* `PL.isExpressive_satisfactionSystem`: over finitely many atoms, it is expressive.
-/

@[expose] public section

namespace PL

open Tarskian

variable {U : Type*} {Γ : Set (Formula U)} {φ : Formula U}

/-- The connectives of propositional formulas. -/
instance : Connectives (Formula U) where
  not := .not
  imp := .imp

/-- The negation of the Tarskian logic is that of propositional formulas. -/
@[simp] theorem hasNot_not_eq : Cslib.Logic.HasNot.not φ = φ.not :=
  -- Holds by definition of the instance.
  rfl

/-- The implication of the Tarskian logic is that of propositional formulas. -/
@[simp] theorem hasImp_imp_eq {ψ : Formula U} : Cslib.Logic.HasImp.imp φ ψ = φ.imp ψ :=
  -- Holds by definition of the instance.
  rfl

/-- Propositional logic over the atoms `U` as a satisfaction system. The models are the
interpretations, given as sets of true atoms. -/
def satisfactionSystem (U : Type*) : SatisfactionSystem (Set U) (Formula U) where
  Sat := Formula.Satisfies

/-- The satisfaction relation is that of propositional logic. -/
@[simp] theorem sat_satisfactionSystem {I : Set U} :
    (satisfactionSystem U).Sat I φ ↔ φ.Satisfies I :=
  -- Holds by definition of `satisfactionSystem`.
  Iff.rfl

/-- Interpretations respect the connectives. -/
instance : (satisfactionSystem U).IsClassical where
  not_sat_bot I := Formula.satisfies_bot (I := I)
  sat_top I := Formula.satisfies_top (I := I)
  sat_not _ _ := Formula.satisfies_not
  sat_and _ _ _ := Formula.satisfies_and
  sat_or _ _ _ := Formula.satisfies_or
  sat_imp _ _ _ := Formula.satisfies_imp

/-- The consequence operator of propositional logic is entailment. -/
theorem mem_toConsequenceSystem_iff :
    φ ∈ (satisfactionSystem U).toConsequenceSystem Γ ↔ Entails Γ φ :=
  -- Both sides say that all models of `Γ` satisfy `φ`.
  Iff.rfl

/-- For propositional logic, tautological implication is entailment. -/
theorem tautEntails_iff : TautEntails Γ φ ↔ Entails Γ φ := by
  constructor
  · -- (→) Every interpretation gives a valuation.
    exact fun h I hI ↦ h ((satisfactionSystem U).valuation I) hI
  · -- (←) A valuation `v` agrees with the interpretation of the atoms that are true under `v`.
    intro h v hv
    have hagree : ∀ ψ : Formula U, ψ.Satisfies {p | v.Holds (.atom p)} ↔ v.Holds ψ := by
      intro ψ
      -- Induction on `ψ`; both sides respect the connectives.
      induction ψ with
      -- An atom: by definition of the interpretation.
      | atom p => rfl
      -- `⊥` and `⊤`.
      | bot => exact iff_of_false id v.not_holds_bot
      | top => exact iff_of_true trivial v.holds_top
      -- The connectives: combine the induction hypotheses.
      | not ψ ih => exact (not_congr ih).trans (v.holds_not ψ).symm
      | and ψ χ ihψ ihχ => exact (and_congr ihψ ihχ).trans (v.holds_and ψ χ).symm
      | or ψ χ ihψ ihχ => exact (or_congr ihψ ihχ).trans (v.holds_or ψ χ).symm
      | imp ψ χ ihψ ihχ => exact (imp_congr ihψ ihχ).trans (v.holds_imp ψ χ).symm
    exact (hagree φ).1 (h _ fun ψ hψ ↦ (hagree ψ).2 (hv ψ hψ))

/-- Propositional logic is compact. -/
instance isCompact_toConsequenceSystem :
    (satisfactionSystem U).toConsequenceSystem.IsCompact :=
  -- By the compactness theorem, in terms of satisfiability.
  SatisfactionSystem.isCompact_iff.2 fun _ h ↦ satisfiable_iff_forall_finite.2 h

/-- Over finitely many atoms, propositional logic is expressive. -/
instance isExpressive_satisfactionSystem [Finite U] : (satisfactionSystem U).IsExpressive where
  exists_models_eq N := by
    -- Every set of interpretations is defined by a formula.
    obtain ⟨φ, hφ⟩ := Formula.exists_satisfies_iff_mem N
    exact ⟨φ, Set.ext fun I ↦ SatisfactionSystem.mem_models_singleton.trans (hφ I)⟩

end PL

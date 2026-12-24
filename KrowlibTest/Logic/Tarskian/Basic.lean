/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.FromPropositional
public import Krowlib.Logic.Tarskian.Translations

/-!
# Sanity checks for Tarskian logics

A derivation system with the rule of modus ponens, and propositional logic in its three
representations.
-/

@[expose] public section

namespace Tarskian.Examples

open PL DerivationSystem

/-! ### Modus ponens as a derivation system -/

/-- The derivation system over propositional formulas whose only rule is modus ponens. -/
def modusPonens : DerivationSystem (Formula (Fin 2)) :=
  ofRules {r | ∃ φ ψ, r = ({φ ⟹ ψ, φ}, ψ)}

/-- The atom `p`. -/
abbrev p : Formula (Fin 2) := .atom 0

/-- The atom `q`. -/
abbrev q : Formula (Fin 2) := .atom 1

/-- `q` is a consequence of `p ⟹ q` and `p`. -/
example : q ∈ modusPonens.toConsequenceSystem {p ⟹ q, p} :=
  -- One application of modus ponens to the premises.
  mem_toConsequenceSystem_iff.2 (.step (fun _ ↦ .premise) (.inr ⟨_, ⟨p, q, rfl⟩, subset_rfl⟩))

/-- Modus ponens alone is weaker than propositional logic: it derives nothing from no premises, in
particular not the tautology `p ⟹ p`. -/
example : (p ⟹ p) ∉ modusPonens.toConsequenceSystem ∅ := by
  -- The empty set is closed under modus ponens, since the rule has premises.
  refine fun h ↦ toConsequenceSystem_subset (Y := ∅) subset_rfl ?_ h
  rintro ψ (hψ | ⟨_, ⟨φ, ψ', heq⟩, hsub⟩)
  · exact hψ
  · obtain ⟨rfl, -⟩ := Prod.mk.inj heq
    exact (Set.notMem_empty _ (hsub (Set.mem_insert _ _))).elim

/-- The rule has finitely many premises, so the consequence system is compact. -/
example : modusPonens.toConsequenceSystem.IsCompact :=
  -- The premises are `φ ⟹ ψ` and `φ`.
  isCompact_ofRules (by rintro _ ⟨φ, ψ, rfl⟩; exact Set.toFinite _)

/-! ### Propositional logic in its three representations -/

/-- Going from propositional logic to its theories and back gives the same consequences. -/
example {U : Type*} :
    (satisfactionSystem U).toConsequenceSystem.toSatisfactionSystem.toConsequenceSystem =
      (satisfactionSystem U).toConsequenceSystem :=
  -- This holds for every consequence system.
  ConsequenceSystem.toConsequenceSystem_toSatisfactionSystem

/-- Propositional logic satisfies all assumptions on the logic, for any set of atoms. -/
example {U : Type*} : (satisfactionSystem U).toConsequenceSystem.IsClassical ∧
    (satisfactionSystem U).toConsequenceSystem.IsCompact :=
  -- Both are found as instances.
  ⟨inferInstance, inferInstance⟩

/-- Renaming atoms is a morphism of satisfaction systems: an interpretation satisfies the renamed
formula iff its preimage satisfies the original one. -/
example {U V : Type*} (f : U → V) : (satisfactionSystem U).IsMorphism (satisfactionSystem V)
    (Formula.map f) (f ⁻¹' ·) :=
  -- This is the substitution lemma for renamings.
  fun _ _ ↦ Formula.satisfies_map f

end Tarskian.Examples

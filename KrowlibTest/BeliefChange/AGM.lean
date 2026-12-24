/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.BeliefChange.AGM.Relational
public import Krowlib.BeliefChange.EpistemicSpace.Canonical
public import Krowlib.Logic.Tarskian.FromPropositional

/-!
# Sanity checks for AGM belief change

The postulates and representation theorems for propositional logic. In particular the postulates are
satisfiable for every belief set.
-/

@[expose] public section

namespace AGM.Examples

open Tarskian PL

variable {U : Type*} {K : Set (Formula U)}

/-- Full meet contraction selects all remainders. It satisfies the basic postulates, for every
belief set of propositional logic. So the basic postulates are satisfiable. -/
example (hK : (satisfactionSystem U).toConsequenceSystem.IsClosed K) :
    ∃ con, IsBasicContraction (satisfactionSystem U).toConsequenceSystem K con := by
  classical
  -- The selection function selects all remainders, or `K` if there are none.
  refine ⟨_, (isBasicContraction_iff_partialMeet hK).2
    ⟨fun R ↦ if R = ∅ then {K} else R, ⟨fun φ h ↦ ?_, fun φ h ↦ ?_, fun φ h ↦ ?_⟩, rfl⟩⟩
  · -- Only remainders are selected if there are any.
    simp [h.ne_empty]
  · -- Some remainder is selected.
    simpa [h.ne_empty] using h
  · -- Without remainders, `K` is selected.
    simp [h]

/-- The representation theorem for contraction applies to propositional logic with any set of
atoms. -/
example (hK : (satisfactionSystem U).toConsequenceSystem.IsClosed K) {con : _ → Set (Formula U)} :
    IsContraction (satisfactionSystem U).toConsequenceSystem K con ↔
      ∃ γ, IsSelection (satisfactionSystem U).toConsequenceSystem K γ ∧
        IsTransitivelyRelational (satisfactionSystem U).toConsequenceSystem K γ ∧
        con = partialMeet (satisfactionSystem U).toConsequenceSystem K γ :=
  -- All assumptions on the logic are found as instances.
  isContraction_iff_partialMeet hK

/-- All eight postulates for contraction are satisfiable: natural contraction contracts the beliefs
of every state accordingly. -/
example [Finite U] (Ψ : PreorderState (Set U)) :
    ∃ con, IsContraction (satisfactionSystem U).toConsequenceSystem
      ((EpistemicSpace.preorders (satisfactionSystem U)).bel Ψ) con :=
  -- Contraction of epistemic states is contraction of the beliefs in each state.
  ⟨_, EpistemicSpace.isContraction_iff_forall_agm.1
    EpistemicSpace.isIteratedContraction_naturalContraction.toIsContraction Ψ⟩

/-- All eight postulates for revision are satisfiable: lexicographic revision revises the beliefs of
every state accordingly. -/
example [Finite U] (Ψ : PreorderState (Set U)) :
    ∃ rev, IsRevision (satisfactionSystem U).toConsequenceSystem
      ((EpistemicSpace.preorders (satisfactionSystem U)).bel Ψ) rev :=
  -- Revision of epistemic states is revision of the beliefs in each state.
  ⟨_, EpistemicSpace.isRevision_iff_forall_agm.1
    EpistemicSpace.isIteratedRevision_lexRevision.toIsRevision Ψ⟩

end AGM.Examples

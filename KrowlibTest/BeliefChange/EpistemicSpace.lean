/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.BeliefChange.EpistemicSpace.Canonical
public import Krowlib.Logic.Tarskian.FromPropositional

/-!
# Sanity checks for epistemic spaces

Iterated revision and contraction of total preorders in propositional logic with two atoms.
-/

@[expose] public section

namespace EpistemicSpace.Examples

open Tarskian PL PL.Formula

/-- Propositional logic over two atoms. -/
abbrev S : SatisfactionSystem (Set (Fin 2)) (Formula (Fin 2)) := satisfactionSystem (Fin 2)

/-- The state in which all interpretations are equally plausible: nothing but tautologies is
believed. -/
def ignorant : PreorderState (Set (Fin 2)) where
  order := ⟨fun _ _ ↦ True, fun _ _ ↦ .inl trivial, fun _ _ ↦ trivial⟩
  consistent := True

/-- The atom `p`. -/
abbrev p : Formula (Fin 2) := atom 0

/-- The atom `q`. -/
abbrev q : Formula (Fin 2) := atom 1

/-- Lexicographic revision is an iterated revision operator for the total preorders over two
atoms. -/
example : IsIteratedRevision (preorders S) (lexRevision S) :=
  -- All assumptions on the logic are found as instances.
  isIteratedRevision_lexRevision

/-- Natural contraction is an iterated contraction operator for the total preorders over two
atoms. -/
example : IsIteratedContraction (preorders S) (naturalContraction S) :=
  -- All assumptions on the logic are found as instances.
  isIteratedContraction_naturalContraction

/-- After the revision by `p` and then by `q`, both are believed: the second revision does not undo
the first one. -/
example : p ⊓ q ∈ (preorders S).bel (lexRevision S (lexRevision S ignorant p) q) := by
  -- The models are the minimal models of `q` in the order after the revision by `p`.
  rw [mem_bel_iff, isRevisionCompatible_lexRevision]
  intro I hI
  obtain ⟨hq, hmin⟩ := TotalPreorder.mem_min.1 hI
  -- Compare `I` with the interpretation in which both atoms are true: if `p` were false in `I`,
  -- then this interpretation would be strictly more plausible.
  have hp := hmin Set.univ (by simp)
  simp only [lexRevision, sat_satisfactionSystem, satisfies_atom, Set.mem_univ, not_true, and_false,
    iff_true, false_or] at hp
  exact SatisfactionSystem.mem_models_singleton.2
    ⟨hp.1, SatisfactionSystem.mem_models_singleton.1 hq⟩

/-- In the state of ignorance `p` is not believed. -/
example : p ∉ (preorders S).bel ignorant := by
  -- The interpretation in which all atoms are false is a model of this state.
  intro h
  simpa using h ∅ ⟨trivial, TotalPreorder.mem_min.2 ⟨trivial, fun _ _ ↦ trivial⟩⟩

/-- The postulate (C11) as printed in Konieczny, Pino Pérez (2017) is violated by natural
contraction, in the state after the revision by `p`. -/
example : ¬IteratedContraction.C11Printed (preorders S) (naturalContraction S) := by
  have hrev := (isIteratedRevision_lexRevision (S := S)).toIsRevision
  -- After the revision by `p`, the beliefs are consistent and contain `p`, which is no tautology.
  refine isIteratedContraction_naturalContraction.toIsContraction.not_c11Printed
    (Ψ := lexRevision S ignorant p) (χ := p) (hrev.consistency _ _ ?_) (hrev.success _ _) fun h ↦ ?_
  · exact SatisfactionSystem.consistent_iff.2 ⟨Set.univ, by simp⟩
  · simpa using h ∅ (by simp)

end EpistemicSpace.Examples

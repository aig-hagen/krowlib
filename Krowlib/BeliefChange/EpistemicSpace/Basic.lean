/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.Classical

/-!
# Epistemic spaces

The framework for iterated belief change: agents are in epistemic states, each of which determines a
belief set, and belief change operators map epistemic states to epistemic states. The framework goes
back to Darwiche, Pearl (1997); epistemic spaces make the available epistemic states explicit.

## Main definitions

* `EpistemicSpace C E`: a nonempty set `E` of epistemic states with a belief set for each state.
* `EpistemicSpace.models 𝔼 Ψ` (`⟦Ψ⟧`): the models of the beliefs in the state `Ψ`.

## Conventions

* Epistemic spaces `𝔼` over the states `E`; epistemic states `Ψ`, `Φ`; belief sets `𝔼.bel Ψ`,
  written `Bel(Ψ)` in the literature.
* Belief change operators are functions `op : E → L → E`; `op Ψ φ` is the state after the change of
  `Ψ` by `φ`, and `op (op Ψ φ) ψ` the state after changing first by `φ` and then by `ψ`.
  Sauerwald, Thimm (2024), Definition 2.
* Interpretations `ω`, from the type `Ω`.

## Implementation notes

* **The logic.** Postulates are stated for an arbitrary consequence system `C`. Semantic
  characterizations need interpretations and are stated for the consequence system of a
  satisfaction system `S : SatisfactionSystem Ω L`. The literature works in propositional logic over
  a finite signature; what is used of it are the assumptions that the connectives are classical
  (`S.IsClassical`), that there are finitely many interpretations (`Finite Ω`), and that each set of
  interpretations is defined by a formula (`S.IsExpressive`).
* **Inconsistent beliefs are allowed**, as in Sauerwald, Thimm (2024). They are needed in order that
  revision by an inconsistent formula can be successful.

## References

* A. Darwiche, J. Pearl, *On the logic of iterated belief revision*, Artificial Intelligence 89
  (1997).
* K. Sauerwald, M. Thimm, *The realizability of revision and contraction operators in epistemic
  spaces*, arXiv:2407.20918 (2024).
-/

@[expose] public section

open Tarskian ConsequenceSystem SatisfactionSystem

/-- An epistemic space: a nonempty set of epistemic states `E`, together with a function that
assigns to each state a deductively closed set of formulas, the beliefs in this state.
Sauerwald, Thimm (2024), Definition 1. -/
structure EpistemicSpace {L : Type*} (C : ConsequenceSystem L) (E : Type*) where
  /-- The beliefs in a state. -/
  bel : E → Set L
  /-- The beliefs in a state are a belief set. -/
  isClosed_bel : ∀ Ψ, C.IsClosed (bel Ψ)
  /-- There is an epistemic state. -/
  nonempty : Nonempty E

namespace EpistemicSpace

variable {L E Ω : Type*} {S : SatisfactionSystem Ω L}
  (𝔼 : EpistemicSpace S.toConsequenceSystem E) {Ψ Φ : E} {φ : L}

/-- The models of an epistemic state are the models of its beliefs, written `⟦Ψ⟧`. -/
def models (Ψ : E) : Set Ω := S.models (𝔼.bel Ψ)

variable {𝔼}

/-- A formula is believed in `Ψ` iff all models of `Ψ` satisfy it. -/
theorem mem_bel_iff : φ ∈ 𝔼.bel Ψ ↔ 𝔼.models Ψ ⊆ S.models {φ} := by
  -- The beliefs are closed under consequence, and consequences hold in all models.
  rw [← mem_iff_of_isClosed (𝔼.isClosed_bel Ψ), mem_toConsequenceSystem_iff]
  exact forall₂_congr fun _ _ ↦ mem_models_singleton.symm

/-- One state has fewer beliefs than another iff it has more models. The states may come from
different changes, so this translates inclusions between their results. -/
theorem bel_subset_iff : 𝔼.bel Ψ ⊆ 𝔼.bel Φ ↔ 𝔼.models Φ ⊆ 𝔼.models Ψ :=
  -- Beliefs form theories.
  subset_iff_models_subset (𝔼.isClosed_bel Φ)

/-- Two states have the same beliefs iff they have the same models. -/
theorem bel_eq_iff : 𝔼.bel Ψ = 𝔼.bel Φ ↔ 𝔼.models Ψ = 𝔼.models Φ :=
  -- Beliefs form theories.
  eq_iff_models_eq (𝔼.isClosed_bel Ψ) (𝔼.isClosed_bel Φ)

/-- The models of the expansion of the beliefs in `Ψ` by `φ` are the models of `Ψ` that satisfy
`φ`. -/
theorem models_expansion :
    S.models (S.toConsequenceSystem (insert φ (𝔼.bel Ψ))) = 𝔼.models Ψ ∩ S.models {φ} := by
  -- Consequences do not change the models.
  rw [models_toConsequenceSystem, models_insert, Set.inter_comm]
  rfl

end EpistemicSpace

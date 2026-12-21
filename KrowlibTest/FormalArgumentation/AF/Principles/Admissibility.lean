/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Admissible
public import Krowlib.FormalArgumentation.AF.Principles.Admissibility

/-!
# Sanity checks for the conflict-freeness, defence and admissibility principles

Conflict-freeness and defence are independent: neither implies the other, so neither implies
admissibility. This also shows that the principles are not trivially satisfied.

## Main definitions

* `AF.Examples.conflictFree`, `AF.Examples.selfDefending`: two semantics used as counterexamples.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The semantics of conflict-free sets. -/
def conflictFree {U : Type*} : Semantics U where
  extensions F := {E | F.IsConflictFree E}
  subset_args _ _ hcf := hcf.subset_args

/-- The semantics of sets of arguments that defend all their members. -/
def selfDefending {U : Type*} : Semantics U where
  extensions F := {E | E ⊆ F.args ∧ ∀ a ∈ E, F.Defends E a}
  subset_args _ _ h := h.1

/-- Conflict-free sets satisfy conflict-freeness but not defence: in `0 → 1 → 2`, `{1}` does not
defend itself against `0`. -/
theorem conflictFree_conflictFreeness_not_defence :
    (conflictFree : Semantics (Fin 3)).ConflictFreeness ∧
      ¬(conflictFree : Semantics (Fin 3)).Defence := by
  refine ⟨fun _ _ hcf ↦ hcf, fun h ↦ ?_⟩
  have hcf : chain.IsConflictFree {1} := ⟨by simp, by simp⟩
  exact chain_not_isAdmissible_one ⟨hcf, h chain {1} hcf⟩

/-- Self-defending sets satisfy defence but not conflict-freeness: in `0 ⇄ 1`, `{0, 1}` defends both
its members. -/
theorem selfDefending_defence_not_conflictFreeness :
    (selfDefending : Semantics (Fin 2)).Defence ∧
      ¬(selfDefending : Semantics (Fin 2)).ConflictFreeness := by
  refine ⟨fun _ _ h ↦ h.2, fun h ↦ twoCycle_not_isConflictFree_univ (h twoCycle univ ?_)⟩
  refine ⟨subset_rfl, fun a _ b hba ↦ ?_⟩
  rw [twoCycle_attacks_iff] at hba
  exact ⟨a, mem_univ a, (twoCycle_attacks_iff a b).2 hba.symm⟩

end AF.Examples

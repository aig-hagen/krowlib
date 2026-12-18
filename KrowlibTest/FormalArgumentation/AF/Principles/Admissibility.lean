/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Admissible
public import Krowlib.FormalArgumentation.AF.Principles.Admissibility

/-!
# Sanity checks for the conflict-freeness, defence and admissibility principles

Conflict-freeness and defence are independent: neither implies the other, so neither implies
admissibility. This also shows that the principles are not trivially satisfied.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The semantics of conflict-free sets satisfies conflict-freeness but not defence: in
`0 → 1 → 2`, `{1}` does not defend itself against `0`. -/
theorem conflictFree_conflictFreeness_not_defence :
    Semantics.ConflictFreeness (fun F : AF (Fin 3) ↦ {E | F.IsConflictFree E}) ∧
      ¬Semantics.Defence (fun F : AF (Fin 3) ↦ {E | F.IsConflictFree E}) := by
  refine ⟨fun _ _ hcf ↦ hcf, fun h ↦ ?_⟩
  have hcf : chain.IsConflictFree {1} := ⟨by simp, by simp [chain_attacks_iff]⟩
  exact chain_not_isAdmissible_one ⟨hcf, h chain {1} hcf⟩

/-- The semantics of self-defending sets satisfies defence but not conflict-freeness: in `0 ⇄ 1`,
`{0, 1}` defends both its members. -/
theorem selfDefending_defence_not_conflictFreeness :
    Semantics.Defence (fun F : AF (Fin 2) ↦ {E | ∀ a ∈ E, F.Defends E a}) ∧
      ¬Semantics.ConflictFreeness (fun F : AF (Fin 2) ↦ {E | ∀ a ∈ E, F.Defends E a}) := by
  refine ⟨fun _ _ hdef ↦ hdef, fun h ↦ twoCycle_not_isConflictFree_univ (h twoCycle univ ?_)⟩
  intro a _ b hba
  exact ⟨a, mem_univ a, by simpa [twoCycle_attacks_iff, eq_comm] using hba⟩

end AF.Examples

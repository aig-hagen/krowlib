/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Preferred
public import Krowlib.FormalArgumentation.AF.Semantics.Stable
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for stable extensions

## Main definitions

* `AF.Examples.selfLoop`: a single self-attacking argument `0 → 0`, Dung's counterexample in the
  proof of Lemma 15.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- A single self-attacking argument `0 → 0`. -/
def selfLoop : AF (Fin 1) where
  args := univ
  att := {(0, 0)}
  att_subset := by simp

/-- In the self-loop, the only argument attacks itself. -/
theorem selfLoop_attacks (a b : Fin 1) : selfLoop.Attacks a b := by
  fin_cases a; fin_cases b; simp [selfLoop, attacks_iff]

/-- In `0 → 1 → 2`, `{0, 2}` is stable: it attacks the only other argument `1`. -/
theorem chain_isStable_zero_two : chain.IsStable {0, 2} := by
  refine ⟨chain_isAdmissible_zero_two.isConflictFree, fun a _ ha ↦ ?_⟩
  fin_cases a
  · simp at ha
  · exact ⟨0, by simp, by simp [chain_attacks_iff]⟩
  · simp at ha

/-- For a single self-attacking argument, `∅` is preferred but not stable, so not every preferred
extension is stable. Dung (1995), Lemma 15, second half. -/
theorem selfLoop_isPreferred_empty_not_isStable :
    selfLoop.IsPreferred ∅ ∧ ¬selfLoop.IsStable ∅ := by
  refine ⟨⟨isAdmissible_empty, fun T hT _ x hx ↦ ?_⟩, fun hst ↦ ?_⟩
  · -- No admissible set contains the self-attacker.
    exact absurd (selfLoop_attacks x x) (hT.isConflictFree.not_attacks x hx x hx)
  · -- `∅` attacks nothing, so it does not attack the argument outside it.
    simpa using hst.mem_attacked 0 (mem_univ 0) (notMem_empty 0)

/-- In `0 → 1 → 2`, `{0}` is admissible but not stable: it does not attack `2`. -/
theorem chain_not_isStable_zero : ¬chain.IsStable {0} := by
  intro hst
  obtain ⟨b, rfl, hb2⟩ := hst.mem_attacked 2 (by simp) (by simp)
  simp [chain_attacks_iff] at hb2

/-- A single self-attacking argument has no stable extension at all. -/
theorem selfLoop_not_isStable (E : Set (Fin 1)) : ¬selfLoop.IsStable E := by
  intro hst
  by_cases h0 : (0 : Fin 1) ∈ E
  · exact hst.isConflictFree.not_attacks 0 h0 0 h0 (selfLoop_attacks 0 0)
  · obtain ⟨b, hb, -⟩ := hst.mem_attacked 0 (mem_univ 0) h0
    exact h0 (by fin_cases b; exact hb)

/-- In `lone`, `{0}` is stable. It does not attack the non-argument `1`, and stability only asks
for attacks on *arguments*; a definition without that guard would reject `{0}`. -/
theorem lone_isStable_zero : lone.IsStable {0} :=
  ⟨⟨subset_rfl, by simp [lone, attacks_iff]⟩, fun _ ha haE ↦ absurd ha haE⟩

end AF.Examples

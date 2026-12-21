/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel, Jonas Klein
-/
module

public import KrowlibTest.FormalArgumentation.AF.Stable
public import Krowlib.FormalArgumentation.AF.Semantics.SemiStable
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for semi-stable extensions

The two examples from Caminada (2006), with the arguments `A, B, C, …` numbered `0, 1, 2, …`.

## Main definitions

* `AF.Examples.caminada1`: Caminada (2006), Example 1, with a semi-stable extension that is not
  stable.
* `AF.Examples.caminada2`: Caminada (2006), Example 2, with a preferred extension that is not
  semi-stable.

## References

* M. Caminada, *Semi-stable semantics*, COMMA 2006.
-/

@[expose] public section

namespace AF.Examples

open Set

/-! ### Example 1: semi-stable but not stable -/

/-- `A = 0, B = 1, C = 2, D = 3` with attacks `A → A`, `A → C`, `B → C`, `C → D`.
Caminada (2006), Example 1. -/
def caminada1 : AF (Fin 4) where
  args := univ
  att := {(0, 0), (0, 2), (1, 2), (2, 3)}
  att_subset := by simp

/-- Every element of `Fin 4` is an argument of `caminada1`. -/
@[simp] theorem caminada1_args : caminada1.args = univ := rfl

/-- The attacks of `caminada1` are `A → A`, `A → C`, `B → C` and `C → D`. -/
theorem caminada1_attacks_iff (a b : Fin 4) :
    caminada1.Attacks a b ↔
      (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) := by
  simp [caminada1, attacks_iff]

/-- `{B, D}` is complete: `B` is unattacked and defends `D` against `C`. -/
theorem caminada1_isComplete_one_three : caminada1.IsComplete {1, 3} := by
  have hcf : caminada1.IsConflictFree {1, 3} := by
    refine ⟨subset_univ _, fun a ha b hb ↦ ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [caminada1_attacks_iff]
  rw [hcf.isComplete_iff]
  ext x
  fin_cases x <;> simp [Defends, caminada1_attacks_iff]

/-- The range of `{B, D}` is `{B, C, D}`. -/
theorem caminada1_range_one_three : ({1, 3} : Set (Fin 4))⊕_caminada1 = {1, 2, 3} := by
  ext x
  fin_cases x <;> simp [caminada1_attacks_iff]

/-- `{B, D}` is semi-stable. Caminada (2006), Example 1. -/
theorem caminada1_isSemiStable_one_three : caminada1.IsSemiStable {1, 3} := by
  refine ⟨caminada1_isComplete_one_three, fun E' hco' _ a ha ↦ ?_⟩
  have hcf := hco'.isAdmissible.isConflictFree
  -- The self-attacking `A` is in the range of no conflict-free set: only `A` attacks `A`.
  have h0 : (0 : Fin 4) ∉ E'⊕_caminada1 := by
    rintro (h0 | ⟨b, hb, hb0⟩)
    · exact hcf.not_attacks 0 h0 0 h0 (by simp [caminada1_attacks_iff])
    · obtain rfl : b = 0 := by simpa [caminada1_attacks_iff] using hb0
      exact hcf.not_attacks 0 hb 0 hb hb0
  -- Every other argument is in the range `{B, C, D}` of `{B, D}`.
  rw [caminada1_range_one_three]
  fin_cases a
  · exact absurd ha h0
  all_goals simp

/-- `{B, D}` is not stable: it does not attack `A`. Caminada (2006), Example 1. -/
theorem caminada1_not_isStable_one_three : ¬caminada1.IsStable {1, 3} := by
  intro hst
  obtain ⟨b, hb, hb0⟩ := hst.mem_attacked 0 (mem_univ 0) (by simp)
  simp only [mem_insert_iff, mem_singleton_iff] at hb
  rcases hb with rfl | rfl <;> simp [caminada1_attacks_iff] at hb0

/-! ### Example 2: preferred but not semi-stable -/

/-- `A = 0, B = 1, C = 2, D = 3, E = 4` with attacks `A ⇄ B`, `B → C` and the odd cycle
`C → D → E → C`. Caminada (2006), Example 2. -/
def caminada2 : AF (Fin 5) where
  args := univ
  att := {(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 2)}
  att_subset := by simp

/-- Every element of `Fin 5` is an argument of `caminada2`. -/
@[simp] theorem caminada2_args : caminada2.args = univ := rfl

/-- The attacks of `caminada2` are `A ⇄ B`, `B → C`, `C → D`, `D → E` and `E → C`. -/
theorem caminada2_attacks_iff (a b : Fin 5) :
    caminada2.Attacks a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
        (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 2) := by
  simp [caminada2, attacks_iff]

/-- `{B, D}` is stable: `B` attacks `A` and `C`, and `D` attacks `E`. -/
theorem caminada2_isStable_one_three : caminada2.IsStable {1, 3} := by
  refine ⟨⟨subset_univ _, fun a ha b hb ↦ ?_⟩, fun a _ ha ↦ ?_⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [caminada2_attacks_iff]
  · fin_cases a <;> simp [caminada2_attacks_iff] at ha ⊢

/-- `{B, D}` is semi-stable, by Theorem 1. Caminada (2006), Example 2. -/
theorem caminada2_isSemiStable_one_three : caminada2.IsSemiStable {1, 3} :=
  caminada2_isStable_one_three.isSemiStable

/-- `{A}` is preferred. Caminada (2006), Example 2. -/
theorem caminada2_isPreferred_zero : caminada2.IsPreferred {0} := by
  have hadm : caminada2.IsAdmissible {0} := by
    refine ⟨⟨subset_univ _, by simp [caminada2_attacks_iff]⟩, fun a ha b hba ↦ ?_⟩
    rw [mem_singleton_iff] at ha
    subst ha
    obtain rfl : b = 1 := by simpa [caminada2_attacks_iff] using hba
    exact ⟨0, rfl, by simp [caminada2_attacks_iff]⟩
  refine ⟨hadm, fun T hT h0T x hx ↦ ?_⟩
  have h0 : (0 : Fin 5) ∈ T := h0T rfl
  -- Two members of `T` never attack each other.
  have hcf : ∀ a ∈ T, ∀ b ∈ T, ¬caminada2.Attacks a b := hT.isConflictFree.not_attacks
  -- Every other argument `x` is either attacked by `A`, or its defense forces a conflict in `T`.
  fin_cases x
  · rfl
  · exact absurd (by simp [caminada2_attacks_iff]) (hcf 0 h0 1 hx)
  · -- `C` must be defended against `E`, only by `D`, which `C` attacks.
    obtain ⟨c, hc, hc4⟩ := hT.defends 2 hx 4 (by simp [caminada2_attacks_iff])
    obtain rfl : c = 3 := by simpa [caminada2_attacks_iff] using hc4
    exact absurd (by simp [caminada2_attacks_iff]) (hcf 2 hx 3 hc)
  · -- `D` must be defended against `C`, by `B` (attacked by `A`) or by `E` (attacked by `D`).
    obtain ⟨c, hc, hc2⟩ := hT.defends 3 hx 2 (by simp [caminada2_attacks_iff])
    rcases (by simpa [caminada2_attacks_iff] using hc2 : c = 1 ∨ c = 4) with rfl | rfl
    · exact absurd (by simp [caminada2_attacks_iff]) (hcf 0 h0 1 hc)
    · exact absurd (by simp [caminada2_attacks_iff]) (hcf 3 hx 4 hc)
  · -- `E` must be defended against `D`, only by `C`, which `E` attacks.
    obtain ⟨c, hc, hc3⟩ := hT.defends 4 hx 3 (by simp [caminada2_attacks_iff])
    obtain rfl : c = 2 := by simpa [caminada2_attacks_iff] using hc3
    exact absurd (by simp [caminada2_attacks_iff]) (hcf 4 hx 2 hc)

/-- `{A}` is not semi-stable: its range `{A, B}` is strictly contained in the range of `{B, D}`,
which is all arguments. Caminada (2006), Example 2. -/
theorem caminada2_not_isSemiStable_zero : ¬caminada2.IsSemiStable {0} := by
  intro hss
  have h := hss.2 caminada2_isStable_one_three.isComplete
    (by rw [caminada2_isStable_one_three.range_eq_args]; exact subset_univ _)
  rw [caminada2_isStable_one_three.range_eq_args] at h
  have h3 := h (mem_univ 3)
  simp [caminada2_attacks_iff] at h3

/-- Not every preferred extension is semi-stable, so the converse of Caminada (2006), Theorem 2,
does not hold. Caminada (2006), Example 2. -/
theorem caminada2_isPreferred_zero_not_isSemiStable :
    caminada2.IsPreferred {0} ∧ ¬caminada2.IsSemiStable {0} :=
  ⟨caminada2_isPreferred_zero, caminada2_not_isSemiStable_zero⟩

/-- Not every semi-stable extension is stable, so the converse of Caminada (2006), Theorem 1,
does not hold. Caminada (2006), Example 1. -/
theorem caminada1_isSemiStable_one_three_not_isStable :
    caminada1.IsSemiStable {1, 3} ∧ ¬caminada1.IsStable {1, 3} :=
  ⟨caminada1_isSemiStable_one_three, caminada1_not_isStable_one_three⟩

end AF.Examples

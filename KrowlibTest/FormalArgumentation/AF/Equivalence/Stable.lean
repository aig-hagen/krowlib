/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Equivalence.Stable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for strong equivalence under stable semantics

## Main results

* For finite frameworks over an infinite universe, the characterization by s-kernels holds without
  a further assumption on fresh arguments.
* Removing the attack `0 → 1` from `0 → 0, 0 → 1` gives a different, strongly equivalent framework.
* `AF.Examples.equivalent_not_stronglyEquivalent_stable`: equivalence does not imply strong
  equivalence.
* `AF.Examples.stronglyEquivalent_stable_stableKernel_ne`: without a fresh argument, strongly
  equivalent frameworks may have different s-kernels.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
-/

@[expose] public section

namespace AF.Examples

open Set

/-- For finite frameworks over an infinite universe, having the same s-kernel is the same as strong
equivalence under stable semantics. These are the assumptions of Oikarinen, Woltran (2011),
Theorem 1, except that the framework `H` in strong equivalence may be infinite here. -/
example {U : Type*} [Infinite U] {F G : AF U} (hF : F.args.Finite) (hG : G.args.Finite) :
    F.stableKernel = G.stableKernel ↔ F.StronglyEquivalent Semantics.stable G := by
  -- Some element of `U` is outside the finite set of all arguments of `F` and `G`.
  obtain ⟨c, hc⟩ := (hF.union hG).exists_notMem
  exact stableKernel_eq_iff_stronglyEquivalent ⟨c, not_or.1 hc⟩

/-- The framework `0 → 0, 0 → 1` in which the self-attacking `0` also attacks `1`.
Oikarinen, Woltran (2011), Example 9, with the arguments `a, b` numbered `0, 1`. -/
def loopAttack : AF ℕ where
  args := {0, 1}
  att := {(0, 0), (0, 1)}
  att_subset := by simp [insert_subset_iff]

/-- The framework `0 → 0` with the further argument `1`.
Oikarinen, Woltran (2011), Example 9 (`F^sκ`). -/
def loopAlone : AF ℕ where
  args := {0, 1}
  att := {(0, 0)}
  att_subset := by simp

/-- The s-kernel of `0 → 0, 0 → 1` is `0 → 0`. Oikarinen, Woltran (2011), Example 9. -/
theorem loopAttack_stableKernel : loopAttack.stableKernel = loopAlone := by
  ext p
  · -- Both frameworks have the arguments `0` and `1`.
    rfl
  · -- `(0, 1)` is removed because `0` attacks itself; `(0, 0)` is kept.
    obtain ⟨a, b⟩ := p
    simp only [stableKernel, loopAttack, loopAlone, mem_sdiff, mem_insert_iff, mem_singleton_iff,
      Prod.mk.injEq, mem_ofPred_eq]
    grind

/-- `0 → 0, 0 → 1` and `0 → 0` are strongly equivalent under stable semantics, although they are
different frameworks. -/
example : loopAttack.StronglyEquivalent Semantics.stable loopAlone := by
  refine stronglyEquivalent_stable_of_stableKernel_eq ?_
  rw [loopAttack_stableKernel]
  -- The s-kernel of `0 → 0` is `0 → 0` itself.
  ext p
  · rfl
  · obtain ⟨a, b⟩ := p
    simp only [stableKernel, loopAlone, mem_sdiff, mem_singleton_iff, Prod.mk.injEq, mem_ofPred_eq]
    grind

/-- The framework over `{0, 1}` whose only argument `0` attacks itself. -/
def onlyLoop : AF (Fin 2) where
  args := {0}
  att := {(0, 0)}
  att_subset := by simp

/-- The framework over `{0, 1}` with the arguments `0` and `1`, in which only `0` attacks itself. -/
def loopAndFree : AF (Fin 2) where
  args := univ
  att := {(0, 0)}
  att_subset := by simp

/-- If `0` attacks itself and nothing else attacks `0`, there is no stable extension. -/
theorem not_isStable_of_loop {F : AF (Fin 2)} (h0 : F.Attacks 0 0) (h1 : ¬F.Attacks 1 0)
    (E : Set (Fin 2)) : ¬F.IsStable E := by
  intro hst
  -- `0` is not in `E`, since it attacks itself.
  have h0E : 0 ∉ E := fun h ↦ hst.isConflictFree.not_attacks 0 h 0 h h0
  -- So `E` attacks `0`, but neither `0` nor `1` can be the attacker.
  obtain ⟨b, hb, hb0⟩ := hst.mem_attacked 0 (F.att_subset h0).1 h0E
  fin_cases b
  · exact h0E hb
  · exact h1 hb0

/-- The fresh argument in `AF.stableKernel_eq_iff_stronglyEquivalent` is needed: over the universe
`{0, 1}`, `onlyLoop` and `loopAndFree` are strongly equivalent under stable semantics, but their
s-kernels differ, since they do not have the same arguments. -/
theorem stronglyEquivalent_stable_stableKernel_ne :
    onlyLoop.StronglyEquivalent Semantics.stable loopAndFree ∧
      onlyLoop.stableKernel ≠ loopAndFree.stableKernel := by
  constructor
  · intro H
    by_cases h1 : 1 ∈ H.args
    · -- If `1` is an argument of `H`, the two unions are the same framework.
      have hsup : onlyLoop ⊔ H = loopAndFree ⊔ H := by
        ext p
        · fin_cases p <;> simp [onlyLoop, loopAndFree, h1]
        · rfl
      rw [hsup]
    · -- Otherwise `1` does not attack `0`, so neither union has a stable extension.
      have h10 : ¬H.Attacks 1 0 := fun h ↦ h1 (H.att_subset h).1
      ext E
      exact iff_of_false
        (not_isStable_of_loop (by simp [onlyLoop, attacks_iff])
          (by simpa [onlyLoop, attacks_iff] using h10) E)
        (not_isStable_of_loop (by simp [loopAndFree, attacks_iff])
          (by simpa [loopAndFree, attacks_iff] using h10) E)
  · -- `1` is an argument of `loopAndFree` only.
    intro h
    have h1 : (1 : Fin 2) ∈ onlyLoop.stableKernel.args := by rw [h]; exact mem_univ 1
    simp [onlyLoop] at h1

/-- Equivalence does not imply strong equivalence: neither `0 → 0` nor the same framework with a
further self-attacking argument `1` has a stable extension, but they can be told apart by adding
attacks from a new argument. Compare Oikarinen, Woltran (2011), Example 8. -/
theorem equivalent_not_stronglyEquivalent_stable :
    ∃ F G : AF ℕ, F.Equivalent Semantics.stable G ∧ ¬F.StronglyEquivalent Semantics.stable G := by
  let F : AF ℕ := ⟨{0}, {(0, 0)}, by simp⟩
  let G : AF ℕ := ⟨{0, 1}, {(0, 0), (1, 1)}, by simp [insert_subset_iff]⟩
  refine ⟨F, G, ?_, fun h ↦ ?_⟩
  · ext E
    -- In both frameworks `0` attacks itself and has no other attacker.
    refine iff_of_false (fun hst ↦ ?_) (fun hst ↦ ?_)
    · have h0E : 0 ∉ E := fun h ↦ hst.isConflictFree.not_attacks 0 h 0 h rfl
      obtain ⟨b, hb, hb0⟩ := hst.mem_attacked 0 rfl h0E
      obtain rfl : b = 0 := congrArg Prod.fst hb0
      exact h0E hb
    · have h0E : 0 ∉ E := fun h ↦ hst.isConflictFree.not_attacks 0 h 0 h (Or.inl rfl)
      obtain ⟨b, hb, hb0⟩ := hst.mem_attacked 0 (Or.inl rfl) h0E
      obtain rfl : b = 0 := by simpa [G, attacks_iff] using hb0
      exact h0E hb
  · -- Strongly equivalent frameworks have the same s-kernel, but `1` is an argument of `G` only.
    have hker := (stableKernel_eq_iff_stronglyEquivalent ⟨2, by simp [F], by simp [G]⟩).2 h
    have h1 : (1 : ℕ) ∈ F.stableKernel.args := by rw [hker]; simp [G]
    simp [F] at h1

end AF.Examples

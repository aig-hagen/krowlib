/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Equivalence.Grounded
public import KrowlibTest.FormalArgumentation.AF.Equivalence.Admissible

/-!
# Sanity checks for strong equivalence under grounded semantics and for strongly admissible sets

## Main results

* `AF.Examples.loopMutual_groundedKernel`: the g-kernel of `0 → 0, 0 → 1, 1 → 0` is `0 → 0, 0 → 1`.
* `0 → 0, 0 → 1, 1 → 0` and `0 → 0, 0 → 1` have the same g-kernel, so they are strongly equivalent
  under grounded semantics and for strongly admissible sets.
* `AF.Examples.attackLoop_not_stronglyEquivalent`: `0 → 1, 1 → 1` and `1 → 1` have different
  g-kernels, so they are not strongly equivalent under grounded semantics or for strongly
  admissible sets.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
* R. Baumann, T. Linsbichler, S. Woltran, *Verifiability of argumentation semantics*, COMMA 2016.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The g-kernel of `0 → 0, 0 → 1, 1 → 0` is `0 → 0, 0 → 1`. Oikarinen, Woltran (2011), Example 11
and the text after Definition 5, with the arguments `a, b` numbered `0, 1`. -/
theorem loopMutual_groundedKernel : loopMutual.groundedKernel = loopAttack := by
  ext p
  · -- Both frameworks have the arguments `0` and `1`.
    rfl
  · -- `(1, 0)` is removed because `0` attacks itself and `1`; the others are kept.
    obtain ⟨a, b⟩ := p
    simp only [groundedKernel, loopMutual, loopAttack, mem_sdiff, mem_insert_iff,
      mem_singleton_iff, Prod.mk.injEq, mem_ofPred_eq]
    grind

/-- `0 → 0, 0 → 1, 1 → 0` and `0 → 0, 0 → 1` have the same g-kernel. -/
theorem loopMutual_groundedKernel_eq :
    loopMutual.groundedKernel = loopAttack.groundedKernel := by
  rw [loopMutual_groundedKernel]
  -- The g-kernel of `0 → 0, 0 → 1` is this framework itself, since `1` does not attack itself.
  ext p
  · rfl
  · obtain ⟨a, b⟩ := p
    simp only [groundedKernel, loopAttack, mem_sdiff, mem_insert_iff, mem_singleton_iff,
      Prod.mk.injEq, mem_ofPred_eq]
    grind

/-- The two frameworks are strongly equivalent under grounded semantics. -/
example : loopMutual.StronglyEquivalent Semantics.grounded loopAttack :=
  -- They have the same g-kernel.
  stronglyEquivalent_grounded_of_groundedKernel_eq loopMutual_groundedKernel_eq

/-- The two frameworks are strongly equivalent for strongly admissible sets. -/
example : loopMutual.StronglyEquivalent Semantics.stronglyAdmissible loopAttack :=
  -- They have the same g-kernel.
  stronglyEquivalent_stronglyAdmissible_of_groundedKernel_eq loopMutual_groundedKernel_eq

/-- `0 → 1, 1 → 1` and `1 → 1`, both with the arguments `0` and `1`, are not strongly equivalent
under grounded semantics or for strongly admissible sets: the g-kernel of the first keeps `0 → 1`,
since neither `0` nor `1` attacks `0`. -/
theorem attackLoop_not_stronglyEquivalent :
    ∃ F G : AF ℕ, ¬F.StronglyEquivalent Semantics.grounded G ∧
      ¬F.StronglyEquivalent Semantics.stronglyAdmissible G := by
  let F : AF ℕ := ⟨{0, 1}, {(0, 1), (1, 1)}, by simp [insert_subset_iff]⟩
  let G : AF ℕ := ⟨{0, 1}, {(1, 1)}, by simp⟩
  -- `2` and `3` are fresh arguments.
  have hfresh : ∃ c e, c ≠ e ∧ c ∉ F.args ∧ c ∉ G.args ∧ e ∉ F.args ∧ e ∉ G.args :=
    ⟨2, 3, by simp [F, G]⟩
  -- The g-kernels differ in the attack `(0, 1)`.
  have hker : F.groundedKernel ≠ G.groundedKernel := by
    intro h
    have h01 : F.groundedKernel.Attacks 0 1 := by
      rw [groundedKernel_attacks]
      simp [F, attacks_iff]
    rw [h, groundedKernel_attacks] at h01
    simp [G, attacks_iff] at h01
  exact ⟨F, G, fun h ↦ hker ((groundedKernel_eq_iff_stronglyEquivalent_grounded hfresh).2 h),
    fun h ↦ hker ((groundedKernel_eq_iff_stronglyEquivalent_stronglyAdmissible hfresh).2 h)⟩

end AF.Examples

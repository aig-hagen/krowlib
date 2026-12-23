/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Equivalence.Strong.Relations
public import KrowlibTest.FormalArgumentation.AF.Equivalence.Strong.Grounded

/-!
# Sanity checks for the relations between strong equivalence under different semantics

Oikarinen, Woltran (2011), Example 14, shows that no relations hold except those of Theorem 5. Its
frameworks `F, G, H, I` are `loopMutual`, `loopAttacked`, `loopAttack` and `loopAlone`, with the
arguments `a, b` numbered `0, 1`.

## Main results

* `AF.Examples.stronglyEquivalent_not_grounded`: strong equivalence under any of the other semantics
  except complete does not imply it under grounded or complete semantics.
* `AF.Examples.stronglyEquivalent_grounded_not`: strong equivalence under grounded semantics does
  not imply it under any of the other semantics.
* `AF.Examples.stronglyEquivalent_stable_not`: strong equivalence under stable semantics does not
  imply it under admissible, preferred, ideal, semi-stable or eager semantics.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
-/

@[expose] public section

namespace AF.Examples

/-- `0 → 0, 0 → 1, 1 → 0` and `0 → 0, 1 → 0` are strongly equivalent under stable, admissible,
preferred, ideal, semi-stable and eager semantics, but not under grounded or complete semantics.
Oikarinen, Woltran (2011), Example 14 (`F` and `G`). -/
theorem stronglyEquivalent_not_grounded :
    (∀ σ ∈ ({.stable, .admissible, .preferred, .ideal, .semiStable, .eager} : Set (Semantics ℕ)),
      loopMutual.StronglyEquivalent σ loopAttacked) ∧
    ¬loopMutual.StronglyEquivalent Semantics.grounded loopAttacked ∧
    ¬loopMutual.StronglyEquivalent Semantics.complete loopAttacked := by
  -- `2` and `3` are fresh arguments.
  have hfresh : ∃ c e, c ≠ e ∧ c ∉ loopMutual.args ∧ c ∉ loopAttacked.args ∧
      e ∉ loopMutual.args ∧ e ∉ loopAttacked.args :=
    ⟨2, 3, by simp [loopMutual, loopAttacked]⟩
  -- Only the first g-kernel contains the attack `(0, 1)`, since `1` does not attack itself.
  have hgr : ¬loopMutual.StronglyEquivalent Semantics.grounded loopAttacked := by
    intro h
    have hker := (groundedKernel_eq_iff_stronglyEquivalent (.inl rfl) hfresh).2 h
    have h01 : loopMutual.groundedKernel.Attacks 0 1 := by
      rw [groundedKernel_attacks]
      simp [loopMutual, attacks_iff]
    rw [hker, groundedKernel_attacks] at h01
    simp [loopAttacked, attacks_iff] at h01
  refine ⟨?_, hgr, fun h ↦ hgr ?_⟩
  · -- The frameworks have the same a-kernel. This also implies strong equivalence under stable
    -- semantics.
    rintro σ (rfl | hσ)
    · exact stronglyEquivalent_stable_of_stableKernel_eq
        (stableKernel_eq_of_admissibleKernel_eq loopMutual_admissibleKernel_eq)
    · exact (admissibleKernel_eq_iff_stronglyEquivalent hσ).1 loopMutual_admissibleKernel_eq
  · -- Strong equivalence under complete semantics implies it under grounded semantics.
    exact ((stronglyEquivalent_complete_iff (Or.inl rfl) hfresh).1 h).2

/-- `0 → 0, 0 → 1, 1 → 0` and `0 → 0, 0 → 1` are strongly equivalent under grounded semantics, but
not under stable, admissible, preferred, ideal, semi-stable, eager or complete semantics.
Oikarinen, Woltran (2011), Example 14 (`F` and `H`). -/
theorem stronglyEquivalent_grounded_not :
    loopMutual.StronglyEquivalent Semantics.grounded loopAttack ∧
    ∀ σ ∈ ({.complete, .stable, .admissible, .preferred, .ideal, .semiStable, .eager} :
      Set (Semantics ℕ)), ¬loopMutual.StronglyEquivalent σ loopAttack := by
  -- `2` and `3` are fresh arguments.
  have hfresh : ∃ c e, c ≠ e ∧ c ∉ loopMutual.args ∧ c ∉ loopAttack.args ∧
      e ∉ loopMutual.args ∧ e ∉ loopAttack.args :=
    ⟨2, 3, by simp [loopMutual, loopAttack]⟩
  -- Only the first s-kernel contains the attack `(1, 0)`, since `1` does not attack itself.
  have hst : ¬loopMutual.StronglyEquivalent Semantics.stable loopAttack := by
    intro h
    have hker := (stableKernel_eq_iff_stronglyEquivalent ⟨2, by simp [loopMutual, loopAttack]⟩).2 h
    have h10 : loopMutual.stableKernel.Attacks 1 0 := by
      rw [stableKernel_attacks]
      simp [loopMutual, attacks_iff]
    rw [hker, stableKernel_attacks] at h10
    simp [loopAttack, attacks_iff] at h10
  refine ⟨stronglyEquivalent_of_groundedKernel_eq (.inl rfl) loopMutual_groundedKernel_eq, ?_⟩
  -- Strong equivalence under the other semantics would imply it under stable semantics.
  rintro σ (rfl | rfl | hσ) h
  · -- Complete semantics, via admissible semantics.
    exact hst (stronglyEquivalent_stable_of_admissible (Or.inl rfl)
      ((stronglyEquivalent_complete_iff (Or.inl rfl) hfresh).1 h).1)
  · exact hst h
  · exact hst (stronglyEquivalent_stable_of_admissible hσ h)

/-- `0 → 0, 0 → 1` and `0 → 0`, both with the arguments `0` and `1`, are strongly equivalent under
stable, but not under admissible, preferred, ideal, semi-stable or eager semantics.
Oikarinen, Woltran (2011), Example 14 (`H` and `I`). -/
theorem stronglyEquivalent_stable_not :
    loopAttack.StronglyEquivalent Semantics.stable loopAlone ∧
    ∀ σ ∈ ({.admissible, .preferred, .ideal, .semiStable, .eager} : Set (Semantics ℕ)),
      ¬loopAttack.StronglyEquivalent σ loopAlone := by
  refine ⟨stronglyEquivalent_stable_not_admissible.1, fun σ hσ h ↦ ?_⟩
  -- The a-kernels would be equal, so the frameworks would also be strongly equivalent under
  -- admissible semantics, which they are not.
  exact stronglyEquivalent_stable_not_admissible.2
    ((admissibleKernel_eq_iff_stronglyEquivalent (Or.inl rfl)).1
      ((admissibleKernel_eq_iff_stronglyEquivalent hσ).2 h))

/-- In self-loop free frameworks, every attack matters: `0 ⇄ 1, 1 → 2, 0 → 2` and `0 ⇄ 1, 1 → 2` are
not strongly equivalent under grounded semantics, although every argument is attacked in both, so
that both have the grounded extension `∅`. -/
example : ¬(AF({0, 1, 2}, {(0, 1), (1, 0), (1, 2), (0, 2)}) : AF ℕ).StronglyEquivalent
    Semantics.grounded AF({0, 1, 2}, {(0, 1), (1, 0), (1, 2)}) := by
  intro h
  -- Both frameworks are self-loop free, and `3` and `4` are fresh arguments, so they would be
  -- equal.
  have heq := (IsSelfLoopFree.eq_iff_stronglyEquivalent (by simp)
    (by simp [IsSelfLoopFree, attacks_iff]; grind)
    (by simp [IsSelfLoopFree, attacks_iff]; grind) ⟨3, 4, by simp⟩).2 h
  -- But only the first one contains the attack `(0, 2)`.
  have h02 := Set.ext_iff.1 (congrArg AF.att heq) (0, 2)
  simp at h02

end AF.Examples

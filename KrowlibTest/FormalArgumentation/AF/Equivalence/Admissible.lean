/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Equivalence.Admissible
public import KrowlibTest.FormalArgumentation.AF.Equivalence.Stable

/-!
# Sanity checks for strong equivalence under admissible, preferred, semi-stable, ideal and
eager semantics

## Main results

* `AF.Examples.stronglyEquivalent_stable_not_admissible`: strong equivalence under stable semantics
  does not imply strong equivalence under admissible semantics.
* Removing the attack `0 → 1` from `0 → 0, 0 → 1, 1 → 0` gives a different framework that is
  strongly equivalent under admissible, preferred, semi-stable, ideal and eager semantics.
* `AF.Examples.defends_admissibleKernel_not_defends`: a set may defend an argument outside of it in
  the a-kernel, but not in the framework itself.
* `AF.Examples.equivalent_not_stronglyEquivalent_admissible`: equivalence does not imply strong
  equivalence.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The frameworks `0 → 0, 0 → 1` and `0 → 0`, both with the arguments `0` and `1`, are strongly
equivalent under stable, but not under admissible semantics: only in the second one, `{1}` is
admissible. Oikarinen, Woltran (2011), Example 10, with the arguments `a, b` numbered `0, 1`. -/
theorem stronglyEquivalent_stable_not_admissible :
    loopAttack.StronglyEquivalent Semantics.stable loopAlone ∧
      ¬loopAttack.StronglyEquivalent Semantics.admissible loopAlone := by
  constructor
  · -- `0 → 0` is the s-kernel of `0 → 0, 0 → 1`, so the two have the same s-kernel.
    refine stronglyEquivalent_stable_of_stableKernel_eq ?_
    rw [← loopAttack_stableKernel]
    ext p
    · rfl
    · obtain ⟨a, b⟩ := p
      simp only [stableKernel, mem_sdiff, mem_ofPred_eq]
      tauto
  · intro h
    -- `{1}` is admissible in `0 → 0`, since nothing attacks `1`.
    have hadm : loopAlone.IsAdmissible {1} := by
      refine ⟨⟨by simp [loopAlone], ?_⟩, ?_⟩ <;> simp [loopAlone, attacks_iff, Defends]
    have hmem : {1} ∈ Semantics.admissible loopAttack := h.equivalent ▸ hadm
    -- In `0 → 0, 0 → 1`, `1` would have to attack its attacker `0`, which it does not.
    obtain ⟨b, rfl, hb⟩ := hmem.defends 1 rfl 0 (Or.inr rfl)
    simp [loopAttack, attacks_iff] at hb

/-- The framework `0 → 0, 0 → 1, 1 → 0`, in which `1` defends itself against the self-attacking `0`.
Oikarinen, Woltran (2011), Example 10 (`G`), with the arguments `a, b` numbered `0, 1`. -/
def loopMutual : AF ℕ where
  args := {0, 1}
  att := {(0, 0), (0, 1), (1, 0)}
  att_subset := by simp [insert_subset_iff]

/-- The framework `0 → 0, 1 → 0`. Oikarinen, Woltran (2011), Example 10 (`G^aκ`). -/
def loopAttacked : AF ℕ where
  args := {0, 1}
  att := {(0, 0), (1, 0)}
  att_subset := by simp [insert_subset_iff]

/-- The a-kernel of `0 → 0, 0 → 1, 1 → 0` is `0 → 0, 1 → 0`.
Oikarinen, Woltran (2011), Example 10. -/
theorem loopMutual_admissibleKernel : loopMutual.admissibleKernel = loopAttacked := by
  ext p
  · -- Both frameworks have the arguments `0` and `1`.
    rfl
  · -- `(0, 1)` is removed because `0` attacks itself and `1` attacks `0`; the others are kept.
    obtain ⟨a, b⟩ := p
    simp only [admissibleKernel, loopMutual, loopAttacked, mem_sdiff, mem_insert_iff,
      mem_singleton_iff, Prod.mk.injEq, mem_ofPred_eq]
    grind

/-- `0 → 0, 0 → 1, 1 → 0` and `0 → 0, 1 → 0` have the same a-kernel. -/
theorem loopMutual_admissibleKernel_eq :
    loopMutual.admissibleKernel = loopAttacked.admissibleKernel := by
  rw [loopMutual_admissibleKernel]
  -- The a-kernel of `0 → 0, 1 → 0` is this framework itself.
  ext p
  · rfl
  · obtain ⟨a, b⟩ := p
    simp only [admissibleKernel, loopAttacked, mem_sdiff, mem_insert_iff, mem_singleton_iff,
      Prod.mk.injEq, mem_ofPred_eq]
    grind

/-- The two frameworks are strongly equivalent under admissible semantics. -/
example : loopMutual.StronglyEquivalent Semantics.admissible loopAttacked :=
  -- They have the same a-kernel.
  admissibleKernel_eq_iff_stronglyEquivalent_admissible.1 loopMutual_admissibleKernel_eq

/-- The two frameworks are strongly equivalent under semi-stable semantics. -/
example : loopMutual.StronglyEquivalent Semantics.semiStable loopAttacked :=
  -- They have the same a-kernel.
  admissibleKernel_eq_iff_stronglyEquivalent_semiStable.1 loopMutual_admissibleKernel_eq

/-- The two frameworks are strongly equivalent under preferred semantics. -/
example : loopMutual.StronglyEquivalent Semantics.preferred loopAttacked :=
  -- They have the same a-kernel.
  admissibleKernel_eq_iff_stronglyEquivalent_preferred.1 loopMutual_admissibleKernel_eq

/-- The two frameworks are strongly equivalent under ideal semantics. -/
example : loopMutual.StronglyEquivalent Semantics.ideal loopAttacked :=
  -- They have the same a-kernel.
  admissibleKernel_eq_iff_stronglyEquivalent_ideal.1 loopMutual_admissibleKernel_eq

/-- The two frameworks are strongly equivalent under eager semantics. -/
example : loopMutual.StronglyEquivalent Semantics.eager loopAttacked :=
  -- They have the same a-kernel.
  admissibleKernel_eq_iff_stronglyEquivalent_eager.1 loopMutual_admissibleKernel_eq

/-- The assumption `b ∈ S` in `AF.IsConflictFree.defends_admissibleKernel_iff` is needed: the
conflict-free set `∅` defends `1` in the a-kernel of `0 → 0, 0 → 1, 1 → 0`, but not in the framework
itself. The proof of Oikarinen, Woltran (2011), Lemma 4, claims the equivalence without it. -/
theorem defends_admissibleKernel_not_defends :
    loopMutual.admissibleKernel.Defends ∅ 1 ∧ ¬loopMutual.Defends ∅ 1 := by
  constructor
  · -- In the a-kernel, nothing attacks `1`.
    rw [loopMutual_admissibleKernel]
    simp [Defends, loopAttacked, attacks_iff]
  · -- In the framework itself `0` attacks `1`, and `∅` attacks nothing.
    intro h
    obtain ⟨b, hb, -⟩ := h 0 (Or.inr (Or.inl rfl))
    exact hb

/-- Equivalence does not imply strong equivalence: `0 → 0` and the same framework with a further
self-attacking argument `1` both have `∅` as their only admissible set, but different a-kernels.
Compare Oikarinen, Woltran (2011), Example 8. -/
theorem equivalent_not_stronglyEquivalent_admissible :
    ∃ F G : AF ℕ, F.Equivalent Semantics.admissible G ∧
      ¬F.StronglyEquivalent Semantics.admissible G := by
  let F : AF ℕ := ⟨{0}, {(0, 0)}, by simp⟩
  let G : AF ℕ := ⟨{0, 1}, {(0, 0), (1, 1)}, by simp [insert_subset_iff]⟩
  -- If all arguments attack themselves, then only `∅` is admissible.
  have hempty {K : AF ℕ} (hself : ∀ a ∈ K.args, K.Attacks a a) (E : Set ℕ) :
      K.IsAdmissible E ↔ E = ∅ := by
    refine ⟨fun hadm ↦ eq_empty_of_forall_notMem fun a ha ↦ ?_, ?_⟩
    · exact hadm.isConflictFree.not_attacks a ha a ha
        (hself a (hadm.isConflictFree.subset_args ha))
    · rintro rfl
      exact isAdmissible_empty
  refine ⟨F, G, ?_, fun h ↦ ?_⟩
  · -- This applies to both frameworks.
    ext E
    rw [Semantics.mem_admissible, Semantics.mem_admissible, hempty (by simp [F, attacks_iff]),
      hempty (by simp [G, attacks_iff])]
  · -- Strongly equivalent frameworks have the same a-kernel, but `1` is an argument of `G` only.
    have hker := admissibleKernel_eq_iff_stronglyEquivalent_admissible.2 h
    have h1 : (1 : ℕ) ∈ F.admissibleKernel.args := by rw [hker]; simp [G]
    simp [F] at h1

end AF.Examples

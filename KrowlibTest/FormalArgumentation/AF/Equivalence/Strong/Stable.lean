/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Equivalence.Strong.Stable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for strong equivalence under stable and stage semantics

## Main results

* For finite frameworks over an infinite universe, the characterization by s-kernels holds without
  a further assumption on fresh arguments.
* Removing the attack `0 → 1` from `0 → 0, 0 → 1` gives a different, strongly equivalent framework.
* `AF.Examples.equivalent_not_stronglyEquivalent_stable`: equivalence does not imply strong
  equivalence.
* `AF.Examples.stronglyEquivalent_stable_stableKernel_ne`: without a fresh argument, strongly
  equivalent frameworks may have different s-kernels.
  Baumann, Spanring (2017), Example 3.
* `AF.Examples.stronglyEquivalent_stage_stableKernel_ne`: the same for stage semantics.
  Gaggl, Woltran (2011), Example 4.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
* S. A. Gaggl, S. Woltran, *Strong equivalence for argumentation semantics based on conflict-free
  sets*, ECSQARU 2011.
* R. Baumann, C. Spanring, *A study of unrestricted abstract argumentation frameworks*, IJCAI 2017.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- For finite frameworks over an infinite universe there is always a fresh argument, so having the
same s-kernel is the same as strong equivalence under stable semantics without a further assumption.
This is the setting of Oikarinen, Woltran (2011), Theorem 1.

Note: the framework `H` in strong equivalence may be infinite here. -/
example {U : Type*} [Infinite U] {F G : AF U} (hF : F.IsFinite) (hG : G.IsFinite) :
    F.stableKernel = G.stableKernel ↔ F.StronglyEquivalent Semantics.stable G := by
  -- Some element of `U` is outside the finite set of all arguments of `F` and `G`.
  obtain ⟨c, hc⟩ := (hF.union hG).exists_notMem
  exact stableKernel_eq_iff_stronglyEquivalent ⟨c, not_or.1 hc⟩

/-- The framework `0 → 0, 0 → 1` in which the self-attacking `0` also attacks `1`.
Oikarinen, Woltran (2011), Example 9, with the arguments `a, b` numbered `0, 1`. -/
def loopAttack : AF ℕ := AF({0, 1}, {(0, 0), (0, 1)})

/-- The framework `0 → 0` with the further argument `1`.
Oikarinen, Woltran (2011), Example 9 (`F^sκ`). -/
def loopAlone : AF ℕ := AF({0, 1}, {(0, 0)})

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
def onlyLoop : AF (Fin 2) := AF({0}, {(0, 0)})

/-- The framework over `{0, 1}` with the arguments `0` and `1`, in which only `0` attacks itself. -/
def loopAndFree : AF (Fin 2) := AF({0, 1}, {(0, 0)})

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
s-kernels differ, since they do not have the same arguments.
Baumann, Spanring (2017), Example 3, for the universe `{0, 1}` and `c = 1`.

Note: Baumann, Spanring (2017) assume an infinite universe, but the example also works for `{0, 1}`.
-/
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
    have h1 : (1 : Fin 2) ∈ onlyLoop.stableKernel.args := by rw [h]; simp [loopAndFree]
    simp [onlyLoop] at h1

/-- The framework `0 → 1, 1 → 1`. Gaggl, Woltran (2011), Example 4, with the arguments `a, b`
numbered `0, 1`. -/
abbrev gaggl4F : AF (Fin 2) := AF({0, 1}, {(0, 1), (1, 1)})

/-- The framework `1 → 1, 1 → 0`. Gaggl, Woltran (2011), Example 4, with the arguments `a, b`
numbered `0, 1`. -/
abbrev gaggl4G : AF (Fin 2) := AF({0, 1}, {(1, 1), (1, 0)})

/-- The fresh argument in `AF.stableKernel_eq_iff_stronglyEquivalent_stage` is needed: over the
universe `{0, 1}`, the frameworks `0 → 1, 1 → 1` and `1 → 1, 1 → 0` are strongly equivalent under
stage semantics, but their s-kernels differ.
Gaggl, Woltran (2011), Example 4, with the arguments `a, b` numbered `0, 1`.

Note: Gaggl, Woltran (2011) do not restrict the universe, but only add frameworks `H` with the
arguments `a` and `b`. Here every `H` is of this form, since there are no other arguments. -/
theorem stronglyEquivalent_stage_stableKernel_ne :
    gaggl4F.StronglyEquivalent Semantics.stage gaggl4G ∧
      gaggl4F.stableKernel ≠ gaggl4G.stableKernel := by
  constructor
  · intro H
    -- Let `K` be a framework in which `1` attacks itself. A conflict-free set does not contain `1`.
    have hsub {K : AF (Fin 2)} (h1 : K.Attacks 1 1) {T : Set (Fin 2)} (hT : K.IsConflictFree T) :
        T ⊆ {0} := by
      intro x hx
      fin_cases x
      · rfl
      · exact absurd h1 (hT.not_attacks 1 hx 1 hx)
    -- So the only stage extension of `K` is `{0}` if this set is conflict-free, and `∅` otherwise.
    have hstage {K : AF (Fin 2)} (h1 : K.Attacks 1 1) (h0 : 0 ∈ K.args) (E : Set (Fin 2)) :
        K.IsStage E ↔ (K.Attacks 0 0 ∧ E = ∅) ∨ (¬K.Attacks 0 0 ∧ E = {0}) := by
      -- Distinguish whether `0` attacks itself, and simplify the claim accordingly.
      by_cases h00 : K.Attacks 0 0 <;>
        simp only [h00, true_and, false_and, or_false, false_or, not_true_eq_false,
          not_false_eq_true]
      · -- `0` attacks itself as well, so `∅` is the only conflict-free set.
        have hempty {T : Set (Fin 2)} (hT : K.IsConflictFree T) : T = ∅ :=
          (subset_singleton_iff_eq.1 (hsub h1 hT)).resolve_right
            fun h ↦ hT.not_attacks 0 (h ▸ rfl) 0 (h ▸ rfl) h00
        refine ⟨fun hE ↦ hempty hE.isConflictFree, ?_⟩
        rintro rfl
        exact ⟨isAdmissible_empty.isConflictFree, fun T hT _ ↦ by rw [hempty hT]⟩
      · -- `{0}` is conflict-free and contains every conflict-free set.
        have hcf : K.IsConflictFree {0} :=
          ⟨singleton_subset_iff.2 h0, by rintro _ rfl _ rfl; exact h00⟩
        constructor
        · -- A stage extension is a maximal conflict-free set, hence `{0}`.
          exact fun hE ↦ hE.isNaive.eq_of_subset hcf (hsub h1 hE.isConflictFree)
        · rintro rfl
          exact ⟨hcf, fun T hT _ ↦ range_mono (hsub h1 hT)⟩
    -- In both unions `1` attacks itself, and `0` attacks itself iff it does so in `H`.
    ext E
    rw [Semantics.mem_stage, Semantics.mem_stage,
      hstage (sup_attacks.2 (Or.inl (by simp))) (Or.inl (by simp)),
      hstage (sup_attacks.2 (Or.inl (by simp))) (Or.inl (by simp))]
    simp
  · -- The attack `(0, 1)` is kept in the first s-kernel, since `0` does not attack itself.
    intro h
    have h01 : gaggl4F.stableKernel.Attacks 0 1 := by
      simp [stableKernel_attacks]
    rw [h] at h01
    simp [stableKernel_attacks] at h01

/-- Equivalence does not imply strong equivalence: neither `0 → 0` nor the same framework with a
further self-attacking argument `1` has a stable extension, but they can be told apart by adding
attacks from a new argument. Compare Oikarinen, Woltran (2011), Example 8. -/
theorem equivalent_not_stronglyEquivalent_stable :
    ∃ F G : AF ℕ, F.Equivalent Semantics.stable G ∧ ¬F.StronglyEquivalent Semantics.stable G := by
  let F : AF ℕ := AF({0}, {(0, 0)})
  let G : AF ℕ := AF({0, 1}, {(0, 0), (1, 1)})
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

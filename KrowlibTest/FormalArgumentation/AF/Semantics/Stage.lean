/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Naive
public import Krowlib.FormalArgumentation.AF.Semantics.Stage

/-!
# Sanity checks for stage extensions

## Main definitions

* `AF.Examples.noStage`: Verheij (1996), Figure 7, an infinite framework without stage extensions.

## References

* B. Verheij, *Two approaches to dialectical argumentation: admissible sets and argumentation
  stages*, NAIC 1996.
-/

@[expose] public section

namespace AF.Examples

open Set

/-! ### The odd cycle `0 → 1 → 2 → 0` -/

/-- The stage extensions of the cycle `0 → 1 → 2 → 0` are `{0}`, `{1}` and `{2}`.
Verheij (1996), Figure 5, with the arguments `α₁, α₂, α₃` numbered `0, 1, 2`. -/
theorem threeCycle_isStage_iff {E : Set (Fin 3)} :
    threeCycle.IsStage E ↔ E = {0} ∨ E = {1} ∨ E = {2} := by
  -- `E` is a finite set, and there are only finitely many of them.
  lift E to Finset (Fin 3) using E.toFinite
  norm_cast
  -- Check every finite set.
  revert E
  decide

/-- Stage extensions need not be admissible: in the cycle `0 → 1 → 2 → 0`, `{0}` is a stage
extension, but it does not defend `0` against `2`. Verheij (1996), Figure 5. -/
theorem threeCycle_isStage_zero_not_isAdmissible :
    threeCycle.IsStage {0} ∧ ¬threeCycle.IsAdmissible {0} := by
  -- Check the definitions on the finite framework.
  decide

/-! ### An infinite framework without stage extensions -/

/-- The framework over `ℕ` in which every `i` attacks all smaller `j`. Verheij (1996), Figure 7,
with the arguments `αᵢ` written as `i`. -/
def noStage : AF ℕ where
  args := univ
  att := {p | p.2 < p.1}
  att_subset := by simp

/-- `noStage` has no stage extension: the conflict-free sets are `∅` and the sets `{i}`, and the
range of `{i}` is contained in that of `{i + 1}`. Verheij (1996), Figure 7. -/
theorem noStage_not_isStage (E : Set ℕ) : ¬noStage.IsStage E := by
  intro hstg
  have hcf := hstg.isConflictFree
  -- The range of `E` has an upper bound `n`.
  obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ E⊕_noStage, x ≤ n := by
    rcases E.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · -- The range of `∅` is empty.
      exact ⟨0, by simp⟩
    · -- If `i ∈ E`, no larger `x` is in `E`, since it would attack `i`.
      have hle : ∀ x ∈ E, x ≤ i := fun x hx ↦ not_lt.1 fun h ↦ hcf.not_attacks x hx i hi h
      refine ⟨i, ?_⟩
      rintro x (hx | ⟨b, hb, hbx⟩)
      · exact hle x hx
      · -- An `x` attacked by `b ∈ E` is smaller than `b`, and `b ≤ i`.
        exact (le_of_lt hbx).trans (hle b hb)
  -- `{n + 1}` is conflict-free, and its range contains the range of `E`.
  have hcf' : noStage.IsConflictFree {n + 1} := by
    refine ⟨subset_univ _, ?_⟩
    rintro a rfl b rfl
    exact Nat.lt_irrefl (n + 1)
  have hsub : E⊕_noStage ⊆ ({n + 1} : Set ℕ)⊕_noStage :=
    fun x hx ↦ Or.inr ⟨n + 1, rfl, Nat.lt_succ_of_le (hn x hx)⟩
  -- By maximality `n + 1` is in the range of `E`, which contradicts the bound `n`.
  exact Nat.not_succ_le_self n (hn (n + 1) (hstg.2 hcf' hsub (Or.inl rfl)))

/-- `noStage` has the semi-stable extension `∅`, so a framework with a semi-stable extension need
not have a stage extension. Verheij (1996), Figure 7, shows `∅` as the only admissible set. -/
theorem noStage_isSemiStable_empty : noStage.IsSemiStable ∅ := by
  -- Semi-stable extensions are the admissible sets with maximal range (Caminada 2006,
  -- Proposition 3), so it is enough that `∅` is the only admissible set.
  rw [isSemiStable_iff_maximalFor_isAdmissible]
  refine ⟨isAdmissible_empty, fun T hT _ ↦ ?_⟩
  obtain rfl : T = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    -- `i + 1` attacks `i`, so some `c ∈ T` with `c > i + 1` attacks `i + 1`.
    obtain ⟨c, hc, hci⟩ := hT.defends i hi (i + 1) (Nat.lt_succ_self i)
    -- Then `c` also attacks `i`: a conflict inside `T`.
    exact hT.isConflictFree.not_attacks c hc i hi ((Nat.lt_succ_self i).trans hci)
  exact subset_rfl

end AF.Examples

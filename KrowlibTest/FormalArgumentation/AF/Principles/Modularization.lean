/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Principles.Reinstatement
public import Krowlib.FormalArgumentation.AF.Principles.Modularization
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for the modularization and meaningless reduct principles

Naive semantics violates modularization, and modularization does not imply meaningless reduct. The
converse of modularization needs the two sets to be disjoint.

## References

* R. Baumann, G. Brewka, M. Ulbricht, *Shedding new light on the foundations of abstract
  argumentation: Modularization and weak admissibility*, Artificial Intelligence 310 (2022).
-/

@[expose] public section

namespace AF.Examples

open Set

/-- Naive semantics does not satisfy modularization: in the cycle `0 → 1 → 2 → 0`, `{0}` is naive
and `{2}` is naive in the `{0}`-reduct, but `2` attacks `0`.
Baumann, Brewka, Ulbricht (2022), Example 6.5, with the arguments `a₁, a₂, a₃` numbered
`0, 1, 2`. -/
theorem naive_not_modularization : ¬(naive : Semantics (Fin 3)).Modularization := by
  intro h
  have h0 : Maximal threeCycle.IsConflictFree {0} := by
    refine ⟨⟨subset_univ _, by simp [threeCycle_attacks_iff]⟩, fun T hT h0T x hx ↦ ?_⟩
    have h0 : (0 : Fin 3) ∈ T := h0T rfl
    fin_cases x
    · rfl
    · exact absurd (by simp [threeCycle_attacks_iff]) (hT.not_attacks 0 h0 1 hx)
    · exact absurd (by simp [threeCycle_attacks_iff]) (hT.not_attacks 2 hx 0 h0)
  have huniv : threeCycle.args = univ := rfl
  have hargs : (threeCycle ^ ({0} : Set (Fin 3))).args = {2} := by
    ext x; fin_cases x <;> simp [threeCycle_attacks_iff, huniv]
  have h2 : Maximal (threeCycle ^ ({0} : Set (Fin 3))).IsConflictFree {2} :=
    ⟨⟨hargs.ge, by simp [threeCycle_attacks_iff]⟩, fun T hT _ ↦ hT.subset_args.trans hargs.le⟩
  exact (h threeCycle {0} h0 {2} h2).prop.not_attacks 2 (by simp) 0 (by simp)
    (by simp [threeCycle_attacks_iff])

/-- Admissible sets satisfy modularization but not meaningless reduct: `∅` is admissible in
`0 → 1 → 2`, and its reduct still has the admissible set `{0, 2}`. -/
theorem admissible_modularization_not_meaninglessReduct :
    (Semantics.admissible : Semantics (Fin 3)).Modularization ∧
      ¬(Semantics.admissible : Semantics (Fin 3)).MeaninglessReduct := by
  refine ⟨Semantics.admissible_modularization, fun h ↦ ?_⟩
  have h02 : ({0, 2} : Set (Fin 3)) ∈ Semantics.admissible (chain ^ ∅) := by
    rw [reduct_empty]
    exact chain_isAdmissible_zero_two
  rw [h chain ∅ isAdmissible_empty, mem_singleton_iff] at h02
  exact (insert_nonempty _ _).ne_empty h02

/-- `AF.IsAdmissible.of_union` needs `E` and `E'` to be disjoint: `{0, 2}` is admissible in
`0 → 1 → 2`, but not in its own reduct, which does not contain `0`. -/
theorem chain_not_isAdmissible_reduct_self :
    chain.IsAdmissible ({0, 2} ∪ {0, 2}) ∧ ¬(chain ^ {0, 2}).IsAdmissible {0, 2} := by
  refine ⟨by rw [union_self]; exact chain_isAdmissible_zero_two, fun h ↦ ?_⟩
  exact (h.isConflictFree.subset_args (mem_insert 0 {2})).2 (.inl (mem_insert 0 {2}))

end AF.Examples

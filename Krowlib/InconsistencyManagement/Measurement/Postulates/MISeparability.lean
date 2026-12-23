/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Krowlib.InconsistencyManagement.Measurement.Basic

/-!
# The MI-separability postulate

## Main definitions

* `Inconsistency.Measure.MISeparability I Con` (MI): if the minimal inconsistent subsets of a union
  are divided between its two parts, then the value is the sum of the values. Thimm (2018),
  Section 4.

## References

* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

namespace Inconsistency.Measure

variable {α : Type*} (I : Measure α) (Con : Set α → Prop)

/-- `I` satisfies MI-separability (MI): if `MI(K ∪ K') = MI(K) ∪ MI(K')` and `MI(K) ∩ MI(K') = ∅`,
then `I(K ∪ K') = I(K) + I(K')`. Thimm (2018), Section 4. -/
def MISeparability [DecidableEq α] : Prop :=
  ∀ K K', minInconsistent Con (K ∪ K') = minInconsistent Con K ∪ minInconsistent Con K' →
    minInconsistent Con K ∩ minInconsistent Con K' = ∅ → I (K ∪ K') = I K + I K'

variable {I Con}

/-- MI-separability for concrete knowledge bases: both conditions can be checked with `decide`. Used
for counterexamples. -/
theorem MISeparability.eq_add [DecidableEq α] (h : I.MISeparability Con) {K K' : Finset α}
    (hsub : ∀ M ∈ (K ∪ K').powerset, M ∈ minInconsistent Con (K ∪ K') →
      M ∈ minInconsistent Con K ∨ M ∈ minInconsistent Con K')
    (hdisj : ∀ M ∈ K.powerset, M ∈ minInconsistent Con K → M ∉ minInconsistent Con K') :
    I (K ∪ K') = I K + I K' := by
  refine h K K' (subset_antisymm (fun M hM ↦ ?_) ?_) ?_
  · -- By assumption, the minimal inconsistent subsets of the union are divided between the parts.
    exact hsub M (Finset.mem_powerset.2 (mem_minInconsistent.1 hM).prop.1) hM
  · -- The minimal inconsistent subsets of a part are always minimal inconsistent in the union.
    exact Set.union_subset (minInconsistent_mono Finset.subset_union_left)
      (minInconsistent_mono Finset.subset_union_right)
  · -- By assumption, the parts have none in common.
    exact Set.eq_empty_iff_forall_notMem.2 fun M hM ↦
      hdisj M (Finset.mem_powerset.2 (mem_minInconsistent.1 hM.1).prop.1) hM.1 hM.2

end Inconsistency.Measure

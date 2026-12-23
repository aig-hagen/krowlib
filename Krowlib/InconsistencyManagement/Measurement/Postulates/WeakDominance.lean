/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Krowlib.InconsistencyManagement.Measurement.Postulates.Monotony

/-!
# The weak dominance postulate

## Main definitions

* `Inconsistency.Measure.WeakDominance I Con Ent`: adding a consistent formula `φ` that is not in
  the knowledge base yet gives at least the value of adding a consequence of `φ`.
  Ammoura et al. (2017), Section 3.2; Besnard, Grant (2020).

## Main results

* `Inconsistency.Measure.weakDominance_iff_of_monotony`: under monotony, only consequences that are
  not in the knowledge base yet matter. This is the version of De Bona, Hunter (2017),
  Postulate 7.17.

## Implementation notes

* The postulate is called Dominance* in Besnard (2017). It differs from the postulate that Jabbour
  et al. (2017), Definition 12, call weak dominance, which restricts the consequences of `φ` by
  prime implicates.
* The entailment relation is an explicit argument `Ent`, like the consistency predicate `Con`. For
  propositional logic it is `PL.Entails`.

## References

* M. Ammoura, Y. Salhi, B. Oukacha, B. Raddaoui, *On an MCS-based inconsistency measure*,
  International Journal of Approximate Reasoning 80 (2017).
* P. Besnard, J. Grant, *Relative inconsistency measures*, Artificial Intelligence 280 (2020).
* P. Besnard, *Basic postulates for inconsistency measures*, Transactions on Large-Scale Data- and
  Knowledge-Centered Systems 34 (2017).
* G. De Bona, A. Hunter, *Localising iceberg inconsistencies*, Artificial Intelligence 246 (2017).
* S. Jabbour, Y. Ma, B. Raddaoui, L. Sais, *Quantifying conflicts in propositional logic through
  prime implicates*, International Journal of Approximate Reasoning (2017).
-/

@[expose] public section

namespace Inconsistency.Measure

variable {α : Type*} [DecidableEq α] (I : Measure α) (Con : Set α → Prop) (Ent : Set α → α → Prop)

/-- `I` satisfies weak dominance: if `φ ∉ K`, `φ` is consistent and `φ` entails `ψ`, then
`I(K ∪ {φ}) ≥ I(K ∪ {ψ})`. Ammoura et al. (2017), Section 3.2; Besnard (2017), Section 3
(Dominance*). -/
def WeakDominance : Prop :=
  ∀ K, ∀ φ ∉ K, ∀ ψ, Con {φ} → Ent {φ} ψ → I (insert ψ K) ≤ I (insert φ K)

variable {I Con Ent}

/-! ### Relations to other postulates -/

/-- Under monotony, weak dominance only needs to be checked for consequences `ψ ∉ K`.
Besnard (2017), Section 3; the right side is De Bona, Hunter (2017), Postulate 7.17. -/
theorem weakDominance_iff_of_monotony (hMO : I.Monotony) :
    I.WeakDominance Con Ent ↔
      ∀ K, ∀ φ ∉ K, ∀ ψ ∉ K, Con {φ} → Ent {φ} ψ → I (insert ψ K) ≤ I (insert φ K) := by
  refine ⟨fun h K φ hφ ψ _ ↦ h K φ hφ ψ, fun h K φ hφ ψ hcon hent ↦ ?_⟩
  by_cases hψ : ψ ∈ K
  · -- If `ψ ∈ K`, then `K ∪ {ψ} = K` is a subset of `K ∪ {φ}`.
    rw [Finset.insert_eq_of_mem hψ]
    exact hMO (Finset.subset_insert φ K)
  · -- Otherwise the right side applies.
    exact h K φ hφ ψ hψ hcon hent

end Inconsistency.Measure

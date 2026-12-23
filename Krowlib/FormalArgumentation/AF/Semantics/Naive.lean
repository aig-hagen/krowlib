/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Admissible
public import Mathlib.Order.Zorn

/-!
# Naive extensions

## Main definitions

* `AF.IsNaive F E`: `E` is a maximal conflict-free set. Gaggl, Woltran (2011), Definition 2.

## Main results

* `AF.IsConflictFree.exists_isNaive_superset`: every conflict-free set is contained in a naive
  extension.
* `AF.exists_isNaive`: every framework has a naive extension.

## References

* S. A. Gaggl, S. Woltran, *Strong equivalence for argumentation semantics based on conflict-free
  sets*, ECSQARU 2011.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {S E : Set U}

/-- `E` is a naive extension of `F`: a maximal (with respect to set inclusion) conflict-free set.
Gaggl, Woltran (2011), Definition 2. -/
def IsNaive (E : Set U) : Prop := Maximal F.IsConflictFree E

variable {F}

/-- Every naive extension is conflict-free. This is the first part of the definition, as a lemma so
that proofs can refer to it by name. -/
theorem IsNaive.isConflictFree (hna : F.IsNaive E) : F.IsConflictFree E := hna.prop

/-- For each conflict-free set `S` there is a naive extension `E` with `S ⊆ E`. This is used for
`AF.exists_isNaive`. -/
theorem IsConflictFree.exists_isNaive_superset (hcf : F.IsConflictFree S) :
    ∃ E, S ⊆ E ∧ F.IsNaive E := by
  -- The union of a chain of conflict-free sets is conflict-free.
  have hunion : ∀ C ⊆ {T | F.IsConflictFree T}, IsChain (· ⊆ ·) C → F.IsConflictFree (⋃₀ C) := by
    intro C hC hchain
    refine ⟨sUnion_subset fun T hT ↦ (hC hT).subset_args, ?_⟩
    -- Two members of the union lie in a common member of the chain, which is conflict-free.
    rintro a ⟨T, hT, haT⟩ b ⟨T', hT', hbT'⟩
    obtain ⟨R, hR, hTR, hTR'⟩ := hchain.directedOn T hT T' hT'
    exact (hC hR).not_attacks a (hTR haT) b (hTR' hbT')
  -- Zorn's lemma: every chain of conflict-free sets has a conflict-free upper bound, its union.
  obtain ⟨E, hSE, hE⟩ := zorn_subset_nonempty {T | F.IsConflictFree T}
    (fun C hC hchain _ ↦ ⟨⋃₀ C, hunion C hC hchain, fun _ ↦ subset_sUnion_of_mem⟩) S hcf
  exact ⟨E, hSE, hE⟩

/-- Every argumentation framework has at least one naive extension. -/
theorem exists_isNaive (F : AF U) : ∃ E, F.IsNaive E := by
  -- The empty set is conflict-free, so it is contained in a naive extension.
  obtain ⟨E, -, hna⟩ := isAdmissible_empty.isConflictFree.exists_isNaive_superset (F := F)
  exact ⟨E, hna⟩

end AF

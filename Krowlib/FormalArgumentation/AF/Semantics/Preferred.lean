/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Complete
public import Mathlib.Order.Zorn

/-!
# Preferred extensions

## Main definitions

* `AF.IsPreferred F E`: `E` is a ⊆-maximal admissible set. Dung (1995), Definition 7.

## Main results

* `AF.isAdmissible_sUnion`: the union of a directed family of admissible sets is admissible, so
  admissible sets form a complete partial order. Dung (1995), Theorem 11(1).
* `AF.IsAdmissible.exists_isPreferred_superset`: every admissible set extends to a preferred
  extension. Dung (1995), Theorem 11(2).
* `AF.exists_isPreferred`: every AF has a preferred extension. Dung (1995), Corollary 12.
* `AF.IsPreferred.isComplete`: every preferred extension is complete. Dung (1995),
  Theorem 25(1).

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {S E : Set U} {C : Set (Set U)}

/-- `E` is a preferred extension of `F`: a maximal (with respect to set inclusion) admissible set.
Dung (1995), Definition 7. -/
def IsPreferred (E : Set U) : Prop := Maximal F.IsAdmissible E

variable {F}

/-- Every preferred extension is admissible. -/
theorem IsPreferred.isAdmissible (hpr : F.IsPreferred E) : F.IsAdmissible E := hpr.prop

/-- The union of a directed family of admissible sets is admissible. Since the union is the least
upper bound of the family, the admissible sets form a complete partial order with respect to set
inclusion. Dung (1995), Theorem 11(1). Part (2) is `AF.IsAdmissible.exists_isPreferred_superset`.

The paper does not define "complete partial order"; we use the directed-complete reading, which
implies the versions for chains and increasing sequences. It says that the theorem follows directly
from the Fundamental Lemma, but that lemma only adds a single argument to a set, so we prove it
directly. -/
theorem isAdmissible_sUnion (hC : DirectedOn (· ⊆ ·) C) (hadm : ∀ S ∈ C, F.IsAdmissible S) :
    F.IsAdmissible (⋃₀ C) := by
  refine ⟨⟨sUnion_subset fun S hS ↦ (hadm S hS).isConflictFree.subset_args, ?_⟩, ?_⟩
  · -- Two members of the union lie in a common member of the family, which is conflict-free.
    rintro a ⟨S, hS, haS⟩ b ⟨T, hT, hbT⟩
    obtain ⟨R, hR, hSR, hTR⟩ := hC S hS T hT
    exact (hadm R hR).isConflictFree.not_attacks a (hSR haS) b (hTR hbT)
  · -- A member of the union is defended by its own member of the family, hence by the union.
    rintro a ⟨S, hS, haS⟩
    exact ((hadm S hS).defends a haS).mono (subset_sUnion_of_mem hS)

/-- For each admissible set `S` there is a preferred extension `E` with `S ⊆ E`.
Dung (1995), Theorem 11(2). -/
theorem IsAdmissible.exists_isPreferred_superset (hadm : F.IsAdmissible S) :
    ∃ E, S ⊆ E ∧ F.IsPreferred E := by
  -- Zorn's lemma: every chain of admissible sets has an admissible upper bound, its union.
  obtain ⟨E, hSE, hE⟩ := zorn_subset_nonempty {T | F.IsAdmissible T}
    (fun C hC hchain _ ↦ ⟨⋃₀ C, isAdmissible_sUnion hchain.directedOn hC,
      fun _ ↦ subset_sUnion_of_mem⟩) S hadm
  exact ⟨E, hSE, hE⟩

/-- Every argumentation framework possesses at least one preferred extension.
Dung (1995), Corollary 12. -/
theorem exists_isPreferred (F : AF U) : ∃ E, F.IsPreferred E :=
  let ⟨E, _, hpr⟩ := isAdmissible_empty.exists_isPreferred_superset (F := F)
  ⟨E, hpr⟩

/-- Each preferred extension is a complete extension. Dung (1995), Theorem 25(1). -/
theorem IsPreferred.isComplete (hpr : F.IsPreferred E) : F.IsComplete E := by
  -- `E` is admissible, so `E ⊆ Γ(E)` by Lemma 18.
  have hcf := hpr.isAdmissible.isConflictFree
  have hsub : E ⊆ Γ_{F} E := hcf.isAdmissible_iff_subset_defended.1 hpr.isAdmissible
  -- `Γ(E)` is conflict-free, and `Γ(E) ⊆ Γ(Γ(E))` by monotonicity, so it is admissible as well.
  have hadm : F.IsAdmissible (Γ_{F} E) :=
    hcf.defended.isAdmissible_iff_subset_defended.2 (defended_mono hsub)
  -- By maximality `E = Γ(E)`, so `E` is complete by Lemma 24.
  exact hcf.isComplete_iff.2 (hsub.antisymm (hpr.le_of_ge hadm hsub))

end AF

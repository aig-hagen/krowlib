/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Admissible

/-!
# Complete extensions

## Main definitions

* `AF.IsComplete F E`: `E` is admissible and contains every argument it defends.
  Dung (1995), Definition 23.

## Main results

* `AF.IsConflictFree.isComplete_iff`: a conflict-free `E` is complete iff `E = Γ(E)`.
  Dung (1995), Lemma 24.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {E : Set U}

/-- `E` is a complete extension of `F`: admissible, and every argument that `E` defends belongs
to `E`. Dung (1995), Definition 23. -/
structure IsComplete (E : Set U) : Prop where
  /-- `E` is admissible. -/
  isAdmissible : F.IsAdmissible E
  /-- Each argument which is acceptable with respect to `E` belongs to `E`. -/
  mem_of_defends : ∀ a ∈ F.args, F.Defends E a → a ∈ E

variable {F}

/-- A conflict-free set `E` is a complete extension iff `E = Γ(E)`. Dung (1995), Lemma 24.

The paper states this without proof; it follows from Lemma 18 and Definition 23. -/
theorem IsConflictFree.isComplete_iff (hcf : F.IsConflictFree E) :
    F.IsComplete E ↔ E = Γ_{F} E := by
  rw [Set.Subset.antisymm_iff, ← hcf.isAdmissible_iff_subset_defended]
  -- `Γ(E) ⊆ E` is exactly the second condition of Definition 23.
  exact ⟨fun hco ↦ ⟨hco.isAdmissible, fun a ha ↦ hco.mem_of_defends a ha.1 ha.2⟩,
    fun ⟨hadm, h⟩ ↦ ⟨hadm, fun a ha hdef ↦ h ⟨ha, hdef⟩⟩⟩

end AF

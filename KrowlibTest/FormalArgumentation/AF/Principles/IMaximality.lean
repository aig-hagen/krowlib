/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Admissible
public import Krowlib.FormalArgumentation.AF.Principles.IMaximality

/-!
# Sanity checks for the I-maximality principle

Admissible sets violate I-maximality. Complete semantics satisfies it on a universe with a single
element, so the assumption `[Nontrivial U]` in `AF.Semantics.complete_not_iMaximality` is needed.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- Admissible sets do not satisfy I-maximality: in `0 ⇄ 1`, both `∅` and `{0}` are admissible. -/
theorem admissible_not_iMaximality :
    ¬(Semantics.admissible : Semantics (Fin 2)).IMaximality := by
  intro h
  have := h twoCycle ∅ isAdmissible_empty {0} twoCycle_isAdmissible_zero (empty_subset _)
  simpa using this.symm

/-- On a universe with a single element, complete semantics satisfies I-maximality: the only
argument is either unattacked, and in every complete extension, or a self-attacker, and in none. -/
theorem complete_iMaximality_fin_one :
    (Semantics.complete : Semantics (Fin 1)).IMaximality := by
  intro F E₁ hE₁ E₂ hE₂ hsub
  refine hsub.antisymm fun x hx ↦ hE₁.mem_of_defends x
    (hE₂.isAdmissible.isConflictFree.subset_args hx) fun b hb ↦ ?_
  -- An attacker of `x` is `x` itself, but `E₂` is conflict-free.
  obtain rfl : b = x := Subsingleton.elim b x
  exact absurd hb (hE₂.isAdmissible.isConflictFree.not_attacks b hx b hx)

end AF.Examples

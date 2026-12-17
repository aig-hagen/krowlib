/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Preferred
public import Mathlib.Order.FixedPoints

/-!
# The grounded extension

## Main definitions

* `AF.IsGrounded F E`: `E` is the grounded extension, the least fixed point of `Γ`.
  Dung (1995), Definition 20.

## Main results

* `AF.exists_isGrounded`, `AF.IsGrounded.unique`: the grounded extension exists and is unique,
  so "the" in Definition 20 is justified.
* `AF.IsGrounded.isComplete`, `AF.IsGrounded.subset_of_isComplete`: the grounded extension is the
  least complete extension. Dung (1995), Theorem 25(2).

## Implementation notes

The grounded extension is the least fixed point of `Γ`, not the union of the iterates
`Γⁿ(∅)`, so the definition is correct without assuming `F` finite or finitary.


## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {E E' : Set U}

/-- `E` is the grounded extension of `F`: the least (with respect to set inclusion) fixed point of
the characteristic function. Dung (1995), Definition 20.

Deviation: the paper takes the least fixed point among subsets of the arguments; here it is taken
among all of `Set U`. The two agree, since every fixed point of `Γ` is a subset of `F.args`. -/
def IsGrounded (E : Set U) : Prop := IsLeast {S | S = Γ_{F} S} E

/-- The characteristic function `Γ` as a monotone map (Dung (1995), Lemma 19), for Mathlib's
fixed-point theory. -/
def defendedHom : Set U →o Set U := ⟨F.defended, fun _ _ h ↦ defended_mono h⟩

variable {F}

/-- The grounded extension exists: Mathlib's least fixed point of `Γ` (Knaster–Tarski). -/
theorem exists_isGrounded (F : AF U) : ∃ E, F.IsGrounded E :=
  ⟨OrderHom.lfp F.defendedHom, (OrderHom.map_lfp F.defendedHom).symm,
    fun _ hS ↦ OrderHom.lfp_le_fixed _ hS.symm⟩

/-- The grounded extension is unique. -/
theorem IsGrounded.unique (h₁ : F.IsGrounded E) (h₂ : F.IsGrounded E') : E = E' :=
  IsLeast.unique h₁ h₂

/-- The grounded extension is contained in every complete extension. Dung (1995), Theorem 25(2).

The paper calls Theorem 25(2) obvious. -/
theorem IsGrounded.subset_of_isComplete (hgr : F.IsGrounded E) (hco : F.IsComplete E') :
    E ⊆ E' :=
  -- `E'` is a fixed point of `Γ` by Lemma 24, and `E` is the least one.
  hgr.2 (hco.isAdmissible.isConflictFree.isComplete_iff.1 hco)

/-- The grounded extension is a complete extension. Dung (1995), Theorem 25(2).

The paper calls Theorem 25(2) obvious. -/
theorem IsGrounded.isComplete (hgr : F.IsGrounded E) : F.IsComplete E := by
  -- A complete extension exists (Corollary 12, Theorem 25(1)) and contains `E`, so `E` is
  -- conflict-free; as a fixed point of `Γ` it is then complete by Lemma 24.
  obtain ⟨E', hpr⟩ := F.exists_isPreferred
  have hcf := hpr.isComplete.isAdmissible.isConflictFree.mono
    (hgr.subset_of_isComplete hpr.isComplete)
  exact hcf.isComplete_iff.2 hgr.1

end AF

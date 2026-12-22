/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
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

* `AF.exists_isGrounded`, `AF.IsGrounded.unique`: the grounded extension exists and is unique.
* `AF.IsGrounded.isLeast_isComplete`: the grounded extension is the least complete extension.
  Dung (1995), Theorem 25(2).
* `AF.IsAdmissible.exists_isLeast_isComplete_superset`: each admissible set is contained in a least
  complete extension.
* `AF.exists_isGreatest_isComplete_lowerBounds`, `AF.exists_isLeast_isComplete_upperBounds`: the
  complete extensions form a complete semilattice. Dung (1995), Theorem 25(3).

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

/-- The grounded extension is contained in every complete extension. -/
theorem IsGrounded.subset_of_isComplete (hgr : F.IsGrounded E) (hco : F.IsComplete E') :
    E ⊆ E' :=
  -- `E'` is a fixed point of `Γ` by Lemma 24, and `E` is the least one.
  hgr.2 (hco.isAdmissible.isConflictFree.isComplete_iff.1 hco)

/-- The grounded extension is a complete extension. -/
theorem IsGrounded.isComplete (hgr : F.IsGrounded E) : F.IsComplete E := by
  -- A complete extension exists (Corollary 12, Theorem 25(1)) and contains `E`, so `E` is
  -- conflict-free; as a fixed point of `Γ` it is then complete by Lemma 24.
  obtain ⟨E', hpr⟩ := F.exists_isPreferred
  have hcf := hpr.isComplete.isAdmissible.isConflictFree.mono
    (hgr.subset_of_isComplete hpr.isComplete)
  exact hcf.isComplete_iff.2 hgr.1

/-- The grounded extension is the least (with respect to set inclusion) complete extension.
Dung (1995), Theorem 25(2). -/
theorem IsGrounded.isLeast_isComplete (hgr : F.IsGrounded E) : IsLeast {S | F.IsComplete S} E :=
  -- It is complete and contained in every complete extension.
  ⟨hgr.isComplete, fun _ hco ↦ hgr.subset_of_isComplete hco⟩

/-! ### The complete semilattice of complete extensions -/

/-- For each admissible set `S` there is a least complete extension containing `S`. Used for
`AF.exists_isGreatest_isComplete_lowerBounds`, `AF.exists_isLeast_isComplete_upperBounds`
and `AF.IsLimitedControversial.exists_isComplete_nonempty`.

The paper obtains it as the limit of the transfinite sequence `Γⁱ(S)`. We take instead the least
fixed point of `T ↦ S ∪ Γ(T)` (Knaster–Tarski), which is the same set. -/
theorem IsAdmissible.exists_isLeast_isComplete_superset {S : Set U} (hadm : F.IsAdmissible S) :
    ∃ E, IsLeast {E | F.IsComplete E ∧ S ⊆ E} E := by
  -- The least fixed point `L` of the monotone map `g(T) = S ∪ Γ(T)`.
  let g : Set U →o Set U := ⟨fun T ↦ S ∪ Γ_{F} T, fun _ _ h ↦ union_subset_union_right _
    (defended_mono h)⟩
  set L := OrderHom.lfp g
  have hL : S ∪ Γ_{F} L = L := OrderHom.map_lfp g
  -- `S ⊆ L`, and `L` is a fixed point of `Γ`: `S ⊆ Γ(S) ⊆ Γ(L)` by Lemmas 18 and 19.
  have hSL : S ⊆ L := hL ▸ subset_union_left
  have hfix : L = Γ_{F} L := by
    have hSΓ : S ⊆ Γ_{F} L :=
      ((hadm.isConflictFree.isAdmissible_iff_subset_defended.1 hadm).trans (defended_mono hSL))
    rw [← union_eq_right.2 hSΓ, hL]
  -- Every fixed point `T ⊇ S` of `Γ` is a fixed point of `g`, so it contains `L`.
  have hle : ∀ T, S ⊆ T → T = Γ_{F} T → L ⊆ T := fun T hST hT ↦
    OrderHom.lfp_le g (by
      change S ∪ Γ_{F} T ⊆ T
      rw [← hT]
      exact union_subset hST subset_rfl)
  -- `L` is conflict-free: a preferred extension `P ⊇ S` (Theorem 11(2)) is complete
  -- (Theorem 25(1)), hence a fixed point of `Γ` above `S`, so `L ⊆ P`.
  obtain ⟨P, hSP, hpr⟩ := hadm.exists_isPreferred_superset
  have hPco := hpr.isComplete
  have hcf : F.IsConflictFree L := hPco.isAdmissible.isConflictFree.mono
    (hle P hSP (hPco.isAdmissible.isConflictFree.isComplete_iff.1 hPco))
  -- So `L` is complete by Lemma 24, and below every complete extension containing `S`.
  exact ⟨L, ⟨hcf.isComplete_iff.2 hfix, hSL⟩, fun E ⟨hco, hSE⟩ ↦
    hle E hSE (hco.isAdmissible.isConflictFree.isComplete_iff.1 hco)⟩

/-- Each nonempty set `SE` of complete extensions has a greatest lower bound among the complete
extensions. First half of Dung (1995), Theorem 25(3). -/
theorem exists_isGreatest_isComplete_lowerBounds {SE : Set (Set U)} (hne : SE.Nonempty)
    (hco : ∀ E ∈ SE, F.IsComplete E) :
    ∃ E, IsGreatest ({E | F.IsComplete E} ∩ lowerBounds SE) E := by
  -- Let `S` be the union of `LB`, the admissible sets contained in each member of `SE`.
  let LB := {T | F.IsAdmissible T ∧ T ∈ lowerBounds SE}
  have hS : ⋃₀ LB ∈ lowerBounds SE := fun E' hE' ↦ sUnion_subset fun T hT ↦ hT.2 hE'
  -- `S` is admissible: it is contained in a member of `SE`, so conflict-free, and each member of
  -- `S` is defended by its own admissible set in `LB`.
  obtain ⟨E₀, hE₀⟩ := hne
  have hadm : F.IsAdmissible (⋃₀ LB) :=
    ⟨(hco E₀ hE₀).isAdmissible.isConflictFree.mono (hS hE₀), fun a ⟨T, hT, haT⟩ ↦
      (hT.1.defends a haT).mono (subset_sUnion_of_mem hT)⟩
  -- Let `E` be the least complete extension containing `S`.
  obtain ⟨E, ⟨hEco, hSE⟩, hEleast⟩ := hadm.exists_isLeast_isComplete_superset
  refine ⟨E, ⟨hEco, fun E' hE' ↦ hEleast ⟨hco E' hE', hS hE'⟩⟩, ?_⟩
  -- A complete lower bound of `SE` is admissible, so it belongs to `LB` and is contained in
  -- `S ⊆ E`.
  rintro E'' ⟨hco'', hlb''⟩
  exact (subset_sUnion_of_mem (show E'' ∈ LB from ⟨hco''.isAdmissible, hlb''⟩)).trans hSE

/-- Each increasing sequence `E₀ ⊆ E₁ ⊆ ⋯` of complete extensions has a least upper bound among
the complete extensions. Second half of Dung (1995), Theorem 25(3).

The paper's proof only shows the first half (`AF.exists_isGreatest_isComplete_lowerBounds`). -/
theorem exists_isLeast_isComplete_upperBounds (c : ℕ →o Set U) (hco : ∀ n, F.IsComplete (c n)) :
    ∃ E, IsLeast ({E | F.IsComplete E} ∩ upperBounds (Set.range c)) E := by
  -- The union of the sequence is admissible (Theorem 11(1)), since the sequence is increasing.
  have hadm : F.IsAdmissible (⋃₀ Set.range c) :=
    isAdmissible_sUnion (directedOn_range.2 c.monotone.directed_le)
      (forall_mem_range.2 fun n ↦ (hco n).isAdmissible)
  -- The least complete extension containing the union is the least complete upper bound.
  obtain ⟨E, ⟨hEco, hUE⟩, hEleast⟩ := hadm.exists_isLeast_isComplete_superset
  exact ⟨E, ⟨hEco, fun _ hT ↦ (subset_sUnion_of_mem hT).trans hUE⟩,
    fun E' ⟨hco', hub'⟩ ↦ hEleast ⟨hco', sUnion_subset hub'⟩⟩

end AF

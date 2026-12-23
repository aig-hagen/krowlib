/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Preorder.Finite

/-!
# Conflicts in knowledge bases

Minimal inconsistent, minimal strongly inconsistent and maximal consistent subsets of a knowledge
base, the hitting set dualities between them, and free formulas. All notions are defined for an
arbitrary logic, monotonic or not, following Brewka, Thimm, Ulbricht (2019), Section 3.

## Main definitions

* `Inconsistency.minInconsistent Con K` (`MI(K)` or `I_min(K)` in the literature): the minimal
  inconsistent subsets of `K`.
* `Inconsistency.maxConsistent Con K` (`MC(K)` or `C_max(K)`): the maximal consistent subsets of
  `K`.
* `Inconsistency.IsStronglyInconsistent Con K H`: every set between `H` and `K` is inconsistent.
* `Inconsistency.minStronglyInconsistent Con K` (`SI_min(K)`): the minimal strongly inconsistent
  subsets of `K`.
* `Inconsistency.IsHittingSet 𝓜 S`: `S` has an element in common with every member of `𝓜`.
* `Inconsistency.selfContradictory Con K` (`SC(K)`): the formulas of `K` that are inconsistent on
  their own.
* `Inconsistency.free Con K` (`Free(K)`), `Inconsistency.siFree Con K` (`Free_SI(K)`): the formulas
  of `K` in no minimal inconsistent, and in no minimal strongly inconsistent subset.

## Main results

* `Inconsistency.not_consistent_iff_minStronglyInconsistent_nonempty`,
  `Inconsistency.not_consistent_iff_minInconsistent_nonempty`: a knowledge base is inconsistent iff
  it has a conflict; for minimal inconsistent subsets, in monotonic logics.
* `Inconsistency.minimal_isHittingSet_minStronglyInconsistent_iff`: the minimal hitting sets of the
  minimal strongly inconsistent subsets are the complements of the maximal consistent subsets.
  Brewka, Thimm, Ulbricht (2019), Theorem 3.6.
* `Inconsistency.minimal_isHittingSet_compl_maxConsistent_iff`: the minimal hitting sets of the
  complements of the maximal consistent subsets are the minimal strongly inconsistent subsets.
  Brewka, Thimm, Ulbricht (2019), Theorem 3.10.
* `Inconsistency.siFree_eq`: the free formulas are those in all maximal consistent subsets.
  Brewka, Thimm, Ulbricht (2019), Corollary 3.13.
* `Inconsistency.minStronglyInconsistent_eq`: in monotonic logics, strong inconsistency is
  inconsistency. This gives the classical form of each result, for minimal inconsistent subsets:
  `Inconsistency.minimal_isHittingSet_minInconsistent_iff` (Reiter's hitting set duality),
  `Inconsistency.minimal_isHittingSet_compl_maxConsistent_iff_minInconsistent` and
  `Inconsistency.free_eq`.

## Conventions

* `α` is the type of formulas and `Con` the consistency predicate; knowledge bases `K`; subsets of a
  knowledge base `H`, `M`; hitting sets `S`, `T`; formulas `φ`, `ψ`.

## Implementation notes

* **The logic is its consistency predicate.** Brewka, Thimm, Ulbricht (2019), Definition 2.1,
  describe a logic by its formulas, its belief sets, the inconsistent belief sets and the belief
  sets accepted for each set of formulas. The notions of this file depend on them only through the
  question which sets of formulas are consistent, so the logic is given by an arbitrary predicate
  `Con : Set α → Prop`, such as `PL.Satisfiable`, `DL.Consistent` or Mathlib's
  `FirstOrder.Language.Theory.IsSatisfiable`.
* `Con` is an explicit argument, not a type class, since the same formulas can have several notions
  of consistency, e.g. under classical and under three-valued semantics.
* The paper's weakly monotonic logics are used only through Lemma 2.3: supersets of inconsistent
  sets are inconsistent. This is the hypothesis `Antitone Con`, and "monotonic" means this here.
* Knowledge bases are finite sets of formulas (`Finset α`), as in the paper. `Con` is defined on
  `Set α`, since the logics of krowlib and Mathlib define consistency for arbitrary sets.
* Minimal hitting sets are `Minimal (IsHittingSet 𝓜)`, with Mathlib's `Minimal`.

## References

* G. Brewka, M. Thimm, M. Ulbricht, *Strong inconsistency*, Artificial Intelligence 267 (2019).
* R. Reiter, *A theory of diagnosis from first principles*, Artificial Intelligence 32 (1987).
* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

namespace Inconsistency

variable {α : Type*} (Con : Set α → Prop) (K : Finset α) {H M S T : Finset α} {φ : α}

/-! ### Definitions -/

/-- The minimal inconsistent subsets of `K`, written `MI(K)` or `I_min(K)`.
Brewka, Thimm, Ulbricht (2019), Section 3; Thimm (2018), Section 3. -/
def minInconsistent : Set (Finset α) :=
  {M | Minimal (fun H : Finset α ↦ H ⊆ K ∧ ¬Con H) M}

/-- The maximal consistent subsets of `K`, written `MC(K)` or `C_max(K)`.
Brewka, Thimm, Ulbricht (2019), Section 3; Thimm (2018), Section 3. -/
def maxConsistent : Set (Finset α) :=
  {M | Maximal (fun H : Finset α ↦ H ⊆ K ∧ Con H) M}

/-- `H` is strongly `K`-inconsistent: `H` is a subset of `K`, and all sets between `H` and `K` are
inconsistent. So the conflict in `H` is not resolved by adding formulas of `K`.
Brewka, Thimm, Ulbricht (2019), Definition 3.3. -/
def IsStronglyInconsistent (H : Finset α) : Prop :=
  H ⊆ K ∧ ∀ H' : Finset α, H ⊆ H' → H' ⊆ K → ¬Con H'

/-- The minimal strongly `K`-inconsistent sets, written `SI_min(K)`.
Brewka, Thimm, Ulbricht (2019), Definition 3.4. -/
def minStronglyInconsistent : Set (Finset α) :=
  {M | Minimal (IsStronglyInconsistent Con K) M}

/-- `S` is a hitting set of `𝓜`: it has an element in common with every member of `𝓜`.
Brewka, Thimm, Ulbricht (2019), Definition 3.1.

Deviation: only finite sets are considered, since the members of `𝓜` are subsets of a finite
knowledge base here. -/
def IsHittingSet (𝓜 : Set (Finset α)) (S : Finset α) : Prop :=
  ∀ M ∈ 𝓜, ∃ φ ∈ S, φ ∈ M

/-- The self-contradictory formulas of `K`, written `SC(K)`: those that are inconsistent on their
own. Thimm (2018), Section 3. -/
def selfContradictory : Set α := {φ | φ ∈ K ∧ ¬Con {φ}}

/-- The free formulas of `K`, written `Free(K)`: those in no minimal inconsistent subset.
Brewka, Thimm, Ulbricht (2019), Definition 3.12; Thimm (2018), Definition 25. -/
def free : Set α := K \ ⋃ M ∈ minInconsistent Con K, (M : Set α)

/-- The formulas of `K` that are free with respect to strong inconsistency, written `Free_SI(K)`:
those in no minimal strongly inconsistent subset.
Brewka, Thimm, Ulbricht (2019), Definition 3.14. -/
def siFree : Set α := K \ ⋃ M ∈ minStronglyInconsistent Con K, (M : Set α)

variable {Con K}

/-- Membership in `minInconsistent`, unfolded. -/
theorem mem_minInconsistent :
    M ∈ minInconsistent Con K ↔ Minimal (fun H : Finset α ↦ H ⊆ K ∧ ¬Con H) M :=
  -- Holds by definition of `minInconsistent`.
  Iff.rfl

/-- Membership in `maxConsistent`, unfolded. -/
theorem mem_maxConsistent :
    M ∈ maxConsistent Con K ↔ Maximal (fun H : Finset α ↦ H ⊆ K ∧ Con H) M :=
  -- Holds by definition of `maxConsistent`.
  Iff.rfl

/-- Membership in `minStronglyInconsistent`, unfolded. -/
theorem mem_minStronglyInconsistent :
    M ∈ minStronglyInconsistent Con K ↔ Minimal (IsStronglyInconsistent Con K) M :=
  -- Holds by definition of `minStronglyInconsistent`.
  Iff.rfl

/-! ### Basic properties of minimal inconsistent subsets -/

/-- Whether a subset `M` of `K` is minimal inconsistent does not depend on the rest of `K`. Used to
compare the minimal inconsistent subsets of different knowledge bases. -/
theorem mem_minInconsistent_iff_self :
    M ∈ minInconsistent Con K ↔ M ⊆ K ∧ M ∈ minInconsistent Con M :=
  -- Minimality only concerns the subsets of `M`, which are subsets of `K` if `M` is.
  ⟨fun hM ↦ ⟨(mem_minInconsistent.1 hM).prop.1, ⟨subset_rfl, (mem_minInconsistent.1 hM).prop.2⟩,
      fun _ hH hHM ↦ (mem_minInconsistent.1 hM).2
        ⟨hHM.trans (mem_minInconsistent.1 hM).prop.1, hH.2⟩ hHM⟩,
    fun ⟨hMK, hM⟩ ↦ ⟨⟨hMK, (mem_minInconsistent.1 hM).prop.2⟩,
      fun _ hH hHM ↦ (mem_minInconsistent.1 hM).2 ⟨hHM, hH.2⟩ hHM⟩⟩

/-- A larger knowledge base has more minimal inconsistent subsets. Used for the postulates of
inconsistency measures. -/
theorem minInconsistent_mono {K' : Finset α} (h : K ⊆ K') :
    minInconsistent Con K ⊆ minInconsistent Con K' := fun _ hM ↦
  -- A minimal inconsistent subset of `K` is a subset of `K'`.
  mem_minInconsistent_iff_self.2 ⟨(mem_minInconsistent_iff_self.1 hM).1.trans h,
    (mem_minInconsistent_iff_self.1 hM).2⟩

/-- A knowledge base has finitely many minimal inconsistent subsets. Used to count them. -/
theorem finite_minInconsistent : (minInconsistent Con K).Finite :=
  -- All of them are subsets of `K`, of which there are finitely many.
  K.powerset.finite_toSet.subset fun _ hM ↦
    Finset.mem_coe.2 (Finset.mem_powerset.2 (mem_minInconsistent.1 hM).prop.1)

/-- If `∅` is consistent, disjoint knowledge bases have no minimal inconsistent subset in common.
Used for super-additivity of inconsistency measures. -/
theorem disjoint_minInconsistent [DecidableEq α] {K' : Finset α} (hempty : Con ∅)
    (h : K ∩ K' = ∅) : Disjoint (minInconsistent Con K) (minInconsistent Con K') := by
  -- A common minimal inconsistent subset is a subset of `K ∩ K' = ∅`, but `∅` is consistent.
  refine Set.disjoint_left.2 fun M hM hM' ↦ (mem_minInconsistent.1 hM).prop.2 ?_
  have hsub := Finset.subset_inter (mem_minInconsistent.1 hM).prop.1
    (mem_minInconsistent.1 hM').prop.1
  rw [h, Finset.subset_empty] at hsub
  simpa [hsub] using hempty

/-! ### Existence of conflicts and of maximal consistent subsets -/

/-- Every strongly inconsistent set contains a minimal one. Used in the proofs of the hitting set
dualities. -/
theorem IsStronglyInconsistent.exists_minStronglyInconsistent
    (hH : IsStronglyInconsistent Con K H) : ∃ M ∈ minStronglyInconsistent Con K, M ⊆ H := by
  -- Proper inclusion of finite sets is well-founded, so there is a minimal set below `H`.
  obtain ⟨M, hMH, hM⟩ := exists_minimal_le_of_wellFoundedLT _ H hH
  exact ⟨M, hM, hMH⟩

/-- Every consistent subset of `K` is contained in a maximal one. Used in the proofs of the hitting
set dualities. -/
theorem exists_maxConsistent_superset (hH : H ⊆ K) (hcon : Con H) :
    ∃ M ∈ maxConsistent Con K, H ⊆ M := by
  -- `K` has only finitely many subsets, in particular finitely many consistent ones.
  have hfin : {H : Finset α | H ⊆ K ∧ Con H}.Finite :=
    K.powerset.finite_toSet.subset fun _ h ↦ Finset.mem_coe.2 (Finset.mem_powerset.2 h.1)
  -- So there is a maximal one above `H`.
  obtain ⟨M, hHM, hM⟩ := hfin.exists_le_maximal (a := H) ⟨hH, hcon⟩
  exact ⟨M, hM, hHM⟩

/-- `K` is inconsistent iff it has a minimal strongly inconsistent subset.
Brewka, Thimm, Ulbricht (2019), Proposition 3.5(3).

Deviation: stated for minimal strongly inconsistent subsets; the paper states it for strongly
inconsistent subsets. -/
theorem not_consistent_iff_minStronglyInconsistent_nonempty :
    ¬Con K ↔ (minStronglyInconsistent Con K).Nonempty := by
  constructor
  · -- (→) `K` is the only set between `K` and `K`, so it is strongly inconsistent, and it contains
    -- a minimal strongly inconsistent subset.
    intro hK
    obtain ⟨M, hM, -⟩ := IsStronglyInconsistent.exists_minStronglyInconsistent
      (Con := Con) (K := K) ⟨subset_rfl, fun H' h h' ↦ subset_antisymm h h' ▸ hK⟩
    exact ⟨M, hM⟩
  · -- (←) `K` is one of the sets between a strongly inconsistent subset and `K`.
    rintro ⟨M, hM⟩
    exact (mem_minStronglyInconsistent.1 hM).prop.2 K
      (mem_minStronglyInconsistent.1 hM).prop.1 subset_rfl

/-! ### Hitting set dualities -/

section Duality

variable [DecidableEq α]

/-- A subset of `K` is strongly inconsistent iff it hits the complements of all maximal consistent
subsets, i.e. iff no maximal consistent subset contains it. This is the argument used twice in the
proof of Brewka, Thimm, Ulbricht (2019), Theorem 3.10. -/
theorem isStronglyInconsistent_iff_isHittingSet (hS : S ⊆ K) :
    IsStronglyInconsistent Con K S ↔ IsHittingSet ((K \ ·) '' maxConsistent Con K) S := by
  constructor
  · -- (→) Let `M` be maximal consistent. If `S` does not hit `K \ M`, then `S ⊆ M`, so `M` lies
    -- between `S` and `K` and is inconsistent, a contradiction.
    rintro hsi _ ⟨M, hM, rfl⟩
    by_contra! hdisj
    refine hsi.2 M (fun φ hφ ↦ ?_) (mem_maxConsistent.1 hM).prop.1 (mem_maxConsistent.1 hM).prop.2
    -- A formula of `S` is in `K`, and it is not in `K \ M`, hence it is in `M`.
    by_contra hφM
    exact hdisj φ hφ (Finset.mem_sdiff.2 ⟨hS hφ, hφM⟩)
  · -- (←) If some set `H'` between `S` and `K` is consistent, extend it to a maximal consistent
    -- subset `M`. Then `S ⊆ M`, so `S` does not hit `K \ M`, a contradiction.
    refine fun hhit ↦ ⟨hS, fun H' hSH' hH'K hcon ↦ ?_⟩
    obtain ⟨M, hM, hH'M⟩ := exists_maxConsistent_superset hH'K hcon
    obtain ⟨φ, hφS, hφM⟩ := hhit _ ⟨M, hM, rfl⟩
    exact (Finset.mem_sdiff.1 hφM).2 (hH'M (hSH' hφS))

/-- One direction of `minimal_isHittingSet_minStronglyInconsistent_iff`, which also uses it for the
other direction: removing a minimal hitting set of the minimal strongly inconsistent subsets leaves
a maximal consistent subset. -/
theorem sdiff_mem_maxConsistent
    (hmin : Minimal (IsHittingSet (minStronglyInconsistent Con K)) S) :
    K \ S ∈ maxConsistent Con K := by
  -- First, every subset `H'` of `K` that properly contains `K \ S` is inconsistent.
  have hsup : ∀ H' : Finset α, K \ S ⊂ H' → H' ⊆ K → ¬Con H' := by
    intro H' hlt hH'K
    -- `K \ H'` is a subset of `S`: a formula outside `H'` is not in `K \ S`.
    have hsub : K \ H' ⊆ S := fun φ hφ ↦ by
      by_contra hφS
      exact (Finset.mem_sdiff.1 hφ).2
        (hlt.subset (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hφ).1, hφS⟩))
    -- It is not a hitting set: otherwise `S ⊆ K \ H'` by minimality, but `H'` contains a formula
    -- outside `K \ S`, which is in `S`.
    have hnot : ¬IsHittingSet (minStronglyInconsistent Con K) (K \ H') := by
      intro hhit
      obtain ⟨φ, hφH', hφ⟩ := Finset.exists_of_ssubset hlt
      have hφS : φ ∈ S := by
        by_contra hφS
        exact hφ (Finset.mem_sdiff.2 ⟨hH'K hφH', hφS⟩)
      exact (Finset.mem_sdiff.1 (hmin.2 hhit hsub hφS)).2 hφH'
    -- So some minimal strongly inconsistent `M` is disjoint from `K \ H'`, i.e. `M ⊆ H'`.
    simp only [IsHittingSet, not_forall, not_exists, not_and] at hnot
    obtain ⟨M, hM, hdisj⟩ := hnot
    have hMsi := (mem_minStronglyInconsistent.1 hM).prop
    -- `H'` lies between `M` and `K`, hence it is inconsistent.
    refine hMsi.2 H' (fun φ hφ ↦ ?_) hH'K
    by_contra hφH'
    exact hdisj φ (Finset.mem_sdiff.2 ⟨hMsi.1 hφ, hφH'⟩) hφ
  -- Second, `K \ S` itself is consistent.
  have hcon : Con ↑(K \ S) := by
    by_contra hinc
    -- Otherwise all sets between `K \ S` and `K` are inconsistent, so `K \ S` contains a minimal
    -- strongly inconsistent subset `M`.
    obtain ⟨M, hM, hMS⟩ := IsStronglyInconsistent.exists_minStronglyInconsistent
      (Con := Con) (K := K) (H := K \ S) ⟨Finset.sdiff_subset, fun H' h hH'K ↦
        h.eq_or_ssubset.elim (fun heq ↦ heq ▸ hinc) (fun hlt ↦ hsup H' hlt hH'K)⟩
    -- The hitting set `S` has a formula in common with `M ⊆ K \ S`, a contradiction.
    obtain ⟨φ, hφS, hφM⟩ := hmin.prop M hM
    exact (Finset.mem_sdiff.1 (hMS hφM)).2 hφS
  -- Both facts together say that `K \ S` is maximal consistent.
  refine mem_maxConsistent.2 ⟨⟨Finset.sdiff_subset, hcon⟩, fun H' hH' h ↦ ?_⟩
  by_contra hne
  exact hsup H' ⟨h, hne⟩ hH'.1 hH'.2

/-- Generalized hitting set duality: `S` is a minimal hitting set of the minimal strongly
inconsistent subsets of `K` iff `K \ S` is a maximal consistent subset of `K`. This holds in every
logic. Brewka, Thimm, Ulbricht (2019), Theorem 3.6.

Deviation: the assumption `S ⊆ K` is implicit in the paper. It is needed for the direction from
right to left, since `K \ S` does not change if formulas outside `K` are added to `S`. -/
theorem minimal_isHittingSet_minStronglyInconsistent_iff (hS : S ⊆ K) :
    Minimal (IsHittingSet (minStronglyInconsistent Con K)) S ↔ K \ S ∈ maxConsistent Con K := by
  refine ⟨sdiff_mem_maxConsistent, fun hmax ↦ ⟨fun M hM ↦ ?_, fun T hT hTS ↦ ?_⟩⟩
  · -- `S` is a hitting set: if it does not hit `M`, then `M ⊆ K \ S`, so `K \ S` is inconsistent.
    by_contra! hdisj
    have hMsi := (mem_minStronglyInconsistent.1 hM).prop
    exact hMsi.2 (K \ S) (fun φ hφ ↦ Finset.mem_sdiff.2 ⟨hMsi.1 hφ, fun hφS ↦ hdisj φ hφS hφ⟩)
      Finset.sdiff_subset (mem_maxConsistent.1 hmax).prop.2
  · -- `S` is minimal: let `T ⊆ S` be a hitting set. It contains a minimal hitting set `T'`.
    obtain ⟨T', hT'T, hT'⟩ := exists_minimal_le_of_wellFoundedLT _ T hT
    -- Then `K \ T'` is consistent by the first direction, and it contains `K \ S`.
    have hT'max := sdiff_mem_maxConsistent hT'
    -- Since `K \ S` is maximal, both are equal.
    have hle : K \ T' ⊆ K \ S := (mem_maxConsistent.1 hmax).2 (mem_maxConsistent.1 hT'max).prop
      (Finset.sdiff_subset_sdiff subset_rfl (hT'T.trans hTS))
    -- So a formula of `S` is not in `K \ T'`, hence it is in `T' ⊆ T`.
    intro φ hφS
    by_contra hφT
    exact (Finset.mem_sdiff.1 (hle (Finset.mem_sdiff.2 ⟨hS hφS, fun h ↦ hφT (hT'T h)⟩))).2 hφS

/-- Second generalized hitting set duality: `S` is a minimal hitting set of the complements of the
maximal consistent subsets of `K` iff `S` is a minimal strongly inconsistent subset of `K`. This
holds in every logic. Brewka, Thimm, Ulbricht (2019), Theorem 3.10; the complements are the set
`coC_max(K)` of Definition 3.8. -/
theorem minimal_isHittingSet_compl_maxConsistent_iff :
    Minimal (IsHittingSet ((K \ ·) '' maxConsistent Con K)) S ↔
      S ∈ minStronglyInconsistent Con K := by
  rw [mem_minStronglyInconsistent]
  constructor
  · intro hmin
    -- `S` is a subset of `K`: its part in `K` already hits all complements, since these are
    -- subsets of `K`, so it is all of `S` by minimality.
    have hSK : S ⊆ K := by
      have hhit : IsHittingSet ((K \ ·) '' maxConsistent Con K) (S ∩ K) := by
        rintro _ ⟨M, hM, rfl⟩
        obtain ⟨φ, hφS, hφM⟩ := hmin.prop _ ⟨M, hM, rfl⟩
        exact ⟨φ, Finset.mem_inter.2 ⟨hφS, (Finset.mem_sdiff.1 hφM).1⟩, hφM⟩
      exact (hmin.2 hhit Finset.inter_subset_left).trans Finset.inter_subset_right
    -- Among the subsets of `K`, the hitting sets are the strongly inconsistent sets, so the
    -- minimal ones agree.
    exact ⟨(isStronglyInconsistent_iff_isHittingSet hSK).2 hmin.prop,
      fun T hT ↦ hmin.2 ((isStronglyInconsistent_iff_isHittingSet hT.1).1 hT)⟩
  · intro hmin
    -- A hitting set `T ⊆ S` is a subset of `K`, hence strongly inconsistent; so `S ⊆ T`.
    exact ⟨(isStronglyInconsistent_iff_isHittingSet hmin.prop.1).1 hmin.prop, fun T hT hTS ↦
      hmin.2 ((isStronglyInconsistent_iff_isHittingSet (hTS.trans hmin.prop.1)).2 hT) hTS⟩

end Duality

/-! ### Free formulas -/

/-- A formula of `K` is free iff it is in no minimal inconsistent subset. -/
theorem mem_free : φ ∈ free Con K ↔ φ ∈ K ∧ ∀ M ∈ minInconsistent Con K, φ ∉ M := by
  -- Unfold the definition of `free`.
  simp only [free, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_coe, not_exists]

/-- Removing a free formula does not change the minimal inconsistent subsets. Used for free-formula
independence of inconsistency measures. -/
theorem minInconsistent_erase_of_mem_free [DecidableEq α] (hφ : φ ∈ free Con K) :
    minInconsistent Con (K.erase φ) = minInconsistent Con K := by
  refine subset_antisymm (minInconsistent_mono (Finset.erase_subset _ _)) fun M hM ↦ ?_
  -- A minimal inconsistent subset of `K` does not contain `φ`, so it is a subset of `K \ {φ}`.
  obtain ⟨hMK, hM'⟩ := mem_minInconsistent_iff_self.1 hM
  exact mem_minInconsistent_iff_self.2
    ⟨Finset.subset_erase.2 ⟨hMK, (mem_free.1 hφ).2 M hM⟩, hM'⟩

/-- The formulas in no minimal strongly inconsistent subset are the formulas in all maximal
consistent subsets. This holds in every logic. Brewka, Thimm, Ulbricht (2019), Corollary 3.13.

Deviation: the intersection of the maximal consistent subsets is intersected with `K`. This only
matters if `K` has no consistent subset at all, not even `∅`: the intersection of no sets contains
every formula. -/
theorem siFree_eq : siFree Con K = (K : Set α) ∩ ⋂ M ∈ maxConsistent Con K, (M : Set α) := by
  classical
  ext φ
  simp only [siFree, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
    Finset.mem_coe, not_exists]
  -- For a formula `φ` of `K`, compare the conditions on conflicts and on consistent subsets.
  refine and_congr_right fun hφK ↦ ⟨fun hfree M hM ↦ ?_, fun hall M hM hφM ↦ ?_⟩
  · -- Let `φ` be in no conflict and suppose `φ ∉ M` for a maximal consistent `M`. By the duality,
    -- `K \ M` is a minimal hitting set, and it contains `φ`.
    by_contra hφM
    have hmin : Minimal (IsHittingSet (minStronglyInconsistent Con K)) (K \ M) :=
      (minimal_isHittingSet_minStronglyInconsistent_iff Finset.sdiff_subset).2
        (by rwa [Finset.sdiff_sdiff_eq_self (mem_maxConsistent.1 hM).prop.1])
    -- Without `φ` it still hits all conflicts, since `φ` is in none of them.
    have hhit : IsHittingSet (minStronglyInconsistent Con K) ((K \ M).erase φ) := by
      intro M' hM'
      obtain ⟨ψ, hψ, hψM'⟩ := hmin.prop M' hM'
      exact ⟨ψ, Finset.mem_erase.2 ⟨fun h ↦ hfree M' hM' (h ▸ hψM'), hψ⟩, hψM'⟩
    -- This contradicts minimality.
    exact Finset.notMem_erase φ _
      (hmin.2 hhit (Finset.erase_subset _ _) (Finset.mem_sdiff.2 ⟨hφK, hφM⟩))
  · -- Let `φ` be in all maximal consistent subsets and suppose `φ ∈ M` for a conflict `M`. By
    -- minimality, `M \ {φ}` is not strongly inconsistent, so some set `H'` between it and `K` is
    -- consistent.
    have hM' := mem_minStronglyInconsistent.1 hM
    have hnot : ¬IsStronglyInconsistent Con K (M.erase φ) := fun h ↦
      Finset.notMem_erase φ M (hM'.2 h (Finset.erase_subset _ _) hφM)
    simp only [IsStronglyInconsistent, not_and, not_forall, not_not] at hnot
    obtain ⟨H', hMH', hH'K, hcon⟩ := hnot ((Finset.erase_subset _ _).trans hM'.prop.1)
    -- Extend `H'` to a maximal consistent subset `N`. It contains `φ` by assumption, and so all
    -- of `M`, which contradicts that `M` is strongly inconsistent.
    obtain ⟨N, hN, hH'N⟩ := exists_maxConsistent_superset hH'K hcon
    refine hM'.prop.2 N (fun ψ hψ ↦ ?_) (mem_maxConsistent.1 hN).prop.1
      (mem_maxConsistent.1 hN).prop.2
    -- A formula `ψ` of `M` is `φ` or in `M \ {φ} ⊆ H' ⊆ N`.
    by_cases h : ψ = φ
    · exact h ▸ hall N hN
    · exact hH'N (hMH' (Finset.mem_erase.2 ⟨h, hψ⟩))

/-! ### Monotonic logics -/

section Monotonic

/-- In a monotonic logic, the strongly inconsistent subsets are the inconsistent subsets.
Brewka, Thimm, Ulbricht (2019), Proposition 3.5(1). -/
theorem isStronglyInconsistent_iff (hanti : Antitone Con) :
    IsStronglyInconsistent Con K H ↔ H ⊆ K ∧ ¬Con H :=
  -- (→) `H` is one of the sets between `H` and `K`.
  -- (←) If a superset `H'` of `H` were consistent, then so would be its subset `H`.
  and_congr_right fun hHK ↦ ⟨fun h ↦ h H subset_rfl hHK,
    fun hinc _ hHH' _ hcon ↦ hinc (hanti (Finset.coe_subset.2 hHH') hcon)⟩

/-- In a monotonic logic, the minimal strongly inconsistent subsets are the minimal inconsistent
subsets. Brewka, Thimm, Ulbricht (2019), Proposition 3.5(2). -/
theorem minStronglyInconsistent_eq (hanti : Antitone Con) :
    minStronglyInconsistent Con K = minInconsistent Con K := by
  -- Both consist of the minimal elements of the same property.
  simp only [minStronglyInconsistent, minInconsistent, funext fun H ↦
    propext (isStronglyInconsistent_iff (K := K) (H := H) hanti)]

/-- In a monotonic logic, `K` is inconsistent iff it has a minimal inconsistent subset. This is
`not_consistent_iff_minStronglyInconsistent_nonempty` for monotonic logics. -/
theorem not_consistent_iff_minInconsistent_nonempty (hanti : Antitone Con) :
    ¬Con K ↔ (minInconsistent Con K).Nonempty :=
  -- Minimal strongly inconsistent and minimal inconsistent subsets agree.
  minStronglyInconsistent_eq (K := K) hanti ▸ not_consistent_iff_minStronglyInconsistent_nonempty

/-- Hitting set duality: in a monotonic logic, `S` is a minimal hitting set of the minimal
inconsistent subsets of `K` iff `K \ S` is a maximal consistent subset of `K`.
Brewka, Thimm, Ulbricht (2019), Theorem 3.2; in the setting of diagnosis Reiter (1987),
Corollary 4.5.

Deviation: the assumption `S ⊆ K` is implicit in the paper, see
`minimal_isHittingSet_minStronglyInconsistent_iff`. -/
theorem minimal_isHittingSet_minInconsistent_iff [DecidableEq α] (hanti : Antitone Con)
    (hS : S ⊆ K) :
    Minimal (IsHittingSet (minInconsistent Con K)) S ↔ K \ S ∈ maxConsistent Con K :=
  -- Minimal strongly inconsistent and minimal inconsistent subsets agree.
  minStronglyInconsistent_eq (K := K) hanti ▸ minimal_isHittingSet_minStronglyInconsistent_iff hS

/-- Second hitting set duality: in a monotonic logic, `S` is a minimal hitting set of the
complements of the maximal consistent subsets of `K` iff `S` is a minimal inconsistent subset of
`K`. Brewka, Thimm, Ulbricht (2019), Theorem 3.9, who attribute it to Birnbaum and Lozinskii
(2003). -/
theorem minimal_isHittingSet_compl_maxConsistent_iff_minInconsistent [DecidableEq α]
    (hanti : Antitone Con) :
    Minimal (IsHittingSet ((K \ ·) '' maxConsistent Con K)) S ↔ S ∈ minInconsistent Con K :=
  -- Minimal strongly inconsistent and minimal inconsistent subsets agree.
  minStronglyInconsistent_eq (K := K) hanti ▸ minimal_isHittingSet_compl_maxConsistent_iff

/-- In a monotonic logic, both notions of free formulas agree.
Brewka, Thimm, Ulbricht (2019), Proposition 3.15. -/
theorem siFree_eq_free (hanti : Antitone Con) : siFree Con K = free Con K := by
  -- Minimal strongly inconsistent and minimal inconsistent subsets agree.
  rw [siFree, free, minStronglyInconsistent_eq hanti]

/-- In a monotonic logic, the free formulas are the formulas in all maximal consistent subsets.
Brewka, Thimm, Ulbricht (2019), Equation (5).

Deviation: the intersection is intersected with `K`, see `siFree_eq`. -/
theorem free_eq (hanti : Antitone Con) :
    free Con K = (K : Set α) ∩ ⋂ M ∈ maxConsistent Con K, (M : Set α) :=
  -- Both notions of free formulas agree.
  siFree_eq_free (K := K) hanti ▸ siFree_eq

end Monotonic

/-! ### Decidability

If consistency of finite sets is decidable, concrete conflicts can be checked with `decide`. The
instances go through all subsets of `K`, so they are usable for small knowledge bases only. -/

section Decidable

variable [DecidableEq α] [∀ H : Finset α, Decidable (Con H)]

/-- Being a minimal inconsistent subset is decidable, by checking all proper subsets. -/
instance decidableMemMinInconsistent : Decidable (M ∈ minInconsistent Con K) :=
  decidable_of_iff ((M ⊆ K ∧ ¬Con M) ∧ ∀ H ∈ M.ssubsets, ¬(H ⊆ K ∧ ¬Con H)) <| by
    -- A set is minimal with a property iff no proper subset has it.
    simp only [mem_minInconsistent, minimal_iff_forall_lt, Finset.mem_ssubsets]

/-- Being a maximal consistent subset is decidable, by checking all subsets of `K`. -/
instance decidableMemMaxConsistent : Decidable (M ∈ maxConsistent Con K) :=
  decidable_of_iff ((M ⊆ K ∧ Con M) ∧ ∀ H ∈ K.powerset, M ⊂ H → ¬Con H) <| by
    -- A set is maximal with a property iff no proper superset has it.
    simp only [mem_maxConsistent, maximal_iff_forall_gt, Finset.mem_powerset]
    -- It does not matter in which order `H ⊆ K` and `M ⊂ H` are assumed.
    exact and_congr_right fun _ ↦
      ⟨fun h H hMH hH ↦ h H hH.1 hMH hH.2, fun h H hHK hMH hcon ↦ h hMH ⟨hHK, hcon⟩⟩

/-- Being strongly inconsistent is decidable, by checking all subsets of `K`. -/
instance decidableIsStronglyInconsistent : Decidable (IsStronglyInconsistent Con K H) :=
  decidable_of_iff (H ⊆ K ∧ ∀ H' ∈ K.powerset, H ⊆ H' → ¬Con H') <| by
    -- It does not matter in which order `H' ⊆ K` and `H ⊆ H'` are assumed.
    simp only [IsStronglyInconsistent, Finset.mem_powerset]
    exact and_congr_right fun _ ↦ ⟨fun h H' h₁ h₂ ↦ h H' h₂ h₁, fun h H' h₁ h₂ ↦ h H' h₂ h₁⟩

/-- Being a minimal strongly inconsistent subset is decidable, by checking all proper subsets. -/
instance decidableMemMinStronglyInconsistent : Decidable (M ∈ minStronglyInconsistent Con K) :=
  decidable_of_iff
    (IsStronglyInconsistent Con K M ∧ ∀ H ∈ M.ssubsets, ¬IsStronglyInconsistent Con K H) <| by
    -- A set is minimal with a property iff no proper subset has it.
    simp only [mem_minStronglyInconsistent, minimal_iff_forall_lt, Finset.mem_ssubsets]

/-- The minimal inconsistent subsets as a computable finite set. Used to compute the values of
inconsistency measures. -/
theorem coe_filter_minInconsistent :
    (K.powerset.filter (· ∈ minInconsistent Con K) : Set (Finset α)) = minInconsistent Con K := by
  -- All minimal inconsistent subsets are subsets of `K`.
  ext M
  simpa using fun hM : M ∈ minInconsistent Con K ↦ (mem_minInconsistent.1 hM).prop.1

end Decidable

end Inconsistency

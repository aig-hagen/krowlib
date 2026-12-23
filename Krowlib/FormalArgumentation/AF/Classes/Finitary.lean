/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Classes.Finite
public import Krowlib.FormalArgumentation.AF.Semantics.Admissible
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.Choose
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order

/-!
# Finitary argumentation frameworks

## Main definitions

* `AF.IsFinitary F`: every argument of `F` has only finitely many attackers.
  Dung (1995), Definition 27.

## Main results

* `AF.IsFinite.isFinitary`: every finite AF is finitary.
* `AF.IsFinitary.ωScottContinuous_defended`: in a finitary AF the characteristic function is
  ω-continuous. Dung (1995), Lemma 28.

## Implementation notes

ω-continuity is Mathlib's `OmegaCompletePartialOrder.ωScottContinuous` for the complete lattice
`Set U`: `Γ` is monotone and maps the union of an increasing sequence `S₀ ⊆ S₁ ⊆ ⋯` to the union
of the `Γ(Sᵢ)`.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
-/

@[expose] public section

open Set OmegaCompletePartialOrder

namespace AF

variable {U : Type*} (F : AF U)

/-- `F` is finitary: for each argument `a`, there are only finitely many arguments that attack
`a`. Dung (1995), Definition 27. -/
def IsFinitary : Prop := ∀ a ∈ F.args, {b | F.Attacks b a}.Finite

variable {F}

/-- Every finite AF is finitary: the attackers of an argument are among the finitely many
arguments. -/
theorem IsFinite.isFinitary (hfin : F.IsFinite) : F.IsFinitary :=
  -- Every attacker is an argument.
  fun _ _ ↦ hfin.subset fun _ hba ↦ (F.att_subset hba).1

/-- If `F` is finitary, then its characteristic function `Γ` is ω-continuous.
Dung (1995), Lemma 28. -/
theorem IsFinitary.ωScottContinuous_defended (hfin : F.IsFinitary) :
    ωScottContinuous (Γ_{F}) := by
  -- `Γ` is monotone (Lemma 19); it remains to show `Γ(⋃ᵢ Sᵢ) = ⋃ᵢ Γ(Sᵢ)` for an increasing
  -- sequence `S₀ ⊆ S₁ ⊆ ⋯`.
  refine ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ ↦ defended_mono, fun c ↦ ?_⟩
  -- In `Set U`, the supremum of the sequence is the union of its members.
  change Γ_{F} (⋃ i, c i) = ⋃ i, Γ_{F} (c i)
  apply Subset.antisymm
  · -- "⊆": let `a ∈ Γ(S)`, where `S = ⋃ᵢ Sᵢ`.
    rintro a ⟨ha, hdef⟩
    -- Each of the finitely many attackers `b` of `a` is attacked by some `Sᵢ`; choose that `i`.
    have hatt : ∀ b ∈ {b | F.Attacks b a}, ∃ i, b ∈ (c i)⁺_F := by
      intro b hba
      obtain ⟨d, hd, hdb⟩ := hdef b hba
      obtain ⟨i, hi⟩ := mem_iUnion.1 hd
      exact ⟨i, d, hi, hdb⟩
    choose! idx hidx using hatt
    -- So there exists a number `m` beyond all these indices, and `a ∈ Γ(Sₘ)`.
    obtain ⟨m, hm⟩ := ((hfin a ha).image idx).bddAbove
    refine mem_iUnion.2 ⟨m, ha, fun b hba ↦ ?_⟩
    -- An attacker `b` is attacked by `S_idx(b) ⊆ Sₘ`.
    exact attacked_mono (c.monotone (hm ⟨b, hba, rfl⟩)) (hidx b hba)
  · -- "⊇": each `Sᵢ ⊆ S`, so `Γ(Sᵢ) ⊆ Γ(S)` by monotonicity.
    exact iUnion_subset fun i ↦ defended_mono (subset_iUnion (fun i ↦ c i) i)

/-! ### Compactness -/

/-- For `f : U → Bool`, the condition `f a = v` on a single argument is closed in the product
topology, as `Bool` is discrete. Used for `AF.isClosed_isConflictFree`,
`AF.IsFinitary.isClosed_isAdmissible` and `AF.IsFinitary.exists_maximalFor_range`. -/
theorem isClosed_coord (a : U) (v : Bool) : IsClosed {f : U → Bool | f a = v} :=
  -- The preimage of `{v}` under the projection to the coordinate `a`.
  (isClosed_discrete ({v} : Set Bool)).preimage
    (continuous_apply a : Continuous fun f : U → Bool ↦ f a)

/-- The sets of arguments `{a | f a = true}` with `f : U → Bool` that are conflict-free in `F` form
a closed set in the product topology. Used for `AF.IsFinitary.isClosed_isAdmissible` and
`AF.IsFinitary.exists_isStage`. -/
theorem isClosed_isConflictFree :
    IsClosed {f : U → Bool | F.IsConflictFree {a | f a = true}} := by
  -- Conflict-freeness consists of conditions on one or two arguments each.
  have h : {f : U → Bool | F.IsConflictFree {a | f a = true}} =
      (⋂ a ∈ F.argsᶜ, {f | f a = false}) ∩
        ⋂ a, ⋂ b, ⋂ (_ : F.Attacks a b), ({f | f a = false} ∪ {f | f b = false}) := by
    ext f
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨hsub, hcf⟩
      refine ⟨fun a ha ↦ ?_, fun a b hab ↦ ?_⟩
      · -- Arguments outside `F` are not in the set.
        by_contra h
        exact ha (hsub (by simpa using h))
      · -- No attack inside the set.
        by_contra h
        push Not at h
        exact hcf a (by simpa using h.1) b (by simpa using h.2) hab
    · rintro ⟨hsub, hcf⟩
      refine ⟨fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩
      · by_contra h
        simp_all
      · rcases hcf a b hab with h | h <;> simp_all
  rw [h]
  -- Each condition `f a = false` is closed, as `Bool` is discrete.
  exact (isClosed_biInter fun a _ ↦ isClosed_coord a _).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
      (isClosed_coord a _).union
        (isClosed_coord b _))

/-- In a finitary AF, every argument has only finitely many attackers; outside `F.args` it has
none. Used for `AF.IsFinitary.isClosed_isAdmissible` and `AF.IsFinitary.exists_maximalFor_range`. -/
theorem IsFinitary.finite_attackers (hfin : F.IsFinitary) (a : U) : {b | F.Attacks b a}.Finite := by
  by_cases ha : a ∈ F.args
  · -- Case `a ∈ F.args`: by definition.
    exact hfin a ha
  · -- Case `a ∉ F.args`: attacks are between arguments.
    exact finite_empty.subset fun b hba ↦ (ha (F.att_subset (show F.Attacks b a from hba)).2).elim

/-- In a finitary AF, the sets of arguments `{a | f a = true}` with `f : U → Bool` that are
admissible form a closed set in the product topology. Used for `AF.IsFinitary.exists_isSemiStable`.
-/
theorem IsFinitary.isClosed_isAdmissible (hfin : F.IsFinitary) :
    IsClosed {f : U → Bool | F.IsAdmissible {a | f a = true}} := by
  -- Besides conflict-freeness: if `a` is in the set and `b` attacks `a`, then one of the finitely
  -- many attackers of `b` is in the set.
  have h : {f : U → Bool | F.IsAdmissible {a | f a = true}} =
      {f | F.IsConflictFree {a | f a = true}} ∩
        ⋂ a, ⋂ b, ⋂ (_ : F.Attacks b a),
          ({f | f a = false} ∪ ⋃ d ∈ {d | F.Attacks d b}, {f | f d = true}) := by
    ext f
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hcf, hdef⟩
      refine ⟨hcf, fun a b hba ↦ ?_⟩
      -- If `f a = true`, then `a` is defended against `b`.
      cases hfa : f a
      · exact Or.inl rfl
      · obtain ⟨d, hd, hdb⟩ := hdef a hfa b hba
        exact Or.inr ⟨d, hdb, hd⟩
    · rintro ⟨hcf, hdef⟩
      refine ⟨hcf, fun a ha b hba ↦ ?_⟩
      rcases hdef a b hba with h | ⟨d, hdb, hd⟩
      · simp_all
      · exact ⟨d, hd, hdb⟩
  rw [h]
  exact isClosed_isConflictFree.inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
      (isClosed_coord a _).union
        ((hfin.finite_attackers b).isClosed_biUnion fun d _ ↦
          isClosed_coord d _))

/-- Let `F` be finitary, and `P` a property of sets of arguments that is closed in the product
topology, where `f : U → Bool` stands for the set `{a | f a = true}`. If some set has `P`, then
some set with `P` has a maximal range among them. Used for `AF.IsFinitary.exists_isSemiStable` and
`AF.IsFinitary.exists_isStage`. -/
theorem IsFinitary.exists_maximalFor_range (hfin : F.IsFinitary) {P : Set U → Prop}
    (hP : IsClosed {f : U → Bool | P {a | f a = true}}) (hne : ∃ S, P S) :
    ∃ E, MaximalFor P F.range E := by
  classical
  -- By Zorn's lemma applied to the ranges of sets with `P`, it suffices that every chain `c` of
  -- such ranges has an upper bound.
  suffices h : ∀ c ⊆ {R | ∃ S, P S ∧ S⊕_F = R}, IsChain (· ⊆ ·) c →
      ∃ ub ∈ {R | ∃ S, P S ∧ S⊕_F = R}, ∀ R ∈ c, R ⊆ ub by
    obtain ⟨R, ⟨E, hE, rfl⟩, hmax⟩ := zorn_subset _ h
    exact ⟨E, hE, fun S hS hES ↦ hmax ⟨S, hS, rfl⟩ hES⟩
  intro c hc hchain
  -- Whether `x` is in the range depends only on `x` and its finitely many attackers, so it is a
  -- closed condition.
  have hclosed : ∀ x, IsClosed {f : U → Bool | x ∈ {a | f a = true}⊕_F} := by
    intro x
    have h : {f : U → Bool | x ∈ {a | f a = true}⊕_F} =
        {f | f x = true} ∪ ⋃ b ∈ {b | F.Attacks b x}, {f | f b = true} := by
      ext f
      simp only [range, attacked, mem_ofPred_eq, mem_union, mem_iUnion, exists_prop]
      exact or_congr_right ⟨fun ⟨b, hb, hbx⟩ ↦ ⟨b, hbx, hb⟩, fun ⟨b, hbx, hb⟩ ↦ ⟨b, hb, hbx⟩⟩
    rw [h]
    exact (isClosed_coord x _).union
      ((hfin.finite_attackers x).isClosed_biUnion fun b _ ↦
        isClosed_coord b _)
  -- The condition on `f` that `x ∈ ⋃₀ c` is in the range of `{a | f a = true}`; it is closed.
  let t : U → Set (U → Bool) := fun x ↦ {f | x ∈ ⋃₀ c → x ∈ {a | f a = true}⊕_F}
  have htc : ∀ x, IsClosed (t x) := by
    intro x
    by_cases hx : x ∈ ⋃₀ c
    · simpa only [t, hx, true_imp_iff] using hclosed x
    · simp only [t, hx, false_imp_iff, ofPred_true, isClosed_univ]
  -- Finitely many of these conditions hold together for some `f` with `P`.
  have hst : ∀ u : Finset U, ({f : U → Bool | P {a | f a = true}} ∩ ⋂ x ∈ u, t x).Nonempty := by
    intro u
    -- The members of `u` in `⋃₀ c` lie in a single member `S⊕` of the chain, as `c` is a chain. If
    -- `c` is empty, any set with `P` will do.
    obtain ⟨S, hS, hSu⟩ : ∃ S, P S ∧ ∀ x ∈ u, x ∈ ⋃₀ c → x ∈ S⊕_F := by
      rcases c.eq_empty_or_nonempty with rfl | hcne
      · obtain ⟨S, hS⟩ := hne
        exact ⟨S, hS, by simp⟩
      · obtain ⟨R, hR, hsub⟩ := hchain.directedOn.exists_mem_subset_of_finset_subset_biUnion
          (f := id) hcne (s := u.filter (· ∈ ⋃₀ c)) fun x hx ↦ by
            simpa [sUnion_eq_biUnion] using (Finset.mem_filter.1 hx).2
        obtain ⟨S, hS, rfl⟩ := hc hR
        exact ⟨S, hS, fun x hx hxc ↦ hsub (Finset.mem_filter.2 ⟨hx, hxc⟩)⟩
    -- Take `f` to be the indicator of `S`.
    refine ⟨fun a ↦ decide (a ∈ S), ?_, ?_⟩
    · simpa only [mem_ofPred_eq, decide_eq_true_eq, ofPred_mem_eq] using hS
    · simp only [mem_iInter]
      intro x hx hxc
      simpa only [mem_ofPred_eq, decide_eq_true_eq, ofPred_mem_eq] using hSu x hx hxc
  -- By compactness of `U → Bool`, all of them hold together for some `f` with `P`; the range of
  -- `{a | f a = true}` is the upper bound.
  obtain ⟨f, hf, hfc⟩ := hP.isCompact.inter_iInter_nonempty t htc hst
  exact ⟨_, ⟨_, hf, rfl⟩, fun R hR x hx ↦ mem_iInter.1 hfc x ⟨R, hR, hx⟩⟩

end AF

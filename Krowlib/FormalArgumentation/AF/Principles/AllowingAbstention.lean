/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Classes.Finitary
public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Principles.Admissibility
public import Krowlib.FormalArgumentation.AF.Semantics.Relations

/-!
# The allowing abstention principle

If an argument is accepted by one extension and rejected by another one, then some extension leaves
it undecided.

## Main definitions

* `AF.Semantics.AllowingAbstention σ`: if `a` belongs to an extension and is attacked by an
  extension, then some extension neither contains nor attacks `a`.
  van der Torre, Vesic (2018), Principle 12.

## Main results

* `AF.Semantics.allowingAbstention_of_subsingleton`: every semantics with conflict-free extensions,
  and at most one for each framework, satisfies allowing abstention.
* Complete, grounded, ideal, admissible and strongly admissible semantics satisfy allowing
  abstention, and so does eager semantics on finitary frameworks.
  van der Torre, Vesic (2018), Table 2.
* Preferred, stable, semi-stable, naive and stage semantics do not satisfy allowing abstention.
  van der Torre, Vesic (2018), Table 2.

## Implementation notes

A framework without semi-stable extensions has more than one eager extension, and eager semantics
can violate allowing abstention on it. So the result for eager semantics is stated for finitary
frameworks; its proof only needs that a semi-stable extension exists. The counterexample is in
`KrowlibTest.FormalArgumentation.AF.Principles.AllowingAbstention`.

## References

* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
-/

@[expose] public section

open Set

namespace AF.Semantics

variable {U : Type*} (σ : Semantics U)

/-! ### Definition -/

/-- `σ` satisfies the allowing abstention principle: if an argument `a` belongs to some extension
and is attacked by some extension, then there is an extension that neither contains nor attacks `a`.
van der Torre, Vesic (2018), Principle 12. -/
def AllowingAbstention : Prop :=
  ∀ F, ∀ a, (∃ E₁ ∈ σ F, a ∈ E₁) → (∃ E₂ ∈ σ F, a ∈ E₂⁺_F) → ∃ E₃ ∈ σ F, a ∉ E₃⊕_F

variable {σ}

/-! ### Semantics satisfying allowing abstention -/

/-- If the extensions of `σ` are conflict-free and every framework has at most one, then `σ`
satisfies allowing abstention. Used for grounded and ideal semantics. -/
theorem allowingAbstention_of_subsingleton (hcf : σ.ConflictFreeness)
    (h : ∀ F, (σ F).Subsingleton) : σ.AllowingAbstention := by
  rintro F a ⟨E, hE, ha⟩ ⟨E', hE', b, hb, hba⟩
  -- The two extensions are equal, so `b` and `a` are a conflict inside `E`.
  obtain rfl := h F hE hE'
  exact ((hcf F E hE).not_attacks b hb a ha hba).elim

/-- Admissible semantics satisfies allowing abstention. -/
theorem admissible_allowingAbstention : (admissible : Semantics U).AllowingAbstention :=
  -- The empty set is admissible and has an empty range.
  fun _ _ _ _ ↦ ⟨∅, isAdmissible_empty, by simp⟩

/-- Strongly admissible semantics satisfies allowing abstention. -/
theorem stronglyAdmissible_allowingAbstention :
    (stronglyAdmissible : Semantics U).AllowingAbstention :=
  -- The empty set is strongly admissible and has an empty range.
  fun _ _ _ _ ↦ ⟨∅, ⟨empty_subset _, by simp⟩, by simp⟩

/-- Grounded semantics satisfies allowing abstention. van der Torre, Vesic (2018), Table 2. -/
theorem grounded_allowingAbstention : (grounded : Semantics U).AllowingAbstention :=
  -- The grounded extension is unique.
  allowingAbstention_of_subsingleton grounded_admissibility.conflictFreeness
    fun _ _ h₁ _ h₂ ↦ h₁.unique h₂

/-- Ideal semantics satisfies allowing abstention. van der Torre, Vesic (2018), Table 2. -/
theorem ideal_allowingAbstention : (ideal : Semantics U).AllowingAbstention :=
  -- The ideal extension is unique.
  allowingAbstention_of_subsingleton ideal_admissibility.conflictFreeness
    fun _ _ h₁ _ h₂ ↦ h₁.unique h₂

/-- Complete semantics satisfies allowing abstention. van der Torre, Vesic (2018), Table 2. -/
theorem complete_allowingAbstention : (complete : Semantics U).AllowingAbstention := by
  rintro F a ⟨E₁, hE₁, ha⟩ ⟨E₂, hE₂, b, hb, hba⟩
  -- The grounded extension `G` is complete, and contained in both `E₁` and `E₂`.
  obtain ⟨G, hG⟩ := F.exists_isGrounded
  refine ⟨G, hG.isComplete, ?_⟩
  rintro (haG | ⟨c, hc, hca⟩)
  · -- Case `a ∈ G`: then `a ∈ E₂`, but `E₂` attacks `a`.
    exact hE₂.isAdmissible.isConflictFree.not_attacks b hb a (hG.subset_of_isComplete hE₂ haG) hba
  · -- Case `G` attacks `a`: then so does `E₁`, but `a ∈ E₁`.
    exact hE₁.isAdmissible.isConflictFree.not_attacks c (hG.subset_of_isComplete hE₁ hc) a ha hca

/-- Eager semantics satisfies allowing abstention on finitary frameworks.
van der Torre, Vesic (2018), Table 2.

Note: van der Torre and Vesic only consider finite frameworks. For infinite frameworks that are not
finitary the statement can fail, see the implementation notes. -/
theorem eager_allowingAbstention_of_isFinitary {F : AF U} {a : U} (hfin : F.IsFinitary)
    (h₁ : ∃ E₁ ∈ eager F, a ∈ E₁) (h₂ : ∃ E₂ ∈ eager F, a ∈ E₂⁺_F) :
    ∃ E₃ ∈ eager F, a ∉ E₃⊕_F := by
  obtain ⟨E, hE, ha⟩ := h₁
  obtain ⟨E', hE', b, hb, hba⟩ := h₂
  -- The eager extension of `F` is unique, so `b` and `a` are a conflict inside `E`.
  obtain rfl := hfin.existsUnique_isEager.unique hE hE'
  exact (hE.isAdmissible.isConflictFree.not_attacks b hb a ha hba).elim

/-! ### Semantics violating allowing abstention

In all cases the counterexample is `0 ⇄ 1`, with the two extensions `{0}` and `{1}`. -/

/-- Preferred semantics does not satisfy allowing abstention. van der Torre, Vesic (2018), Table 2.
-/
theorem preferred_not_allowingAbstention :
    ¬(preferred : Semantics (Fin 2)).AllowingAbstention := by
  intro h
  -- The mutual attack `0 ⇄ 1`.
  let F : AF (Fin 2) := AF({0, 1}, {(0, 1), (1, 0)})
  -- Its preferred extensions are `{0}` and `{1}`, so none leaves `0` undecided.
  have h₀ : F.IsPreferred {0} := by decide
  have h₁ : F.IsPreferred {1} := by decide
  have hnone : ¬∃ E, F.IsPreferred E ∧ 0 ∉ E⊕_F := by decide
  -- Allowing abstention contradicts `hnone`.
  exact hnone (h F 0 ⟨{0}, h₀, rfl⟩ ⟨{1}, h₁, by decide⟩)

/-- Stable semantics does not satisfy allowing abstention. van der Torre, Vesic (2018), Table 2. -/
theorem stable_not_allowingAbstention : ¬(stable : Semantics (Fin 2)).AllowingAbstention := by
  intro h
  -- The mutual attack `0 ⇄ 1`.
  let F : AF (Fin 2) := AF({0, 1}, {(0, 1), (1, 0)})
  -- Its stable extensions are `{0}` and `{1}`, so none leaves `0` undecided.
  have h₀ : F.IsStable {0} := by decide
  have h₁ : F.IsStable {1} := by decide
  have hnone : ¬∃ E, F.IsStable E ∧ 0 ∉ E⊕_F := by decide
  -- Allowing abstention contradicts `hnone`.
  exact hnone (h F 0 ⟨{0}, h₀, rfl⟩ ⟨{1}, h₁, by decide⟩)

/-- Semi-stable semantics does not satisfy allowing abstention. van der Torre, Vesic (2018), Table
2. -/
theorem semiStable_not_allowingAbstention :
    ¬(semiStable : Semantics (Fin 2)).AllowingAbstention := by
  intro h
  -- The mutual attack `0 ⇄ 1`.
  let F : AF (Fin 2) := AF({0, 1}, {(0, 1), (1, 0)})
  -- Its semi-stable extensions are `{0}` and `{1}`, so none leaves `0` undecided.
  have h₀ : F.IsSemiStable {0} := by decide
  have h₁ : F.IsSemiStable {1} := by decide
  have hnone : ¬∃ E, F.IsSemiStable E ∧ 0 ∉ E⊕_F := by decide
  -- Allowing abstention contradicts `hnone`.
  exact hnone (h F 0 ⟨{0}, h₀, rfl⟩ ⟨{1}, h₁, by decide⟩)

/-- Naive semantics does not satisfy allowing abstention. van der Torre, Vesic (2018), Table 2 and
Figure 6. -/
theorem naive_not_allowingAbstention : ¬(naive : Semantics (Fin 2)).AllowingAbstention := by
  intro h
  -- The mutual attack `0 ⇄ 1`.
  let F : AF (Fin 2) := AF({0, 1}, {(0, 1), (1, 0)})
  -- Its naive extensions are `{0}` and `{1}`, so none leaves `0` undecided.
  have h₀ : F.IsNaive {0} := by decide
  have h₁ : F.IsNaive {1} := by decide
  have hnone : ¬∃ E, F.IsNaive E ∧ 0 ∉ E⊕_F := by decide
  -- Allowing abstention contradicts `hnone`.
  exact hnone (h F 0 ⟨{0}, h₀, rfl⟩ ⟨{1}, h₁, by decide⟩)

/-- Stage semantics does not satisfy allowing abstention. van der Torre, Vesic (2018), Table 2. -/
theorem stage_not_allowingAbstention : ¬(stage : Semantics (Fin 2)).AllowingAbstention := by
  intro h
  -- The mutual attack `0 ⇄ 1`.
  let F : AF (Fin 2) := AF({0, 1}, {(0, 1), (1, 0)})
  -- Its stage extensions are `{0}` and `{1}`, so none leaves `0` undecided.
  have h₀ : F.IsStage {0} := by decide
  have h₁ : F.IsStage {1} := by decide
  have hnone : ¬∃ E, F.IsStage E ∧ 0 ∉ E⊕_F := by decide
  -- Allowing abstention contradicts `hnone`.
  exact hnone (h F 0 ⟨{0}, h₀, rfl⟩ ⟨{1}, h₁, by decide⟩)

end AF.Semantics

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Semantics.Relations

/-!
# The I-maximality principle

## Main definitions

* `AF.Semantics.IMaximality σ`: no extension is a proper subset of another one.
  van der Torre, Vesic (2018), Principle 11.

## Main results

* `AF.Semantics.iMaximality_of_subsingleton`: a semantics with at most one extension per framework
  satisfies I-maximality.
* `AF.Semantics.IMaximality.of_le`: I-maximality carries over to every semantics with fewer
  extensions.
* Grounded, preferred, stable, semi-stable, naive, stage, ideal and eager semantics satisfy
  I-maximality. Baroni, Giacomin (2007), Table 1; for naive, stage and eager semantics
  van der Torre, Vesic (2018), Table 2.
* `AF.Semantics.complete_not_iMaximality`: complete semantics does not satisfy I-maximality.
  Baroni, Giacomin (2007), Table 1.
* `AF.Semantics.admissible_not_iMaximality`: admissible semantics does not satisfy I-maximality.
* `AF.Semantics.stronglyAdmissible_not_iMaximality`: strongly admissible semantics does not satisfy
  I-maximality.

## References

* P. Baroni, M. Giacomin, *On principle-based evaluation of extension-based argumentation
  semantics*, Artificial Intelligence 171 (2007).
* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
-/

@[expose] public section

open Set

namespace AF.Semantics

variable {U : Type*} (σ : Semantics U)

/-! ### Definition -/

/-- `σ` satisfies the I-maximality principle: if an extension is contained in another one, the two
are equal. van der Torre, Vesic (2018), Principle 11; Baroni, Giacomin (2007), Definition 9. -/
def IMaximality : Prop := ∀ F, ∀ E₁ ∈ σ F, ∀ E₂ ∈ σ F, E₁ ⊆ E₂ → E₁ = E₂

variable {σ}

/-! ### Semantics satisfying I-maximality -/

/-- Every semantics with at most one extension per framework satisfies I-maximality. This is used
for grounded and ideal semantics. -/
theorem iMaximality_of_subsingleton (h : ∀ F, (σ F).Subsingleton) : σ.IMaximality :=
  fun F _ hE₁ _ hE₂ _ ↦ h F hE₁ hE₂

/-- If every `σ`-extension is a `τ`-extension and `τ` satisfies I-maximality, then so does `σ`. -/
theorem IMaximality.of_le {τ : Semantics U} (hτ : τ.IMaximality) (h : σ ≤ τ) :
    σ.IMaximality :=
  fun F E₁ hE₁ E₂ hE₂ ↦ hτ F E₁ (h F hE₁) E₂ (h F hE₂)

/-- Grounded semantics satisfies I-maximality. Baroni, Giacomin (2007), Table 1. -/
theorem grounded_iMaximality : (grounded : Semantics U).IMaximality :=
  iMaximality_of_subsingleton fun _ _ h₁ _ h₂ ↦ h₁.unique h₂

/-- Preferred semantics satisfies I-maximality. Baroni, Giacomin (2007), Table 1. -/
theorem preferred_iMaximality : (preferred : Semantics U).IMaximality :=
  -- Preferred extensions are maximal admissible sets, so none is a proper subset of another one.
  fun _ _ hE₁ _ hE₂ hsub ↦ hsub.antisymm (hE₁.le_of_ge (IsPreferred.isAdmissible hE₂) hsub)

/-- Semi-stable semantics satisfies I-maximality. Baroni, Giacomin (2007), Table 1. -/
theorem semiStable_iMaximality : (semiStable : Semantics U).IMaximality :=
  preferred_iMaximality.of_le semiStable_le_preferred

/-- Stable semantics satisfies I-maximality. Baroni, Giacomin (2007), Table 1. -/
theorem stable_iMaximality : (stable : Semantics U).IMaximality :=
  semiStable_iMaximality.of_le stable_le_semiStable

/-- Naive semantics satisfies I-maximality. van der Torre, Vesic (2018), Table 2. -/
theorem naive_iMaximality : (naive : Semantics U).IMaximality :=
  -- Naive extensions are maximal conflict-free sets, so none is a proper subset of another one.
  fun _ _ hE₁ _ hE₂ hsub ↦ hsub.antisymm (hE₁.le_of_ge (IsNaive.isConflictFree hE₂) hsub)

/-- Stage semantics satisfies I-maximality. van der Torre, Vesic (2018), Table 2. -/
theorem stage_iMaximality : (stage : Semantics U).IMaximality :=
  naive_iMaximality.of_le stage_le_naive

/-- Ideal semantics satisfies I-maximality. Baroni, Giacomin (2007), Table 1. -/
theorem ideal_iMaximality : (ideal : Semantics U).IMaximality :=
  iMaximality_of_subsingleton fun _ _ h₁ _ h₂ ↦ h₁.unique h₂

/-- Eager semantics satisfies I-maximality. van der Torre, Vesic (2018), Table 2.

The paper argues that there is only one eager extension. An infinite framework can have several, so
the proof uses that they are maximal. -/
theorem eager_iMaximality : (eager : Semantics U).IMaximality :=
  -- Eager extensions are maximal sets with the same property, so none is a proper subset of another
  -- one.
  fun F _ (hE₁ : F.IsEager _) _ (hE₂ : F.IsEager _) hsub ↦
    hsub.antisymm (hE₁.le_of_ge hE₂.prop hsub)

/-! ### Complete, admissible and strongly admissible semantics -/

/-- Complete semantics does not satisfy I-maximality: in `0 ⇄ 1`, both `∅` and `{0}` are complete.
Baroni, Giacomin (2007), Table 1.

The papers give no counterexample. -/
theorem complete_not_iMaximality : ¬(complete : Semantics (Fin 2)).IMaximality := by
  intro h
  -- The mutual attack `0 ⇄ 1`.
  let F : AF (Fin 2) := AF({0, 1}, {(0, 1), (1, 0)})
  have hempty : F.IsComplete ∅ := by decide
  have hzero : F.IsComplete {0} := by decide
  -- I-maximality yields the contradiction `∅ = {0}`.
  exact (singleton_nonempty 0).ne_empty (h _ ∅ hempty {0} hzero (empty_subset _)).symm

/-- Admissible semantics does not satisfy I-maximality: otherwise complete semantics would satisfy
it too, since complete extensions are admissible. -/
theorem admissible_not_iMaximality : ¬(admissible : Semantics (Fin 2)).IMaximality :=
  fun h ↦ complete_not_iMaximality (h.of_le complete_le_admissible)

/-- Strongly admissible semantics does not satisfy I-maximality: for a single unattacked argument
`0`, both `∅` and `{0}` are strongly admissible. -/
theorem stronglyAdmissible_not_iMaximality :
    ¬(stronglyAdmissible : Semantics (Fin 1)).IMaximality := by
  intro h
  -- A single argument `0` without attacks.
  let F : AF (Fin 1) := AF({0}, ∅)
  have hempty : F.IsStronglyAdmissible ∅ := by decide
  have hzero : F.IsStronglyAdmissible {0} := by decide
  -- I-maximality yields the contradiction `∅ = {0}`.
  exact (singleton_nonempty 0).ne_empty (h _ ∅ hempty {0} hzero (empty_subset _)).symm

end AF.Semantics

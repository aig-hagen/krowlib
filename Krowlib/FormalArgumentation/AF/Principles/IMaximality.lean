/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Basic

/-!
# The I-maximality principle

## Main definitions

* `AF.Semantics.IMaximality σ`: no extension is a proper subset of another one.
  van der Torre, Vesic (2018), Principle 11.

## Main results

* `AF.Semantics.iMaximality_of_subsingleton`: a semantics with at most one extension per framework
  satisfies I-maximality. van der Torre, Vesic (2018), p. 814.
* `AF.Semantics.IMaximality.of_subset`: I-maximality carries over to every semantics with fewer
  extensions.
* Grounded, preferred, stable and semi-stable semantics satisfy I-maximality.
  van der Torre, Vesic (2018), Table 2.
* `AF.Semantics.complete_not_iMaximality`: complete semantics does not satisfy I-maximality.
  van der Torre, Vesic (2018), Table 2.
* `AF.Semantics.admissible_not_iMaximality`: admissible semantics does not satisfy I-maximality.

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

/-- Every semantics with at most one extension per framework satisfies I-maximality.
van der Torre, Vesic (2018), p. 814; Baroni, Giacomin (2007), Section 3.1 (p. 679).

Deviation: the papers state this for semantics with exactly one extension per framework; here there
may also be none. -/
theorem iMaximality_of_subsingleton (h : ∀ F, (σ F).Subsingleton) : σ.IMaximality :=
  fun F _ hE₁ _ hE₂ _ ↦ h F hE₁ hE₂

/-- If every `σ`-extension is a `τ`-extension and `τ` satisfies I-maximality, then so does `σ`. -/
theorem IMaximality.of_subset {τ : Semantics U} (hτ : τ.IMaximality) (h : ∀ F, σ F ⊆ τ F) :
    σ.IMaximality :=
  fun F E₁ hE₁ E₂ hE₂ ↦ hτ F E₁ (h F hE₁) E₂ (h F hE₂)

/-- Grounded semantics satisfies I-maximality. van der Torre, Vesic (2018), Table 2. -/
theorem grounded_iMaximality : (grounded : Semantics U).IMaximality :=
  iMaximality_of_subsingleton fun _ _ h₁ _ h₂ ↦ h₁.unique h₂

/-- Preferred semantics satisfies I-maximality. van der Torre, Vesic (2018), Table 2. -/
theorem preferred_iMaximality : (preferred : Semantics U).IMaximality :=
  -- Preferred extensions are maximal admissible sets, so none is a proper subset of another one.
  fun _ _ hE₁ _ hE₂ hsub ↦ hsub.antisymm (hE₁.le_of_ge (IsPreferred.isAdmissible hE₂) hsub)

/-- Stable semantics satisfies I-maximality. van der Torre, Vesic (2018), Table 2. -/
theorem stable_iMaximality : (stable : Semantics U).IMaximality :=
  preferred_iMaximality.of_subset fun _ _ hst ↦ hst.isPreferred

/-- Semi-stable semantics satisfies I-maximality. van der Torre, Vesic (2018), Table 2. -/
theorem semiStable_iMaximality : (semiStable : Semantics U).IMaximality :=
  preferred_iMaximality.of_subset fun _ _ hss ↦ hss.isPreferred

/-! ### Complete and admissible semantics -/

/-- Complete semantics does not satisfy I-maximality: for two arguments attacking each other, both
`∅` and `{a}` are complete. van der Torre, Vesic (2018), Table 2.

The papers give no counterexample. The universe needs two different elements `a` and `b`. -/
theorem complete_not_iMaximality [Nontrivial U] : ¬(complete : Semantics U).IMaximality := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne U
  -- The framework `a ⇄ b`.
  let F : AF U := ⟨{a, b}, {(a, b), (b, a)}, by simp [insert_subset_iff]⟩
  have hatt : ∀ x y, F.Attacks x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    simp [F, attacks_iff]
  -- `∅` is complete: both arguments are attacked, so it defends neither.
  have hempty : F.IsComplete ∅ := by
    refine ⟨isAdmissible_empty, ?_⟩
    rintro x (rfl | rfl) hdef
    · simpa using hdef b (by simp [hatt])
    · simpa using hdef a (by simp [hatt])
  -- `{a}` is complete: `a` defends itself against `b`, and `b` is not defended against `a`.
  have ha : F.IsComplete {a} := by
    refine ⟨⟨⟨by simp [F], by simp [hatt, hab]⟩, ?_⟩, ?_⟩
    · rintro _ rfl y hy
      obtain rfl : y = b := by simpa [hatt, hab] using hy
      exact ⟨_, rfl, by simp [hatt]⟩
    · rintro x (rfl | rfl) hdef
      · rfl
      · simpa [hatt, hab] using hdef a (by simp [hatt])
  intro h
  exact (singleton_nonempty a).ne_empty (h F ∅ hempty {a} ha (empty_subset _)).symm

/-- Admissible semantics does not satisfy I-maximality: otherwise complete semantics would satisfy
it too, since complete extensions are admissible. -/
theorem admissible_not_iMaximality [Nontrivial U] : ¬(admissible : Semantics U).IMaximality :=
  fun h ↦ complete_not_iMaximality (h.of_subset fun _ _ hco ↦ hco.isAdmissible)

end AF.Semantics

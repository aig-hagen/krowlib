/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Basic
public import Krowlib.FormalArgumentation.AF.Semantics.Isomorphism

/-!
# The language independence principle

The extensions of a framework depend only on its attacks, not on the names of its arguments.

## Main definitions

* `AF.Semantics.LanguageIndependence σ`: isomorphic frameworks have the same extensions, up to the
  isomorphism. van der Torre, Vesic (2018), Principle 1.

## Main results

* `AF.Semantics.languageIndependence_of_image_iff`: it suffices that `m '' S` is an extension of `G`
  iff `S` is an extension of `F`, for every isomorphism `m` from `F` to `G`.
* Admissible, complete, grounded, preferred, stable and semi-stable semantics satisfy language
  independence. van der Torre, Vesic (2018), p. 808.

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

/-- `σ` satisfies the language independence principle: if `m` is an isomorphism from `F` to `G`, the
extensions of `G` are the images under `m` of the extensions of `F`.
van der Torre, Vesic (2018), Principle 1; Baroni, Giacomin (2007), Definition 7.

Deviation: the papers assume `F` and `G` to be finite; here they are arbitrary. Isomorphisms are
defined on all of `U` (see `AF.IsIsomorphism`), which makes no difference here, since extensions are
sets of arguments. -/
def LanguageIndependence : Prop :=
  ∀ (F G : AF U) (m : U → U), IsIsomorphism m F G → σ G = {m '' E | E ∈ σ F}

variable {σ}

/-! ### Semantics satisfying language independence -/

/-- A semantics satisfies language independence if isomorphisms preserve and reflect its
extensions. -/
theorem languageIndependence_of_image_iff
    (h : ∀ (F G : AF U) (m : U → U), IsIsomorphism m F G →
      ∀ S ⊆ F.args, (m '' S ∈ σ G ↔ S ∈ σ F)) :
    σ.LanguageIndependence := by
  intro F G m hm
  ext T
  constructor
  · intro hT
    obtain ⟨S, hS, rfl⟩ := hm.exists_image_eq (σ.subset_args G T hT)
    exact ⟨S, (h F G m hm S hS).1 hT, rfl⟩
  · rintro ⟨S, hS, rfl⟩
    exact (h F G m hm S (σ.subset_args F S hS)).2 hS

/-- Admissible semantics satisfies language independence.

van der Torre, Vesic (2018) do not consider admissible sets as a semantics. -/
theorem admissible_languageIndependence : (admissible : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isAdmissible_image_iff hS

/-- Complete semantics satisfies language independence. van der Torre, Vesic (2018), p. 808. -/
theorem complete_languageIndependence : (complete : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isComplete_image_iff hS

/-- Grounded semantics satisfies language independence. van der Torre, Vesic (2018), p. 808. -/
theorem grounded_languageIndependence : (grounded : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isGrounded_image_iff hS

/-- Preferred semantics satisfies language independence. van der Torre, Vesic (2018), p. 808. -/
theorem preferred_languageIndependence : (preferred : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isPreferred_image_iff hS

/-- Stable semantics satisfies language independence. van der Torre, Vesic (2018), p. 808. -/
theorem stable_languageIndependence : (stable : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isStable_image_iff hS

/-- Semi-stable semantics satisfies language independence. van der Torre, Vesic (2018), p. 808. -/
theorem semiStable_languageIndependence : (semiStable : Semantics U).LanguageIndependence :=
  languageIndependence_of_image_iff fun _ _ _ hm _ hS ↦ hm.isSemiStable_image_iff hS

end AF.Semantics

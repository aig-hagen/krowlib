/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Principles.Directionality
public import Krowlib.FormalArgumentation.AF.Principles.AllowingAbstention

/-!
# Sanity checks for the allowing abstention principle

Eager semantics satisfies allowing abstention on finitary frameworks, but not on all infinite ones.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- Eager semantics violates allowing abstention on infinite frameworks: in the disjoint union of
`noSemiStable` and `0 ⇄ 1`, one eager extension contains `0` and another one contains `1`, but each
contains one of them. -/
theorem eager_not_allowingAbstention :
    ¬(Semantics.eager : Semantics (NoSemiStableArg ⊕ Fin 2)).AllowingAbstention := by
  intro h
  let F := disjSum noSemiStable twoCycle
  have hattacks : ∀ a b, twoCycle.Attacks a b → F.Attacks (.inr a) (.inr b) :=
    fun a b hab ↦ .inr ⟨a, b, hab, rfl⟩
  -- Each of `0` and `1` belongs to an admissible set of `F`, hence to an eager extension, since the
  -- eager extensions are the preferred ones.
  have hex : ∀ a : Fin 2, ∃ E, F.IsEager E ∧ .inr a ∈ E := by
    intro a
    have hadm : ∀ a, twoCycle.IsAdmissible {a} := by decide
    have hadm' := ((disjSum_isIsomorphism_inr noSemiStable twoCycle).isAdmissible_image_iff
      (hadm a).isConflictFree.subset_args).2 (hadm a)
    obtain ⟨E, hE, hpr⟩ := (hadm'.of_restrict
      (disjSum_isolated_inr noSemiStable twoCycle).1).exists_isPreferred_superset
    exact ⟨E, (isEager_iff_isPreferred fun ⟨S, hS⟩ ↦
      disjSum_not_isSemiStable noSemiStable_not_isSemiStable S hS).2 hpr, hE ⟨a, rfl, rfl⟩⟩
  obtain ⟨E₀, hE₀, h₀⟩ := hex 0
  obtain ⟨E₁, hE₁, h₁⟩ := hex 1
  -- So some eager extension should leave `0` undecided.
  obtain ⟨E, hE, hnot⟩ := h F (.inr 0) ⟨E₀, hE₀, h₀⟩
    ⟨E₁, hE₁, .inr 1, h₁, hattacks 1 0 (by decide)⟩
  rcases disjSum_isEager_inter hE with h' | h'
  · -- Case `0 ∈ E`: then `0` is in the range of `E`.
    exact hnot (.inl (h'.superset ⟨0, rfl, rfl⟩).1)
  · -- Case `1 ∈ E`: then `E` attacks `0`.
    exact hnot (.inr ⟨.inr 1, (h'.superset ⟨1, rfl, rfl⟩).1, hattacks 1 0 (by decide)⟩)

end AF.Examples

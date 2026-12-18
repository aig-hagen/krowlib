/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.ALC.Bisimulation

/-!
# Sanity checks for bisimulation in ALC

A loop and a cycle of length two are bisimilar, so ALC cannot tell them apart; a loop and a path
of length one are not bisimilar, witnessed by a concept.
-/

@[expose] public section

namespace ALC.Examples.Bisimulation

open DL

/-- One element with an `r`-loop, for the only role name `()`; there are no concept names. -/
def loop : Interpretation Empty Unit Empty Unit where
  concept := Empty.elim
  role _ _ _ := True
  ind := Empty.elim

/-- Two elements, each the only `r`-successor of the other. -/
def cycle : Interpretation Empty Unit Empty (Fin 2) where
  concept := Empty.elim
  role _ x y := x ≠ y
  ind := Empty.elim

/-- Two elements, where `1` is the only `r`-successor of `0` and has no successor. -/
def path : Interpretation Empty Unit Empty (Fin 2) where
  concept := Empty.elim
  role _ x y := x = 0 ∧ y = 1
  ind := Empty.elim

/-- The relation that relates the element of the loop to both elements of the cycle is a
bisimulation. -/
theorem loop_cycle : IsBisimulation Unit loop cycle fun _ _ ↦ True := by
  -- Check the three conditions of the literature for every pair of elements.
  rw [isBisimulation_iff]
  refine fun x₁ x₂ _ ↦ ⟨fun A ↦ A.elim, fun r y₁ _ ↦ ?_, fun r y₂ _ ↦ ?_⟩
  · -- A step in the loop is matched by the step from `x₂` to the other element `x₂ + 1`.
    have hstep : x₂ ≠ x₂ + 1 := by revert x₂; decide
    exact ⟨x₂ + 1, hstep, trivial⟩
  · -- A step in the cycle is matched by the loop.
    exact ⟨(), trivial, trivial⟩

/-- The loop and the cycle satisfy the same ALC concepts at all of their elements. -/
example (C : Concept Empty Unit Empty) (x : Fin 2) : () ∈ C.ext loop ↔ x ∈ C.ext cycle :=
  -- By invariance under the bisimulation `loop_cycle`.
  C.mem_ext_iff_of_isBisimulation loop_cycle trivial

/-- The element of the loop and the start of the path are not bisimilar: the concept `∃r.∃r.⊤`
(two steps are possible) holds in the loop only. -/
example : ¬Bisimilar Unit loop () path 0 := by
  -- If they were bisimilar, they would agree on `∃r.∃r.⊤`.
  intro h
  have hiff := Concept.mem_ext_iff_of_bisimilar h (∃[()] ∃[()] ⊤)
  -- In the loop, two steps are possible.
  have hloop : () ∈ (∃[()] ∃[()] ⊤ : Concept Empty Unit Empty).ext loop :=
    ⟨(), trivial, (), trivial, trivial⟩
  -- In the path, a first step leads to `y = 1`, and a second step would need `y = 0`.
  obtain ⟨y, ⟨-, hy⟩, z, ⟨hy', -⟩, -⟩ := hiff.1 hloop
  exact absurd (hy.symm.trans hy') (by decide)

end ALC.Examples.Bisimulation

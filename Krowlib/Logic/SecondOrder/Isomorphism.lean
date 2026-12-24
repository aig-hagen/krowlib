/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.SecondOrder.Basic

/-!
# Isomorphism invariance of second-order logic

Isomorphic structures satisfy the same second-order formulas. For first-order logic this is
Mathlib's `FirstOrder.Language.StrongHomClass.realize_boundedFormula`; compare the homomorphism
theorem and Corollary 22D in Enderton (2001), Section 2.2.

## Main definitions

* `SOL.RelAssignment.map g ρ`: the assignment of the images under the bijection `g` of the relations
  that `ρ` assigns.

## Main results

* `SOL.Formula.realize_equiv`: an isomorphism preserves the satisfaction of formulas.
* `SOL.Sentence.realize_congr`: isomorphic structures satisfy the same sentences.

## References

* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press (2001),
  Section 2.2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SOL

universe u v w z z'

variable {L : Language.{u, v}} {α : Type w} {M : Type z} {N : Type z'} {n l : ℕ} {Γ : List ℕ}

namespace RelAssignment

/-- The assignment on `N` that assigns to each relation variable the image under `g : M ≃ N` of its
relation on `M`. -/
def map (g : M ≃ N) (ρ : RelAssignment M Γ) : RelAssignment N Γ :=
  fun l X ↦ {t | g.symm ∘ t ∈ ρ l X}

/-- The image of a tuple is in the image of a relation iff the tuple is in the relation. -/
@[simp] theorem comp_mem_map (g : M ≃ N) (ρ : RelAssignment M Γ) (X : RelVar Γ l)
    (t : Fin l → M) : g ∘ t ∈ ρ.map g l X ↔ t ∈ ρ l X := by
  -- Applying `g` and then its inverse gives back the tuple.
  simp [map, ← Function.comp_assoc]

/-- The image of an extended assignment is the extension of the image. -/
theorem map_cons (g : M ≃ N) (ρ : RelAssignment M Γ) (S : Set (Fin l → M)) :
    (ρ.cons S).map g = (ρ.map g).cons {t | g.symm ∘ t ∈ S} := by
  -- Compare the two assignments on the innermost variable and on the other variables.
  funext k X
  cases X <;> rfl

end RelAssignment

variable [L.Structure M] [L.Structure N]

/-- **Isomorphism invariance**: an isomorphism preserves the satisfaction of second-order formulas,
when it is applied to the assignments of all variables. Enderton (2001), Section 2.2, homomorphism
theorem.

Deviation: Enderton states this for first-order logic, and there also for homomorphisms. -/
theorem Formula.realize_equiv (g : M ≃[L] N) (φ : Formula L α n Γ) (v : α → M) (xs : Fin n → M)
    (ρ : RelAssignment M Γ) :
    φ.Realize (g ∘ v) (g ∘ xs) (ρ.map g.toEquiv) ↔ φ.Realize v xs ρ := by
  -- Induct on the formula.
  induction φ with
  | falsum => exact Iff.rfl
  -- Equality: the isomorphism commutes with terms and is injective.
  | equal t₁ t₂ =>
    simp only [Realize, ← Sum.comp_elim, HomClass.realize_term, EmbeddingLike.apply_eq_iff_eq]
  -- Relation symbols: the isomorphism commutes with terms and preserves relations.
  | rel R ts =>
    simp only [Realize, ← Sum.comp_elim, HomClass.realize_term]
    exact StrongHomClass.map_rel g R _
  -- Relation variables: the isomorphism commutes with terms, and the relations are images.
  | app X ts =>
    simp only [Realize, ← Sum.comp_elim, HomClass.realize_term]
    exact RelAssignment.comp_mem_map g.toEquiv ρ X _
  -- Implication: by the induction hypotheses.
  | imp φ ψ ihφ ihψ => simp only [Realize, ihφ, ihψ]
  -- First-order quantifier: every element of `N` is the image of an element of `M`.
  | all φ ih =>
    simp only [Realize]
    refine g.toEquiv.symm.forall_congr fun y ↦ ?_
    have hy : g (g.toEquiv.symm y) = y := g.toEquiv.apply_symm_apply y
    rw [← ih, Fin.comp_snoc, hy]
  -- Second-order quantifier: every relation on `N` is the image of a relation on `M`.
  | all₂ l φ ih =>
    simp only [Realize]
    constructor
    · -- For a relation `S` on `M`, take its image.
      intro h S
      rw [← ih, RelAssignment.map_cons]
      exact h _
    · -- For a relation `S` on `N`, take its preimage; the image of the preimage is `S`.
      intro h S
      have hS := (ih xs (ρ.cons {t | g ∘ t ∈ S})).2 (h _)
      rw [RelAssignment.map_cons] at hS
      convert hS using 2
      ext t
      -- Applying the inverse of `g` and then `g` gives back the tuple.
      have ht : g ∘ g.toEquiv.symm ∘ t = t := funext fun i ↦ g.toEquiv.apply_symm_apply (t i)
      simp only [Set.mem_ofPred_eq, ht]

/-- Isomorphic structures satisfy the same second-order sentences. Enderton (2001), Corollary 22D.

Deviation: Enderton states this for first-order logic. -/
theorem Sentence.realize_congr (g : M ≃[L] N) (φ : Sentence L) : φ.Realize M ↔ φ.Realize N := by
  -- Sentences have no free variables, so all assignments of the same kind are equal.
  unfold Sentence.Realize
  rw [← Formula.realize_equiv g φ]
  exact iff_of_eq (by congr 1 <;> first | exact Subsingleton.elim _ _ | (funext l X; cases X))

end SOL

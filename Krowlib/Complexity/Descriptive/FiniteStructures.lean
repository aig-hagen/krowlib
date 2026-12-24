/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.SecondOrder.FromFirstOrder
public import Krowlib.Logic.SecondOrder.Isomorphism

/-!
# Problems on finite structures and their definability

Descriptive complexity studies problems whose inputs are finite structures, and asks in which logic
a problem is definable. This file fixes the notion of a problem, and the classes of problems
definable in first-order logic (FO), existential second-order logic (ESO, Σ¹₁) and second-order
logic (SO). Libkin (2004), Sections 2.1 and 7.1; Immerman (1999), Section 1.4.

## Main definitions

* `FinStruct L`: a finite nonempty structure over the signature `L`, with domain `{0, …, n - 1}`.
* `FinStruct.IsoClosed Q`: the problem `Q` is closed under isomorphism.
* `SOL.Sentence.finModels φ`: the problem defined by the sentence `φ`, i.e. its finite models.
* `FinStruct.FO L`, `FinStruct.ESO L`, `FinStruct.SO L`: the problems definable in the three logics.

## Main results

* `FinStruct.isoClosed_of_mem_SO`: definable problems are closed under isomorphism.
* `FinStruct.FO_subset_ESO`, `FinStruct.ESO_subset_SO`.

## Conventions

* Signatures `L`; finite structures `A`, `B`; problems `Q`; sentences `φ`.

## Implementation notes

* A problem is a set of structures on initial segments of `ℕ`, so that the structures over a
  signature form a type of inputs. Libkin (2004), Definition 2.7, requires a problem to be closed
  under isomorphism; here this is a separate property, as in Immerman (1999), Definition 1.24, since
  a machine that reads an encoding of the structure can distinguish isomorphic structures.
* The domain of `A` is the type `A.Dom` and not `Fin A.card` itself, so that the `L`-structure on it
  is found by instance search.
* Domains are nonempty, as for models of theories in Mathlib.

## References

* L. Libkin, *Elements of Finite Model Theory*, Springer (2004).
* N. Immerman, *Descriptive Complexity*, Springer (1999).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v

/-- A finite nonempty structure over the signature `L`, with domain `{0, …, card - 1}`. Libkin
(2004), Definition 2.1.

Deviation: Libkin allows any finite set as domain, see `FinStruct.exists_equiv`. -/
structure FinStruct (L : Language.{u, v}) where
  /-- The number of elements. -/
  card : ℕ
  /-- There is at least one element. -/
  card_pos : 0 < card
  /-- The interpretation of the signature. -/
  str : L.Structure (Fin card)

namespace FinStruct

variable {L : Language.{u, v}}

/-! ### Finite structures -/

/-- The domain of a finite structure. -/
def Dom (A : FinStruct L) : Type := Fin A.card

/-- The `L`-structure on the domain. -/
instance (A : FinStruct L) : L.Structure A.Dom := A.str

/-- The domain is finite. -/
instance (A : FinStruct L) : Fintype A.Dom :=
  -- It is `Fin A.card`.
  inferInstanceAs (Fintype (Fin A.card))

/-- Elements of the domain can be compared. -/
instance (A : FinStruct L) : DecidableEq A.Dom :=
  -- It is `Fin A.card`.
  inferInstanceAs (DecidableEq (Fin A.card))

/-- The domain is nonempty. -/
instance (A : FinStruct L) : Nonempty A.Dom :=
  -- It contains 0.
  ⟨(⟨0, A.card_pos⟩ : Fin A.card)⟩

/-- Every finite nonempty structure is isomorphic to one with domain `{0, …, n - 1}`. So it is no
restriction to consider only these domains. -/
theorem exists_equiv (M : Type*) [L.Structure M] [Finite M] [Nonempty M] :
    ∃ A : FinStruct L, Nonempty (M ≃[L] A.Dom) := by
  -- Number the elements, and transport the structure along the numbering.
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  have hn : 0 < n := Fin.pos (e (Classical.arbitrary M))
  exact ⟨⟨n, hn, e.inducedStructure⟩, ⟨e.inducedStructureEquiv⟩⟩

/-! ### Problems -/

/-- The problem `Q` is closed under isomorphism: with a structure it contains all structures
isomorphic to it. Libkin (2004), Definition 2.7, for Boolean queries; in Immerman (1999),
Definition 1.24, such queries are called order-independent. -/
def IsoClosed (Q : Set (FinStruct L)) : Prop :=
  ∀ ⦃A B : FinStruct L⦄, Nonempty (A.Dom ≃[L] B.Dom) → A ∈ Q → B ∈ Q

end FinStruct

/-- The problem defined by the second-order sentence `φ`: the set of its finite models. Libkin
(2004), Definition 2.7, for Boolean queries. -/
def SOL.Sentence.finModels {L : Language.{u, v}} (φ : SOL.Sentence L) : Set (FinStruct L) :=
  {A | φ.Realize A.Dom}

namespace FinStruct

variable (L : Language.{u, v})

/-- FO: the problems definable by a first-order sentence, in Mathlib's first-order logic. Libkin
(2004), Definition 2.7; Immerman (1999), Definition 1.26. -/
def FO : Set (Set (FinStruct L)) := {Q | ∃ φ : L.Sentence, Q = {A | A.Dom ⊨ φ}}

/-- ESO (Σ¹₁): the problems definable by an existential second-order sentence. Libkin (2004),
Definitions 2.7 and 7.3. -/
def ESO : Set (Set (FinStruct L)) :=
  {Q | ∃ φ : SOL.Sentence L, φ.IsExistential ∧ Q = φ.finModels}

/-- SO: the problems definable by a second-order sentence. Libkin (2004), Definitions 2.7
and 7.1. -/
def SO : Set (Set (FinStruct L)) := {Q | ∃ φ : SOL.Sentence L, Q = φ.finModels}

variable {L}

/-- **Definable problems are closed under isomorphism.** -/
theorem isoClosed_of_mem_SO {Q : Set (FinStruct L)} (hQ : Q ∈ SO L) : IsoClosed Q := by
  -- Isomorphic structures satisfy the same sentences.
  obtain ⟨φ, rfl⟩ := hQ
  rintro A B ⟨g⟩ hA
  exact (φ.realize_congr g).1 hA

/-- ESO is contained in SO. -/
theorem ESO_subset_SO : ESO L ⊆ SO L :=
  -- The same sentence defines the problem.
  fun _ ⟨φ, _, h⟩ ↦ ⟨φ, h⟩

/-- FO is contained in ESO. -/
theorem FO_subset_ESO : FO L ⊆ ESO L := by
  -- Embed the first-order sentence into second-order logic; it has no second-order quantifiers.
  rintro _ ⟨φ, rfl⟩
  refine ⟨SOL.Sentence.ofSentence φ, .firstOrder (SOL.Formula.isFirstOrder_ofBoundedFormula φ), ?_⟩
  -- The embedding preserves the models.
  ext A
  exact (SOL.Sentence.realize_ofSentence φ A.Dom).symm

end FinStruct

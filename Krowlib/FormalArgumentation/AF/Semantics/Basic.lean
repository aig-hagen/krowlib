/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel, Jonas Klein
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Grounded
public import Krowlib.FormalArgumentation.AF.Semantics.Stable

/-!
# Semantics as objects

An extension-based semantics assigns to every argumentation framework its set of extensions.
Treating semantics as values lets acceptance and principles be stated once for all semantics.

## Main definitions

* `AF.Semantics U`: an extension-based argumentation semantics over universe `U`, a function
  assigning to each framework `F` a set of subsets of `F.args`. `σ F` is the set of extensions of
  `F` under `σ`. van der Torre, Vesic (2018), Definition 2.3.
* `AF.Semantics.admissible`, `AF.Semantics.complete`, `AF.Semantics.preferred`,
  `AF.Semantics.grounded`, `AF.Semantics.stable`, `AF.Semantics.semiStable`: the library
  semantics as `AF.Semantics U` values.

## Implementation notes

* `AF.Semantics` is a structure and not just a function, because extensions are required to consist
  of arguments of the framework, as in the source.
* The type fixes one universe `U`. Frameworks that are compared with each other are expected to live
  in the same universe, and invariance under renaming arguments is treated as a principle that a
  semantics may satisfy, not as part of the definition.

## References

* P. Baroni, M. Giacomin, *On principle-based evaluation of extension-based argumentation
  semantics*, Artificial Intelligence 171 (2007).
* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
-/

@[expose] public section

open Set

/-- An extension-based argumentation semantics over universe `U`: assigns to each framework `F`
its set of extensions, which are subsets of the arguments of `F`.
van der Torre, Vesic (2018), Definition 2.3; described informally in Baroni, Giacomin (2007),
Section 2.2.

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
@[ext]
structure AF.Semantics (U : Type*) where
  /-- The set of extensions of a framework, written `σ F`. -/
  extensions : AF U → Set (Set U)
  /-- Extensions are sets of arguments of the framework. -/
  subset_args : ∀ F, ∀ E ∈ extensions F, E ⊆ F.args

/-- `σ F` is the set of extensions of `F` under `σ`. -/
instance {U : Type*} : CoeFun (AF.Semantics U) fun _ ↦ AF U → Set (Set U) :=
  ⟨AF.Semantics.extensions⟩

namespace AF.Semantics

variable {U : Type*} {F : AF U} {E : Set U}

/-- Admissible semantics as a `Semantics U`. -/
def admissible : Semantics U where
  extensions F := {E | F.IsAdmissible E}
  subset_args _ _ h := h.isConflictFree.subset_args

/-- Complete semantics as a `Semantics U`. -/
def complete : Semantics U where
  extensions F := {E | F.IsComplete E}
  subset_args _ _ h := h.isAdmissible.isConflictFree.subset_args

/-- Preferred semantics as a `Semantics U`. -/
def preferred : Semantics U where
  extensions F := {E | F.IsPreferred E}
  subset_args _ _ h := h.isAdmissible.isConflictFree.subset_args

/-- Grounded semantics as a `Semantics U`. -/
def grounded : Semantics U where
  extensions F := {E | F.IsGrounded E}
  subset_args _ _ h := h.isComplete.isAdmissible.isConflictFree.subset_args

/-- Stable semantics as a `Semantics U`. -/
def stable : Semantics U where
  extensions F := {E | F.IsStable E}
  subset_args _ _ h := h.isConflictFree.subset_args

/-- Semi-stable semantics as a `Semantics U`. -/
def semiStable : Semantics U where
  extensions F := {E | F.IsSemiStable E}
  subset_args _ _ h := h.isComplete.isAdmissible.isConflictFree.subset_args

@[simp] theorem mem_admissible : E ∈ admissible F ↔ F.IsAdmissible E := Iff.rfl
@[simp] theorem mem_complete : E ∈ complete F ↔ F.IsComplete E := Iff.rfl
@[simp] theorem mem_preferred : E ∈ preferred F ↔ F.IsPreferred E := Iff.rfl
@[simp] theorem mem_grounded : E ∈ grounded F ↔ F.IsGrounded E := Iff.rfl
@[simp] theorem mem_stable : E ∈ stable F ↔ F.IsStable E := Iff.rfl
@[simp] theorem mem_semiStable : E ∈ semiStable F ↔ F.IsSemiStable E := Iff.rfl

end AF.Semantics

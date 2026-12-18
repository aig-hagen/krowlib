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

* `AF.Semantics U`: an extension-based argumentation semantics over universe `U`,
  `AF U → Set (Set U)`.
* `AF.Semantics.admissible`, `AF.Semantics.complete`, `AF.Semantics.preferred`,
  `AF.Semantics.grounded`, `AF.Semantics.stable`, `AF.Semantics.semiStable`: the library
  semantics as `AF.Semantics U` values.

## Implementation notes

The type fixes one universe `U`, so renaming invariance across universes (`AF U` to `AF V`)
cannot be stated with it. Still open: (a) a universe-polymorphic structure with a field
`ext : ∀ {U : Type u}, AF U → Set (Set U)`, or (b) keep this type and make renaming invariance a
principle that every library semantics satisfies.

## References

* P. Baroni, M. Giacomin, *On principle-based evaluation of extension-based argumentation
  semantics*, Artificial Intelligence 171 (2007).
* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
-/

@[expose] public section

open Set

/-- An extension-based argumentation semantics over universe `U`: assigns to each framework `F`
its set of extensions. Baroni, Giacomin (2007). -/
abbrev AF.Semantics (U : Type*) := AF U → Set (Set U)

namespace AF.Semantics

variable {U : Type*} {F : AF U} {E : Set U}

/-- Admissible semantics as a `Semantics U`. -/
def admissible : Semantics U := fun F ↦ {E | F.IsAdmissible E}

/-- Complete semantics as a `Semantics U`. -/
def complete : Semantics U := fun F ↦ {E | F.IsComplete E}

/-- Preferred semantics as a `Semantics U`. -/
def preferred : Semantics U := fun F ↦ {E | F.IsPreferred E}

/-- Grounded semantics as a `Semantics U`. -/
def grounded : Semantics U := fun F ↦ {E | F.IsGrounded E}

/-- Stable semantics as a `Semantics U`. -/
def stable : Semantics U := fun F ↦ {E | F.IsStable E}

/-- Semi-stable semantics as a `Semantics U`. -/
def semiStable : Semantics U := fun F ↦ {E | F.IsSemiStable E}

@[simp] theorem mem_admissible : E ∈ admissible F ↔ F.IsAdmissible E := Iff.rfl
@[simp] theorem mem_complete : E ∈ complete F ↔ F.IsComplete E := Iff.rfl
@[simp] theorem mem_preferred : E ∈ preferred F ↔ F.IsPreferred E := Iff.rfl
@[simp] theorem mem_grounded : E ∈ grounded F ↔ F.IsGrounded E := Iff.rfl
@[simp] theorem mem_stable : E ∈ stable F ↔ F.IsStable E := Iff.rfl
@[simp] theorem mem_semiStable : E ∈ semiStable F ↔ F.IsSemiStable E := Iff.rfl

end AF.Semantics

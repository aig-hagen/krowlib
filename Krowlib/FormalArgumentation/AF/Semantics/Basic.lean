/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel, Jonas Klein
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Eager
public import Krowlib.FormalArgumentation.AF.Semantics.Stage
public import Krowlib.FormalArgumentation.AF.Semantics.StronglyAdmissible

/-!
# Semantics as objects

An extension-based semantics assigns to every argumentation framework its set of extensions.
Treating semantics as values lets acceptance and principles be stated once for all semantics.

## Main definitions

* `AF.Semantics U`: an extension-based argumentation semantics over universe `U`, a function
  assigning to each framework `F` a set of subsets of `F.args`. `σ F` is the set of extensions of
  `F` under `σ`. van der Torre, Vesic (2018), Definition 2.3.
* `AF.Semantics.admissible`, `AF.Semantics.complete`, `AF.Semantics.preferred`,
  `AF.Semantics.grounded`, `AF.Semantics.stable`, `AF.Semantics.semiStable`, `AF.Semantics.naive`,
  `AF.Semantics.stage`, `AF.Semantics.ideal`, `AF.Semantics.eager`,
  `AF.Semantics.stronglyAdmissible`: the library semantics as `AF.Semantics U` values.
* The order on semantics: `σ ≤ τ` if every `σ`-extension of a framework is also a `τ`-extension.

## Implementation notes

* `AF.Semantics` consists of the function `extensions` and the proof `subset_args` that every
  extension is a set of arguments of the framework. Theorems about an arbitrary semantics `σ` can
  therefore use `E ⊆ F.args` for `E ∈ σ F` without assuming it.
* A semantics `σ : AF.Semantics U` applies to the frameworks whose arguments come from `U`. If a
  principle relates several frameworks, such as `F` and its reduct, all of them are of type `AF U`.
* The definition does not require that renaming the arguments of a framework renames its extensions
  accordingly. This is the language independence principle, `AF.Semantics.LanguageIndependence`.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
-/

@[expose] public section

open Set

/-- An extension-based argumentation semantics over universe `U`: assigns to each framework `F`
its set of extensions, which are subsets of the arguments of `F`.
van der Torre, Vesic (2018), Definition 2.3. -/
@[ext]
structure AF.Semantics (U : Type*) where
  /-- The set of extensions of a framework, written `σ F`. -/
  extensions : AF U → Set (Set U)
  /-- Extensions are sets of arguments of the framework. -/
  subset_args : ∀ F, ∀ E ∈ extensions F, E ⊆ F.args

/-- `σ F` is the set of extensions of `F` under `σ`. This instance is only notation: it lets us
write `σ F` instead of `σ.extensions F`. -/
instance {U : Type*} : CoeFun (AF.Semantics U) fun _ ↦ AF U → Set (Set U) :=
  ⟨AF.Semantics.extensions⟩

namespace AF.Semantics

variable {U : Type*} {F : AF U} {E : Set U}

/-- Semantics are ordered by their extensions: `σ ≤ τ` if every `σ`-extension of a framework is also
a `τ`-extension. -/
instance : PartialOrder (Semantics U) :=
  -- This is the inclusion order on the sets of extensions, for all frameworks at once.
  PartialOrder.lift (fun σ F ↦ σ F) fun _ _ h ↦ Semantics.ext h

/-- `σ ≤ τ` iff for every framework all `σ`-extensions are `τ`-extensions. -/
theorem le_iff {σ τ : Semantics U} : σ ≤ τ ↔ ∀ F, σ F ⊆ τ F := Iff.rfl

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

/-- Naive semantics as a `Semantics U`. -/
def naive : Semantics U where
  extensions F := {E | F.IsNaive E}
  subset_args _ _ h := h.isConflictFree.subset_args

/-- Stage semantics as a `Semantics U`. -/
def stage : Semantics U where
  extensions F := {E | F.IsStage E}
  subset_args _ _ h := h.isConflictFree.subset_args

/-- Ideal semantics as a `Semantics U`. -/
def ideal : Semantics U where
  extensions F := {E | F.IsIdeal E}
  subset_args _ _ h := h.isAdmissible.isConflictFree.subset_args

/-- Eager semantics as a `Semantics U`. -/
def eager : Semantics U where
  extensions F := {E | F.IsEager E}
  subset_args _ _ h := h.isAdmissible.isConflictFree.subset_args

/-- Strongly admissible semantics as a `Semantics U`. -/
def stronglyAdmissible : Semantics U where
  extensions F := {E | F.IsStronglyAdmissible E}
  subset_args _ _ h := h.subset_args

/-- The extensions under admissible semantics are the admissible sets. -/
@[simp] theorem mem_admissible : E ∈ admissible F ↔ F.IsAdmissible E := Iff.rfl
/-- The extensions under complete semantics are the complete extensions. -/
@[simp] theorem mem_complete : E ∈ complete F ↔ F.IsComplete E := Iff.rfl
/-- The extensions under preferred semantics are the preferred extensions. -/
@[simp] theorem mem_preferred : E ∈ preferred F ↔ F.IsPreferred E := Iff.rfl
/-- The only extension under grounded semantics is the grounded extension. -/
@[simp] theorem mem_grounded : E ∈ grounded F ↔ F.IsGrounded E := Iff.rfl
/-- The extensions under stable semantics are the stable extensions. -/
@[simp] theorem mem_stable : E ∈ stable F ↔ F.IsStable E := Iff.rfl
/-- The extensions under semi-stable semantics are the semi-stable extensions. -/
@[simp] theorem mem_semiStable : E ∈ semiStable F ↔ F.IsSemiStable E := Iff.rfl
/-- The extensions under naive semantics are the naive extensions. -/
@[simp] theorem mem_naive : E ∈ naive F ↔ F.IsNaive E := Iff.rfl
/-- The extensions under stage semantics are the stage extensions. -/
@[simp] theorem mem_stage : E ∈ stage F ↔ F.IsStage E := Iff.rfl
/-- The only extension under ideal semantics is the ideal extension. -/
@[simp] theorem mem_ideal : E ∈ ideal F ↔ F.IsIdeal E := Iff.rfl
/-- The extensions under eager semantics are the eager extensions. -/
@[simp] theorem mem_eager : E ∈ eager F ↔ F.IsEager E := Iff.rfl
/-- The extensions under strongly admissible semantics are the strongly admissible sets. -/
@[simp] theorem mem_stronglyAdmissible :
    E ∈ stronglyAdmissible F ↔ F.IsStronglyAdmissible E := Iff.rfl

end AF.Semantics

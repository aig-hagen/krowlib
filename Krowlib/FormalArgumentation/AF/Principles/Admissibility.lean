/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Basic

/-!
# The conflict-freeness, defence and admissibility principles

A principle is a property that a semantics may or may not satisfy. It is formalized as a predicate
on `AF.Semantics U`, so "`σ` satisfies admissibility" is `σ.Admissibility`.

## Main definitions

* `AF.Semantics.ConflictFreeness σ`: every extension is conflict-free.
  van der Torre, Vesic (2018), Principle 2.
* `AF.Semantics.Defence σ`: every extension defends its members.
  van der Torre, Vesic (2018), Principle 3.
* `AF.Semantics.Admissibility σ`: every extension is admissible.
  van der Torre, Vesic (2018), Principle 4.

## Main results

* `AF.Semantics.Admissibility.conflictFreeness`, `AF.Semantics.Admissibility.defence`:
  admissibility implies conflict-freeness and defence. van der Torre, Vesic (2018), Observation 1.
* `AF.Semantics.admissibility_iff`: admissibility is the conjunction of conflict-freeness and
  defence.
* `AF.Semantics.admissibility_of_subset_complete`: a semantics whose extensions are complete
  satisfies admissibility. Baroni, Giacomin (2007), Section 6.2.
* Complete, grounded, preferred, stable and semi-stable semantics satisfy admissibility, hence also
  conflict-freeness and defence. van der Torre, Vesic (2018), Table 1.

## Implementation notes

* Principles quantify over all frameworks `F : AF U`. Both papers only consider finite frameworks;
  here `F` may be infinite, as everywhere in the library, so satisfying a principle is a stronger
  statement than in the papers.
* Baroni and Giacomin (2007) only consider frameworks with at least one extension. For principles
  about every extension `E ∈ σ F` this makes no difference, since they hold trivially if `σ F` is
  empty.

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

/-! ### Definitions -/

/-- `σ` satisfies the conflict-freeness principle: every extension is conflict-free.
van der Torre, Vesic (2018), Principle 2; Baroni, Giacomin (2007), Definition 8.

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
def ConflictFreeness : Prop := ∀ F, ∀ E ∈ σ F, F.IsConflictFree E

/-- `σ` satisfies the defence principle: every extension defends each of its members.
van der Torre, Vesic (2018), Principle 3.

Deviation: the paper assumes `F` to be finite; here it is arbitrary. -/
def Defence : Prop := ∀ F, ∀ E ∈ σ F, ∀ a ∈ E, F.Defends E a

/-- `σ` satisfies the admissibility principle: every extension is admissible.
van der Torre, Vesic (2018), Principle 4; Baroni, Giacomin (2007), Definition 12.

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
def Admissibility : Prop := ∀ F, ∀ E ∈ σ F, F.IsAdmissible E

variable {σ}

/-! ### Relations between the principles -/

/-- Admissibility implies conflict-freeness. van der Torre, Vesic (2018), Observation 1,
first part. -/
theorem Admissibility.conflictFreeness (h : σ.Admissibility) : σ.ConflictFreeness :=
  fun F E hE ↦ (h F E hE).isConflictFree

/-- Admissibility implies defence. van der Torre, Vesic (2018), Observation 1, second part. -/
theorem Admissibility.defence (h : σ.Admissibility) : σ.Defence :=
  fun F E hE ↦ (h F E hE).defends

/-- Admissibility is the conjunction of conflict-freeness and defence. The direction from left to
right is van der Torre, Vesic (2018), Observation 1; the converse is not stated there and is
immediate from the definition of admissible sets. -/
theorem admissibility_iff : σ.Admissibility ↔ σ.ConflictFreeness ∧ σ.Defence :=
  ⟨fun h ↦ ⟨h.conflictFreeness, h.defence⟩, fun h F E hE ↦ ⟨h.1 F E hE, h.2 F E hE⟩⟩

/-! ### Semantics satisfying admissibility -/

/-- Every semantics whose extensions are complete extensions satisfies admissibility.
Baroni, Giacomin (2007), Section 6.2 (p. 689). -/
theorem admissibility_of_subset_complete (h : ∀ F, σ F ⊆ complete F) : σ.Admissibility :=
  fun F _ hE ↦ (h F hE).isAdmissible

/-- Complete semantics satisfies admissibility. van der Torre, Vesic (2018), Table 1. -/
theorem complete_admissibility : (complete : Semantics U).Admissibility :=
  admissibility_of_subset_complete fun _ ↦ subset_rfl

/-- Grounded semantics satisfies admissibility. van der Torre, Vesic (2018), Table 1. -/
theorem grounded_admissibility : (grounded : Semantics U).Admissibility :=
  admissibility_of_subset_complete fun _ _ hgr ↦ hgr.isComplete

/-- Preferred semantics satisfies admissibility. van der Torre, Vesic (2018), Table 1. -/
theorem preferred_admissibility : (preferred : Semantics U).Admissibility :=
  admissibility_of_subset_complete fun _ _ hpr ↦ hpr.isComplete

/-- Stable semantics satisfies admissibility. van der Torre, Vesic (2018), Table 1. -/
theorem stable_admissibility : (stable : Semantics U).Admissibility :=
  admissibility_of_subset_complete fun _ _ hst ↦ hst.isComplete

/-- Semi-stable semantics satisfies admissibility. van der Torre, Vesic (2018), Table 1. -/
theorem semiStable_admissibility : (semiStable : Semantics U).Admissibility :=
  admissibility_of_subset_complete fun _ _ hss ↦ hss.isComplete

end AF.Semantics

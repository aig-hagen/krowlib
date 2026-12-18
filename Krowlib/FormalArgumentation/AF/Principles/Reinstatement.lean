/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Basic

/-!
# The reinstatement and CF-reinstatement principles

Reinstatement is the counterpart of defence: an extension contains every argument it defends.

## Main definitions

* `AF.Semantics.Reinstatement σ`: every extension contains the arguments it defends.
  van der Torre, Vesic (2018), Principle 8.
* `AF.Semantics.CFReinstatement σ`: every extension contains the arguments that it defends and is
  not in conflict with. van der Torre, Vesic (2018), Principle 10.

## Main results

* `AF.Semantics.Reinstatement.cfReinstatement`: reinstatement implies CF-reinstatement.
  van der Torre, Vesic (2018), Observation 5.
* `AF.Semantics.reinstatement_of_subset_complete`: a semantics whose extensions are complete
  satisfies reinstatement. Baroni, Giacomin (2007), Section 6.2.
* Complete, grounded, preferred, stable and semi-stable semantics satisfy reinstatement, hence also
  CF-reinstatement. van der Torre, Vesic (2018), Table 1.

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

/-- `σ` satisfies the reinstatement principle: every extension contains each argument it defends.
van der Torre, Vesic (2018), Principle 8; Baroni, Giacomin (2007), Definition 15.

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
def Reinstatement : Prop := ∀ F, ∀ E ∈ σ F, ∀ a ∈ F.args, F.Defends E a → a ∈ E

/-- `σ` satisfies the CF-reinstatement principle: every extension `E` contains each argument `a`
that it defends and for which `E ∪ {a}` is conflict-free.
van der Torre, Vesic (2018), Principle 10; Baroni, Giacomin (2007), Definition 17.

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
def CFReinstatement : Prop :=
  ∀ F, ∀ E ∈ σ F, ∀ a ∈ F.args, F.Defends E a ∧ F.IsConflictFree (E ∪ {a}) → a ∈ E

variable {σ}

/-! ### Relations between the principles -/

/-- Reinstatement implies CF-reinstatement. van der Torre, Vesic (2018), Observation 5. -/
theorem Reinstatement.cfReinstatement (h : σ.Reinstatement) : σ.CFReinstatement :=
  fun F E hE a ha ⟨hdef, _⟩ ↦ h F E hE a ha hdef

/-! ### Semantics satisfying reinstatement -/

/-- Every semantics whose extensions are complete extensions satisfies reinstatement.
Baroni, Giacomin (2007), Section 6.2 (p. 689). -/
theorem reinstatement_of_subset_complete (h : ∀ F, σ F ⊆ complete F) : σ.Reinstatement :=
  fun F _ hE ↦ (h F hE).mem_of_defends

/-- Complete semantics satisfies reinstatement. van der Torre, Vesic (2018), Table 1. -/
theorem complete_reinstatement : (complete : Semantics U).Reinstatement :=
  reinstatement_of_subset_complete fun _ ↦ subset_rfl

/-- Grounded semantics satisfies reinstatement. van der Torre, Vesic (2018), Table 1. -/
theorem grounded_reinstatement : (grounded : Semantics U).Reinstatement :=
  reinstatement_of_subset_complete fun _ _ hgr ↦ hgr.isComplete

/-- Preferred semantics satisfies reinstatement. van der Torre, Vesic (2018), Table 1. -/
theorem preferred_reinstatement : (preferred : Semantics U).Reinstatement :=
  reinstatement_of_subset_complete fun _ _ hpr ↦ hpr.isComplete

/-- Stable semantics satisfies reinstatement. van der Torre, Vesic (2018), Table 1. -/
theorem stable_reinstatement : (stable : Semantics U).Reinstatement :=
  reinstatement_of_subset_complete fun _ _ hst ↦ hst.isComplete

/-- Semi-stable semantics satisfies reinstatement. van der Torre, Vesic (2018), Table 1. -/
theorem semiStable_reinstatement : (semiStable : Semantics U).Reinstatement :=
  reinstatement_of_subset_complete fun _ _ hss ↦ hss.isComplete

end AF.Semantics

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
* `AF.Semantics.Reinstatement.of_subset`: reinstatement carries over to every semantics with fewer
  extensions.
* Complete, grounded, preferred, stable and semi-stable semantics satisfy reinstatement, hence also
  CF-reinstatement. van der Torre, Vesic (2018), Table 1.
* `AF.Semantics.admissible_not_cfReinstatement`, `AF.Semantics.admissible_not_reinstatement`:
  admissible semantics satisfies neither principle.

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
van der Torre, Vesic (2018), Principle 8; Baroni, Giacomin (2007), Definition 15. -/
def Reinstatement : Prop := ∀ F, ∀ E ∈ σ F, ∀ a ∈ F.args, F.Defends E a → a ∈ E

/-- `σ` satisfies the CF-reinstatement principle: every extension `E` contains each argument `a`
that it defends and for which `E ∪ {a}` is conflict-free.
van der Torre, Vesic (2018), Principle 10; Baroni, Giacomin (2007), Definition 17. -/
def CFReinstatement : Prop :=
  ∀ F, ∀ E ∈ σ F, ∀ a ∈ F.args, F.Defends E a ∧ F.IsConflictFree (E ∪ {a}) → a ∈ E

variable {σ}

/-! ### Relations between the principles -/

/-- Reinstatement implies CF-reinstatement. van der Torre, Vesic (2018), Observation 5. -/
theorem Reinstatement.cfReinstatement (h : σ.Reinstatement) : σ.CFReinstatement :=
  fun F E hE a ha ⟨hdef, _⟩ ↦ h F E hE a ha hdef

/-! ### Semantics satisfying reinstatement -/

/-- If every `σ`-extension is a `τ`-extension and `τ` satisfies reinstatement, then so does `σ`. -/
theorem Reinstatement.of_subset {τ : Semantics U} (hτ : τ.Reinstatement) (h : ∀ F, σ F ⊆ τ F) :
    σ.Reinstatement :=
  fun F E hE ↦ hτ F E (h F hE)

/-- Complete semantics satisfies reinstatement. van der Torre, Vesic (2018), Table 1;
Baroni, Giacomin (2007), Section 6.2 (p. 689). -/
theorem complete_reinstatement : (complete : Semantics U).Reinstatement :=
  -- Complete extensions contain every argument they defend by definition.
  fun _ _ hco ↦ hco.mem_of_defends

/-- Grounded semantics satisfies reinstatement. van der Torre, Vesic (2018), Table 1. -/
theorem grounded_reinstatement : (grounded : Semantics U).Reinstatement :=
  complete_reinstatement.of_subset fun _ _ hgr ↦ hgr.isComplete

/-- Preferred semantics satisfies reinstatement. van der Torre, Vesic (2018), Table 1. -/
theorem preferred_reinstatement : (preferred : Semantics U).Reinstatement :=
  complete_reinstatement.of_subset fun _ _ hpr ↦ hpr.isComplete

/-- Stable semantics satisfies reinstatement. van der Torre, Vesic (2018), Table 1. -/
theorem stable_reinstatement : (stable : Semantics U).Reinstatement :=
  complete_reinstatement.of_subset fun _ _ hst ↦ hst.isComplete

/-- Semi-stable semantics satisfies reinstatement. van der Torre, Vesic (2018), Table 1. -/
theorem semiStable_reinstatement : (semiStable : Semantics U).Reinstatement :=
  complete_reinstatement.of_subset fun _ _ hss ↦ hss.isComplete

/-! ### Admissible semantics -/

/-- Admissible semantics does not satisfy CF-reinstatement: for a single unattacked argument `a`,
the admissible set `∅` defends `a`, and `{a}` is conflict-free.

The universe needs at least one element. -/
theorem admissible_not_cfReinstatement [Nonempty U] :
    ¬(admissible : Semantics U).CFReinstatement := by
  obtain ⟨a⟩ := ‹Nonempty U›
  -- The framework with the single argument `a` and no attacks.
  let F : AF U := ⟨{a}, ∅, empty_subset _⟩
  intro h
  -- `∅` defends `a` and `∅ ∪ {a}` is conflict-free, since there are no attacks.
  have hcf : F.IsConflictFree (∅ ∪ {a}) := ⟨by simp [F], fun _ _ _ _ hab ↦ hab.elim⟩
  -- CF-reinstatement yields the contradiction `a ∈ ∅`.
  exact h F ∅ isAdmissible_empty a rfl ⟨fun _ hba ↦ hba.elim, hcf⟩

/-- Admissible semantics does not satisfy reinstatement, since it does not satisfy
CF-reinstatement. -/
theorem admissible_not_reinstatement [Nonempty U] : ¬(admissible : Semantics U).Reinstatement :=
  fun h ↦ admissible_not_cfReinstatement h.cfReinstatement

end AF.Semantics

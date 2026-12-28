/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Semantics.Relations

/-!
# The reinstatement, weak reinstatement and CF-reinstatement principles

Reinstatement is the counterpart of defence: an extension contains every argument it defends.

## Main definitions

* `AF.Semantics.Reinstatement σ`: every extension contains the arguments it defends.
  Baroni, Giacomin (2007), Definition 15.
* `AF.Semantics.WeakReinstatement σ`: every extension contains the arguments it strongly defends.
  Baroni, Giacomin (2007), Definition 16.
* `AF.Semantics.CFReinstatement σ`: every extension contains the arguments that it defends and is
  not in conflict with. Baroni, Giacomin (2007), Definition 17.

## Main results

* `AF.Semantics.Reinstatement.weakReinstatement`: reinstatement implies weak reinstatement.
  van der Torre, Vesic (2018), Observation 4.
* `AF.Semantics.Reinstatement.cfReinstatement`: reinstatement implies CF-reinstatement.
  van der Torre, Vesic (2018), Observation 5.
* `AF.Semantics.Reinstatement.of_le`: reinstatement carries over to every semantics with fewer
  extensions.
* Complete, grounded, preferred, stable, semi-stable, ideal and eager semantics satisfy
  reinstatement, hence also weak reinstatement and CF-reinstatement. Baroni, Giacomin (2007), Table
  1; for ideal semantics Proposition 48; for eager semantics van der Torre, Vesic (2018), Table 1.
* Naive and stage semantics satisfy CF-reinstatement, but neither reinstatement nor weak
  reinstatement. So CF-reinstatement implies neither of the two. van der Torre, Vesic (2018), Table
  1.
* Admissible and strongly admissible semantics satisfy none of the three principles.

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
Baroni, Giacomin (2007), Definition 15. -/
def Reinstatement : Prop := ∀ F, ∀ E ∈ σ F, ∀ a ∈ F.args, F.Defends E a → a ∈ E

/-- `σ` satisfies the weak reinstatement principle: every extension contains each argument it
strongly defends. Baroni, Giacomin (2007), Definition 16. -/
def WeakReinstatement : Prop := ∀ F, ∀ E ∈ σ F, ∀ a ∈ F.args, F.StronglyDefends E a → a ∈ E

/-- `σ` satisfies the CF-reinstatement principle: every extension `E` contains each argument `a`
that it defends and for which `E ∪ {a}` is conflict-free.
Baroni, Giacomin (2007), Definition 17. -/
def CFReinstatement : Prop :=
  ∀ F, ∀ E ∈ σ F, ∀ a ∈ F.args, F.Defends E a ∧ F.IsConflictFree (E ∪ {a}) → a ∈ E

variable {σ}

/-! ### Relations between the principles -/

/-- Reinstatement implies weak reinstatement. van der Torre, Vesic (2018), Observation 4. -/
theorem Reinstatement.weakReinstatement (h : σ.Reinstatement) : σ.WeakReinstatement :=
  -- What an extension strongly defends, it also defends.
  fun F E hE a ha hsd ↦ h F E hE a ha hsd.defends

/-- Reinstatement implies CF-reinstatement. van der Torre, Vesic (2018), Observation 5. -/
theorem Reinstatement.cfReinstatement (h : σ.Reinstatement) : σ.CFReinstatement :=
  fun F E hE a ha ⟨hdef, _⟩ ↦ h F E hE a ha hdef

/-! ### Semantics satisfying reinstatement -/

/-- If every `σ`-extension is a `τ`-extension and `τ` satisfies reinstatement, then so does `σ`. -/
theorem Reinstatement.of_le {τ : Semantics U} (hτ : τ.Reinstatement) (h : σ ≤ τ) :
    σ.Reinstatement :=
  fun F E hE ↦ hτ F E (h F hE)

/-- Complete semantics satisfies reinstatement. Baroni, Giacomin (2007), Table 1. -/
theorem complete_reinstatement : (complete : Semantics U).Reinstatement :=
  -- Complete extensions contain every argument they defend by definition.
  fun _ _ hco ↦ hco.mem_of_defends

/-- Grounded semantics satisfies reinstatement. Baroni, Giacomin (2007), Table 1. -/
theorem grounded_reinstatement : (grounded : Semantics U).Reinstatement :=
  complete_reinstatement.of_le grounded_le_complete

/-- Preferred semantics satisfies reinstatement. Baroni, Giacomin (2007), Table 1. -/
theorem preferred_reinstatement : (preferred : Semantics U).Reinstatement :=
  complete_reinstatement.of_le preferred_le_complete

/-- Semi-stable semantics satisfies reinstatement. Baroni, Giacomin (2007), Table 1. -/
theorem semiStable_reinstatement : (semiStable : Semantics U).Reinstatement :=
  preferred_reinstatement.of_le semiStable_le_preferred

/-- Stable semantics satisfies reinstatement. Baroni, Giacomin (2007), Table 1. -/
theorem stable_reinstatement : (stable : Semantics U).Reinstatement :=
  semiStable_reinstatement.of_le stable_le_semiStable

/-- Ideal semantics satisfies reinstatement. Baroni, Giacomin (2007), Proposition 48. -/
theorem ideal_reinstatement : (ideal : Semantics U).Reinstatement :=
  complete_reinstatement.of_le ideal_le_complete

/-- Eager semantics satisfies reinstatement. van der Torre, Vesic (2018), Table 1. -/
theorem eager_reinstatement : (eager : Semantics U).Reinstatement :=
  complete_reinstatement.of_le eager_le_complete

/-! ### Admissible and strongly admissible semantics -/

/-- Admissible semantics does not satisfy CF-reinstatement. -/
theorem admissible_not_cfReinstatement :
    ¬(admissible : Semantics (Fin 1)).CFReinstatement := by
  intro h
  -- A single argument `0` without attacks.
  let F : AF (Fin 1) := AF({0}, ∅)
  -- `∅` is admissible and defends `0`, and `{0}` is conflict-free.
  have hadm : F.IsAdmissible ∅ := by decide
  have hdef : F.Defends ∅ 0 := by decide
  have hcf : F.IsConflictFree (∅ ∪ {0}) := by decide
  -- CF-reinstatement yields the contradiction `0 ∈ ∅`.
  exact h _ ∅ hadm 0 (by decide) ⟨hdef, hcf⟩

/-- Admissible semantics does not satisfy reinstatement, since it does not satisfy
CF-reinstatement. -/
theorem admissible_not_reinstatement : ¬(admissible : Semantics (Fin 1)).Reinstatement :=
  fun h ↦ admissible_not_cfReinstatement h.cfReinstatement

/-- Strongly admissible semantics does not satisfy CF-reinstatement. -/
theorem stronglyAdmissible_not_cfReinstatement :
    ¬(stronglyAdmissible : Semantics (Fin 1)).CFReinstatement := by
  intro h
  -- A single argument `0` without attacks.
  let F : AF (Fin 1) := AF({0}, ∅)
  -- `∅` is strongly admissible and defends `0`, and `{0}` is conflict-free.
  have hsa : F.IsStronglyAdmissible ∅ := by decide
  have hdef : F.Defends ∅ 0 := by decide
  have hcf : F.IsConflictFree (∅ ∪ {0}) := by decide
  -- CF-reinstatement yields the contradiction `0 ∈ ∅`.
  exact h _ ∅ hsa 0 (by decide) ⟨hdef, hcf⟩

/-- Strongly admissible semantics does not satisfy reinstatement, since it does not satisfy
CF-reinstatement. -/
theorem stronglyAdmissible_not_reinstatement :
    ¬(stronglyAdmissible : Semantics (Fin 1)).Reinstatement :=
  fun h ↦ stronglyAdmissible_not_cfReinstatement h.cfReinstatement

/-- Strongly admissible semantics does not satisfy weak reinstatement. -/
theorem stronglyAdmissible_not_weakReinstatement :
    ¬(stronglyAdmissible : Semantics (Fin 1)).WeakReinstatement := by
  intro h
  -- A single argument `0` without attacks.
  let F : AF (Fin 1) := AF({0}, ∅)
  have hsa : F.IsStronglyAdmissible ∅ := by decide
  -- `∅` strongly defends `0`, since `0` has no attackers.
  have hsd : F.StronglyDefends ∅ 0 := ⟨∅, empty_subset _, by decide, by simp⟩
  -- Weak reinstatement yields the contradiction `0 ∈ ∅`.
  exact h _ ∅ hsa 0 (by decide) hsd

/-- Admissible semantics does not satisfy weak reinstatement: otherwise strongly admissible
semantics would satisfy it too, since strongly admissible sets are admissible. -/
theorem admissible_not_weakReinstatement :
    ¬(admissible : Semantics (Fin 1)).WeakReinstatement :=
  fun h ↦ stronglyAdmissible_not_weakReinstatement fun F E hE ↦ h F E hE.isAdmissible

/-! ### Naive and stage semantics -/

/-- Naive semantics satisfies CF-reinstatement. van der Torre, Vesic (2018), Table 1. -/
theorem naive_cfReinstatement : (naive : Semantics U).CFReinstatement :=
  -- `E ∪ {a}` is conflict-free and contains `E`, so it is contained in `E` by maximality.
  fun _ _ hna _ _ ⟨_, hcf⟩ ↦ hna.le_of_ge hcf subset_union_left (Or.inr rfl)

/-- Stage semantics satisfies CF-reinstatement, since stage extensions are naive.
van der Torre, Vesic (2018), Table 1. -/
theorem stage_cfReinstatement : (stage : Semantics U).CFReinstatement :=
  fun F E hstg ↦ naive_cfReinstatement F E hstg.isNaive

/-- Stage semantics does not satisfy reinstatement. van der Torre, Vesic (2018), Table 1 and Figure
1. -/
theorem stage_not_reinstatement : ¬(stage : Semantics (Fin 3)).Reinstatement := by
  intro h
  -- The cycle `0 → 1 → 2 → 0`.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 2), (2, 0)})
  have hstg : F.IsStage {0} := by decide
  have hdef : F.Defends {0} 2 := by decide
  -- Reinstatement yields the contradiction `2 ∈ {0}`.
  have hmem : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := h _ {0} hstg 2 (by decide) hdef
  simp at hmem

/-- Naive semantics does not satisfy reinstatement: otherwise stage semantics would satisfy it too,
since stage extensions are naive. van der Torre, Vesic (2018), Table 1. -/
theorem naive_not_reinstatement : ¬(naive : Semantics (Fin 3)).Reinstatement :=
  fun h ↦ stage_not_reinstatement (h.of_le stage_le_naive)

/-- Stage semantics does not satisfy weak reinstatement. van der Torre, Vesic (2018), Table 1 and
Figure 5. -/
theorem stage_not_weakReinstatement : ¬(stage : Semantics (Fin 3)).WeakReinstatement := by
  intro h
  -- `0 → 1 → 2`, where `2` attacks itself.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 2), (2, 2)})
  have hstg : F.IsStage {1} := by decide
  -- `{1}` strongly defends `0`, since `0` has no attackers.
  have hsd : F.StronglyDefends {1} 0 := ⟨∅, empty_subset _, by decide, by simp⟩
  -- Weak reinstatement yields the contradiction `0 ∈ {1}`.
  have hmem : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h _ {1} hstg 0 (by decide) hsd
  simp at hmem

/-- Naive semantics does not satisfy weak reinstatement: otherwise stage semantics would satisfy it
too, since stage extensions are naive. van der Torre, Vesic (2018), Table 1 and Figure 5. -/
theorem naive_not_weakReinstatement : ¬(naive : Semantics (Fin 3)).WeakReinstatement :=
  fun h ↦ stage_not_weakReinstatement fun F E hE ↦ h F E hE.isNaive

end AF.Semantics

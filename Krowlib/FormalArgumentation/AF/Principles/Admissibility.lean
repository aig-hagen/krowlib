/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Semantics.Relations

/-!
# The conflict-freeness, defence, admissibility and strong admissibility principles

A principle is a property that a semantics may or may not satisfy. It is formalized as a predicate
on `AF.Semantics U`, so "`σ` satisfies admissibility" is `σ.Admissibility`.

## Main definitions

* `AF.Semantics.ConflictFreeness σ`: every extension is conflict-free.
  van der Torre, Vesic (2018), Principle 2.
* `AF.Semantics.Defence σ`: every extension defends its members.
  van der Torre, Vesic (2018), Principle 3.
* `AF.Semantics.Admissibility σ`: every extension is admissible.
  van der Torre, Vesic (2018), Principle 4.
* `AF.Semantics.StrongAdmissibility σ`: every extension strongly defends its members.
  Baroni, Giacomin (2007), Definition 14.

## Main results

* `AF.Semantics.Admissibility.conflictFreeness`, `AF.Semantics.Admissibility.defence`:
  admissibility implies conflict-freeness and defence. van der Torre, Vesic (2018), Observation 1.
* `AF.Semantics.admissibility_iff`: admissibility is the conjunction of conflict-freeness and
  defence.
* `AF.Semantics.Admissibility.of_le`: admissibility carries over to every semantics with fewer
  extensions.
* Complete, grounded, preferred, stable, semi-stable, ideal and eager semantics satisfy
  admissibility, hence also conflict-freeness and defence. Baroni, Giacomin (2007), Table 1; for
  eager semantics van der Torre, Vesic (2018), Table 1.
* Naive and stage semantics satisfy conflict-freeness, but neither defence nor admissibility.
  van der Torre, Vesic (2018), Table 1.
* `AF.Semantics.strongAdmissibility_iff_le`: `σ` satisfies strong admissibility iff all its
  extensions are strongly admissible.
* `AF.Semantics.StrongAdmissibility.admissibility`: strong admissibility implies admissibility.
  van der Torre, Vesic (2018), Observation 2.
* Grounded and strongly admissible semantics satisfy strong admissibility, all other semantics do
  not. Baroni, Giacomin (2007), Table 1; van der Torre, Vesic (2018), Table 1.
* `AF.Semantics.stronglyAdmissible_admissibility`: strongly admissible semantics satisfies
  admissibility.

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
van der Torre, Vesic (2018), Principle 2; Baroni, Giacomin (2007), Definition 8. -/
def ConflictFreeness : Prop := ∀ F, ∀ E ∈ σ F, F.IsConflictFree E

/-- `σ` satisfies the defence principle: every extension defends each of its members.
van der Torre, Vesic (2018), Principle 3. -/
def Defence : Prop := ∀ F, ∀ E ∈ σ F, ∀ a ∈ E, F.Defends E a

/-- `σ` satisfies the admissibility principle: every extension is admissible.
van der Torre, Vesic (2018), Principle 4; Baroni, Giacomin (2007), Definition 12. -/
def Admissibility : Prop := ∀ F, ∀ E ∈ σ F, F.IsAdmissible E

/-- `σ` satisfies the strong admissibility principle: every extension strongly defends each of its
members. Baroni, Giacomin (2007), Definition 14. -/
def StrongAdmissibility : Prop := ∀ F, ∀ E ∈ σ F, ∀ a ∈ E, F.StronglyDefends E a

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

/-- `σ` satisfies strong admissibility iff all its extensions are strongly admissible. -/
theorem strongAdmissibility_iff_le : σ.StrongAdmissibility ↔ σ ≤ stronglyAdmissible :=
  -- Extensions are sets of arguments, so only strong defence is left to compare.
  ⟨fun h F E hE ↦ ⟨σ.subset_args F E hE, h F E hE⟩, fun h F _ hE ↦ (h F hE).stronglyDefends⟩

/-- Strong admissibility implies admissibility. van der Torre, Vesic (2018), Observation 2. -/
theorem StrongAdmissibility.admissibility (h : σ.StrongAdmissibility) : σ.Admissibility :=
  -- Every extension is strongly admissible, and strongly admissible sets are admissible.
  fun F _ hE ↦ (strongAdmissibility_iff_le.1 h F hE).isAdmissible

/-! ### Semantics satisfying admissibility -/

/-- If every `σ`-extension is a `τ`-extension and `τ` satisfies admissibility, then so does `σ`. -/
theorem Admissibility.of_le {τ : Semantics U} (hτ : τ.Admissibility) (h : σ ≤ τ) :
    σ.Admissibility :=
  fun F E hE ↦ hτ F E (h F hE)

/-- Complete semantics satisfies admissibility. Baroni, Giacomin (2007), Table 1. -/
theorem complete_admissibility : (complete : Semantics U).Admissibility :=
  -- Complete extensions are admissible by definition.
  fun _ _ hco ↦ hco.isAdmissible

/-- Grounded semantics satisfies admissibility. Baroni, Giacomin (2007), Table 1. -/
theorem grounded_admissibility : (grounded : Semantics U).Admissibility :=
  complete_admissibility.of_le grounded_le_complete

/-- Preferred semantics satisfies admissibility. Baroni, Giacomin (2007), Table 1. -/
theorem preferred_admissibility : (preferred : Semantics U).Admissibility :=
  complete_admissibility.of_le preferred_le_complete

/-- Semi-stable semantics satisfies admissibility. Baroni, Giacomin (2007), Table 1. -/
theorem semiStable_admissibility : (semiStable : Semantics U).Admissibility :=
  preferred_admissibility.of_le semiStable_le_preferred

/-- Stable semantics satisfies admissibility. Baroni, Giacomin (2007), Table 1. -/
theorem stable_admissibility : (stable : Semantics U).Admissibility :=
  semiStable_admissibility.of_le stable_le_semiStable

/-- Ideal semantics satisfies admissibility. Baroni, Giacomin (2007), Table 1. -/
theorem ideal_admissibility : (ideal : Semantics U).Admissibility :=
  complete_admissibility.of_le ideal_le_complete

/-- Eager semantics satisfies admissibility. van der Torre, Vesic (2018), Table 1. -/
theorem eager_admissibility : (eager : Semantics U).Admissibility :=
  complete_admissibility.of_le eager_le_complete

/-! ### Naive and stage semantics -/

/-- Naive semantics satisfies conflict-freeness. -/
theorem naive_conflictFreeness : (naive : Semantics U).ConflictFreeness :=
  -- Naive extensions are conflict-free by definition.
  fun _ _ hna ↦ hna.isConflictFree

/-- Stage semantics satisfies conflict-freeness. -/
theorem stage_conflictFreeness : (stage : Semantics U).ConflictFreeness :=
  -- Stage extensions are conflict-free by definition.
  fun _ _ hstg ↦ hstg.isConflictFree

/-- Stage semantics does not satisfy defence: in the cycle `0 → 1 → 2 → 0`, `{0}` is a stage
extension, but it does not defend `0` against `2`.
van der Torre, Vesic (2018), Table 1 and Figure 1. -/
theorem stage_not_defence : ¬(stage : Semantics (Fin 3)).Defence := by
  intro h
  -- The cycle `0 → 1 → 2 → 0`.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 2), (2, 0)})
  have hstg : F.IsStage {0} := by decide
  have hdef : ¬F.Defends {0} 0 := by decide
  exact hdef (h _ {0} hstg 0 rfl)

/-- Naive semantics does not satisfy defence: otherwise stage semantics would satisfy it too, since
stage extensions are naive. van der Torre, Vesic (2018), Table 1. -/
theorem naive_not_defence : ¬(naive : Semantics (Fin 3)).Defence :=
  fun h ↦ stage_not_defence fun F E hstg ↦ h F E hstg.isNaive

/-- Stage semantics does not satisfy admissibility, since it does not satisfy defence.
van der Torre, Vesic (2018), Table 1. -/
theorem stage_not_admissibility : ¬(stage : Semantics (Fin 3)).Admissibility :=
  fun h ↦ stage_not_defence h.defence

/-- Naive semantics does not satisfy admissibility, since it does not satisfy defence.
van der Torre, Vesic (2018), Table 1. -/
theorem naive_not_admissibility : ¬(naive : Semantics (Fin 3)).Admissibility :=
  fun h ↦ naive_not_defence h.defence

/-! ### Semantics satisfying strong admissibility -/

/-- If every `σ`-extension is a `τ`-extension and `τ` satisfies strong admissibility, then so does
`σ`. -/
theorem StrongAdmissibility.of_le {τ : Semantics U} (hτ : τ.StrongAdmissibility) (h : σ ≤ τ) :
    σ.StrongAdmissibility :=
  fun F E hE ↦ hτ F E (h F hE)

/-- Strongly admissible semantics satisfies strong admissibility. -/
theorem stronglyAdmissible_strongAdmissibility :
    (stronglyAdmissible : Semantics U).StrongAdmissibility :=
  -- Strongly admissible sets strongly defend their members by definition.
  fun _ _ h ↦ h.stronglyDefends

/-- Strongly admissible semantics satisfies admissibility. -/
theorem stronglyAdmissible_admissibility : (stronglyAdmissible : Semantics U).Admissibility :=
  stronglyAdmissible_strongAdmissibility.admissibility

/-- Grounded semantics satisfies strong admissibility. Baroni, Giacomin (2007), Proposition 49. -/
theorem grounded_strongAdmissibility : (grounded : Semantics U).StrongAdmissibility :=
  stronglyAdmissible_strongAdmissibility.of_le grounded_le_stronglyAdmissible

/-! ### Semantics not satisfying strong admissibility -/

/-- Stable semantics does not satisfy strong admissibility: in `0 ⇄ 1`, the stable extension `{0}`
does not strongly defend `0` against `1`. Baroni, Giacomin (2007), Table 1. -/
theorem stable_not_strongAdmissibility : ¬(stable : Semantics (Fin 2)).StrongAdmissibility :=
  fun h ↦ twoCycle_not_le.1 (strongAdmissibility_iff_le.1 h)

/-- Semi-stable semantics does not satisfy strong admissibility. Baroni, Giacomin (2007),
Table 1. -/
theorem semiStable_not_strongAdmissibility :
    ¬(semiStable : Semantics (Fin 2)).StrongAdmissibility :=
  fun h ↦ stable_not_strongAdmissibility (h.of_le stable_le_semiStable)

/-- Preferred semantics does not satisfy strong admissibility. Baroni, Giacomin (2007),
Table 1. -/
theorem preferred_not_strongAdmissibility : ¬(preferred : Semantics (Fin 2)).StrongAdmissibility :=
  fun h ↦ semiStable_not_strongAdmissibility (h.of_le semiStable_le_preferred)

/-- Complete semantics does not satisfy strong admissibility. Baroni, Giacomin (2007),
Table 1. -/
theorem complete_not_strongAdmissibility : ¬(complete : Semantics (Fin 2)).StrongAdmissibility :=
  fun h ↦ preferred_not_strongAdmissibility (h.of_le preferred_le_complete)

/-- Admissible semantics does not satisfy strong admissibility. -/
theorem admissible_not_strongAdmissibility :
    ¬(admissible : Semantics (Fin 2)).StrongAdmissibility :=
  fun h ↦ complete_not_strongAdmissibility (h.of_le complete_le_admissible)

/-- Stage semantics does not satisfy strong admissibility. van der Torre, Vesic (2018),
Table 1. -/
theorem stage_not_strongAdmissibility : ¬(stage : Semantics (Fin 2)).StrongAdmissibility :=
  fun h ↦ stable_not_strongAdmissibility (h.of_le stable_le_stage)

/-- Naive semantics does not satisfy strong admissibility. van der Torre, Vesic (2018),
Table 1. -/
theorem naive_not_strongAdmissibility : ¬(naive : Semantics (Fin 2)).StrongAdmissibility :=
  fun h ↦ stage_not_strongAdmissibility (h.of_le stage_le_naive)

/-- Ideal semantics does not satisfy strong admissibility: in `0 → 0, 0 ⇄ 1`, the ideal extension
`{1}` does not strongly defend `1` against `0`. Baroni, Giacomin (2007), Table 1. -/
theorem ideal_not_strongAdmissibility : ¬(ideal : Semantics (Fin 2)).StrongAdmissibility :=
  fun h ↦ selfAttacker_twoCycle_not_le.2.2.1 (strongAdmissibility_iff_le.1 h)

/-- Eager semantics does not satisfy strong admissibility: in `0 → 0, 0 ⇄ 1`, the eager extension
`{1}` does not strongly defend `1` against `0`. van der Torre, Vesic (2018), Table 1. -/
theorem eager_not_strongAdmissibility : ¬(eager : Semantics (Fin 2)).StrongAdmissibility :=
  fun h ↦ selfAttacker_twoCycle_not_le.2.2.2 (strongAdmissibility_iff_le.1 h)

end AF.Semantics

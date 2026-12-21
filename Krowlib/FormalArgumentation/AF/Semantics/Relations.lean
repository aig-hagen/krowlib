/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Semantics.Basic

/-!
# Relations between semantics

The inclusions between the semantics, stated with the order on `AF.Semantics`, and counterexamples
for all inclusions that do not hold.

## Main results

* `AF.Semantics.stable_le_semiStable`, `AF.Semantics.semiStable_le_preferred`: Caminada (2006),
  Theorems 1 and 2.
* `AF.Semantics.preferred_le_complete`, `AF.Semantics.grounded_le_complete`: Dung (1995),
  Theorem 25.
* `AF.Semantics.ideal_le_complete`: Dung, Mancarella, Toni (2007), Theorem 2.1(ii).
* `AF.Semantics.eager_le_complete`: Caminada (2007), Theorem 4.
* `AF.Semantics.complete_le_admissible`: Dung (1995), Definition 23.
* `AF.Semantics.grounded_le_stronglyAdmissible`: Baroni, Giacomin (2007), Proposition 49.
* `AF.Semantics.stronglyAdmissible_le_admissible`: Caminada (2014), Theorem 2.
* `AF.Semantics.stable_le_stage`, `AF.Semantics.stage_le_naive`: Gaggl, Woltran (2011),
  Equation (1).
* `AF.Semantics.stronglyAdmissible_not_le_complete`, `AF.Semantics.naive_not_le_stage`,
  `AF.Semantics.twoCycle_not_le`, `AF.Semantics.selfAttacker_not_le`,
  `AF.Semantics.selfAttacker_twoCycle_not_le`, `AF.Semantics.twoCycle_threeCycle_not_le`: no other
  inclusions hold, except those that follow by transitivity.

## Implementation notes

* Only the direct inclusions are stated. All others follow by transitivity (`le_trans`), e.g.
  `stable_le_semiStable.trans semiStable_le_preferred`.
* The proofs for a single extension are in the files of the semantics.
* The non-inclusions are grouped by the framework that shows them. Only the strongest ones are
  stated. Every other one follows by transitivity.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
* M. Caminada, *Semi-stable semantics*, COMMA 2006.
* P. M. Dung, P. Mancarella, F. Toni, *Computing ideal sceptical argumentation*, Artificial
  Intelligence 171 (2007).
* M. Caminada, *Comparing two unique extension semantics for formal argumentation: ideal and eager*,
  BNAIC 2007.
* P. Baroni, M. Giacomin, *On principle-based evaluation of extension-based argumentation
  semantics*, Artificial Intelligence 171 (2007).
* M. Caminada, *Strong Admissibility Revisited*, COMMA 2014.
* S. A. Gaggl, S. Woltran, *Strong equivalence for argumentation semantics based on conflict-free
  sets*, ECSQARU 2011.
-/

@[expose] public section

namespace AF.Semantics

variable {U : Type*}

/-! ### Inclusions -/

/-- Every stable extension is a semi-stable extension. Caminada (2006), Theorem 1. -/
theorem stable_le_semiStable : (stable : Semantics U) ≤ semiStable :=
  fun _ _ hst ↦ hst.isSemiStable

/-- Every semi-stable extension is a preferred extension. Caminada (2006), Theorem 2. -/
theorem semiStable_le_preferred : (semiStable : Semantics U) ≤ preferred :=
  fun _ _ hss ↦ hss.isPreferred

/-- Every preferred extension is a complete extension. Dung (1995), Theorem 25(1). -/
theorem preferred_le_complete : (preferred : Semantics U) ≤ complete :=
  fun _ _ hpr ↦ hpr.isComplete

/-- The grounded extension is a complete extension. Dung (1995), Theorem 25(2). -/
theorem grounded_le_complete : (grounded : Semantics U) ≤ complete :=
  fun _ _ hgr ↦ hgr.isComplete

/-- The ideal extension is a complete extension. Dung, Mancarella, Toni (2007), Theorem 2.1(ii). -/
theorem ideal_le_complete : (ideal : Semantics U) ≤ complete :=
  fun _ _ hid ↦ hid.isComplete

/-- Every eager extension is a complete extension. Caminada (2007), Theorem 4. -/
theorem eager_le_complete : (eager : Semantics U) ≤ complete :=
  fun _ _ hea ↦ hea.isComplete

/-- Every complete extension is admissible. This is part of Dung (1995), Definition 23. -/
theorem complete_le_admissible : (complete : Semantics U) ≤ admissible :=
  fun _ _ hco ↦ hco.isAdmissible

/-- The grounded extension is strongly admissible. Baroni, Giacomin (2007), Proposition 49. -/
theorem grounded_le_stronglyAdmissible : (grounded : Semantics U) ≤ stronglyAdmissible :=
  fun _ _ hgr ↦ hgr.isStronglyAdmissible

/-- Every strongly admissible set is admissible. Caminada (2014), Theorem 2. -/
theorem stronglyAdmissible_le_admissible : (stronglyAdmissible : Semantics U) ≤ admissible :=
  fun _ _ h ↦ h.isAdmissible

/-- Every stable extension is a stage extension. Gaggl, Woltran (2011), Equation (1). -/
theorem stable_le_stage : (stable : Semantics U) ≤ stage :=
  fun _ _ hst ↦ hst.isStage

/-- Every stage extension is a naive extension. Gaggl, Woltran (2011), Equation (1). -/
theorem stage_le_naive : (stage : Semantics U) ≤ naive :=
  fun _ _ hstg ↦ hstg.isNaive

/-! ### Non-inclusions -/

/-- Strongly admissible sets need not be complete: if `0` is the only argument and not attacked,
then `∅` is strongly admissible, but it defends `0`. -/
theorem stronglyAdmissible_not_le_complete :
    ¬(stronglyAdmissible : Semantics (Fin 1)) ≤ complete := by
  -- `∅` is strongly admissible, but not complete.
  have hsa : (ofList 1 []).IsStronglyAdmissible ∅ := by decide
  have hco : ¬(ofList 1 []).IsComplete ∅ := by decide
  exact fun h ↦ hco (h _ hsa)

/-- Naive extensions need not be stage extensions: in `0 → 1`, `{1}` is naive, but `{0}` has a
larger range. -/
theorem naive_not_le_stage : ¬(naive : Semantics (Fin 2)) ≤ stage := by
  -- `{1}` is naive, but not a stage extension.
  have hna : (ofList 2 [(0, 1)]).IsNaive {1} := by decide
  have hstg : ¬(ofList 2 [(0, 1)]).IsStage {1} := by decide
  exact fun h ↦ hstg (h _ hna)

/-- Non-inclusions shown by `0 ⇄ 1`, the Nixon diamond of Dung (1995), Example 9. The stable
extensions are `{0}` and `{1}`, while `∅` is the grounded, the ideal and the eager extension, and
the only strongly admissible set. -/
theorem twoCycle_not_le :
    ¬(stable : Semantics (Fin 2)) ≤ stronglyAdmissible ∧
      ¬(stable : Semantics (Fin 2)) ≤ ideal ∧
      ¬(stable : Semantics (Fin 2)) ≤ eager ∧
      ¬(grounded : Semantics (Fin 2)) ≤ preferred ∧
      ¬(ideal : Semantics (Fin 2)) ≤ preferred ∧
      ¬(eager : Semantics (Fin 2)) ≤ preferred := by
  -- `{0}` is stable, but not strongly admissible, ideal or eager. `∅` is grounded, ideal and eager,
  -- but not preferred.
  have hst : (ofList 2 [(0, 1), (1, 0)]).IsStable {0} := by decide
  have hsa₀ : ¬(ofList 2 [(0, 1), (1, 0)]).IsStronglyAdmissible {0} := by decide
  have hid₀ : ¬(ofList 2 [(0, 1), (1, 0)]).IsIdeal {0} := by decide
  have hea₀ : ¬(ofList 2 [(0, 1), (1, 0)]).IsEager {0} := by decide
  have hgr : (ofList 2 [(0, 1), (1, 0)]).IsGrounded ∅ := by decide
  have hid : (ofList 2 [(0, 1), (1, 0)]).IsIdeal ∅ := by decide
  have hea : (ofList 2 [(0, 1), (1, 0)]).IsEager ∅ := by decide
  have hpr : ¬(ofList 2 [(0, 1), (1, 0)]).IsPreferred ∅ := by decide
  -- Each inclusion would carry the extension over to the other semantics.
  exact ⟨fun h ↦ hsa₀ (h _ hst),
    fun h ↦ hid₀ (h _ hst),
    fun h ↦ hea₀ (h _ hst),
    fun h ↦ hpr (h _ hgr),
    fun h ↦ hpr (h _ hid),
    fun h ↦ hpr (h _ hea)⟩

/-- Non-inclusions shown by `0 → 0, 0 → 1`. The only stage and the only naive extension is `{1}`,
which is not admissible. The only admissible set is `∅`. -/
theorem selfAttacker_not_le :
    ¬(stage : Semantics (Fin 2)) ≤ admissible ∧
      ¬(semiStable : Semantics (Fin 2)) ≤ naive ∧
      ¬(grounded : Semantics (Fin 2)) ≤ naive ∧
      ¬(ideal : Semantics (Fin 2)) ≤ naive ∧
      ¬(eager : Semantics (Fin 2)) ≤ naive := by
  -- `{1}` is a stage extension, but not admissible. `∅` is an extension under the other semantics,
  -- but not naive.
  have hstg : (ofList 2 [(0, 0), (0, 1)]).IsStage {1} := by decide
  have hadm : ¬(ofList 2 [(0, 0), (0, 1)]).IsAdmissible {1} := by decide
  have hss : (ofList 2 [(0, 0), (0, 1)]).IsSemiStable ∅ := by decide
  have hgr : (ofList 2 [(0, 0), (0, 1)]).IsGrounded ∅ := by decide
  have hid : (ofList 2 [(0, 0), (0, 1)]).IsIdeal ∅ := by decide
  have hea : (ofList 2 [(0, 0), (0, 1)]).IsEager ∅ := by decide
  have hna : ¬(ofList 2 [(0, 0), (0, 1)]).IsNaive ∅ := by decide
  -- Each inclusion would carry the extension over to the other semantics.
  exact ⟨fun h ↦ hadm (h _ hstg),
    fun h ↦ hna (h _ hss),
    fun h ↦ hna (h _ hgr),
    fun h ↦ hna (h _ hid),
    fun h ↦ hna (h _ hea)⟩

/-- Non-inclusions shown by `0 → 0, 0 ⇄ 1`. The grounded extension and only strongly admissible set
is `∅`, while `{1}` is the ideal and the eager extension.
Caminada (2007), Figure 2, with the arguments `A, B` numbered `1, 0`. -/
theorem selfAttacker_twoCycle_not_le :
    ¬(grounded : Semantics (Fin 2)) ≤ ideal ∧
      ¬(grounded : Semantics (Fin 2)) ≤ eager ∧
      ¬(ideal : Semantics (Fin 2)) ≤ stronglyAdmissible ∧
      ¬(eager : Semantics (Fin 2)) ≤ stronglyAdmissible := by
  -- `∅` is grounded, but not ideal or eager. `{1}` is ideal and eager, but not strongly admissible.
  have hgr : (ofList 2 [(0, 0), (0, 1), (1, 0)]).IsGrounded ∅ := by decide
  have hid₀ : ¬(ofList 2 [(0, 0), (0, 1), (1, 0)]).IsIdeal ∅ := by decide
  have hea₀ : ¬(ofList 2 [(0, 0), (0, 1), (1, 0)]).IsEager ∅ := by decide
  have hid : (ofList 2 [(0, 0), (0, 1), (1, 0)]).IsIdeal {1} := by decide
  have hea : (ofList 2 [(0, 0), (0, 1), (1, 0)]).IsEager {1} := by decide
  have hsa₁ : ¬(ofList 2 [(0, 0), (0, 1), (1, 0)]).IsStronglyAdmissible {1} := by decide
  -- Each inclusion would carry the extension over to the other semantics.
  exact ⟨fun h ↦ hid₀ (h _ hgr),
    fun h ↦ hea₀ (h _ hgr),
    fun h ↦ hsa₁ (h _ hid),
    fun h ↦ hsa₁ (h _ hea)⟩

/-- Non-inclusions shown by `0 ⇄ 1 → 2 → 3 → 4 → 2`. The preferred extensions are `{0}` and
`{1, 3}`, but only `{1, 3}` is semi-stable. So the ideal extension is `∅`, while the eager extension
is `{1, 3}`. Caminada (2007), Figure 3, with the arguments `A, …, E` numbered `0, …, 4`. -/
theorem twoCycle_threeCycle_not_le :
    ¬(preferred : Semantics (Fin 5)) ≤ semiStable ∧
      ¬(ideal : Semantics (Fin 5)) ≤ eager ∧
      ¬(eager : Semantics (Fin 5)) ≤ ideal := by
  -- `{0}` is preferred, but not semi-stable. `∅` is ideal, but not eager, and `{1, 3}` is eager,
  -- but not ideal.
  have hpr : (ofList 5 [(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 2)]).IsPreferred {0} := by
    decide
  have hss : ¬(ofList 5 [(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 2)]).IsSemiStable {0} := by
    decide
  have hid : (ofList 5 [(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 2)]).IsIdeal ∅ := by decide
  have hea₀ : ¬(ofList 5 [(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 2)]).IsEager ∅ := by decide
  have hea : (ofList 5 [(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 2)]).IsEager {1, 3} := by decide
  have hid₁ : ¬(ofList 5 [(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 2)]).IsIdeal {1, 3} := by
    decide
  -- Each inclusion would carry the extension over to the other semantics.
  exact ⟨fun h ↦ hss (h _ hpr),
    fun h ↦ hea₀ (h _ hid),
    fun h ↦ hid₁ (h _ hea)⟩

end AF.Semantics

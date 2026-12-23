/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Krowlib.InconsistencyManagement.Conflicts
public import Krowlib.Logic.Propositional.Entailment
public import Krowlib.DescriptionLogic.Basic
public import Mathlib.ModelTheory.Satisfiability

/-!
# Sanity checks for conflicts in knowledge bases

The logics of krowlib as instances of the general notions, and Brewka, Thimm, Ulbricht (2019),
Example 3.7(a), for propositional logic.

## Main definitions

* `Inconsistency.Examples.K`: the propositional knowledge base `{a, a ⇒ b, ¬b, c, ¬c}`.

## References

* G. Brewka, M. Thimm, M. Ulbricht, *Strong inconsistency*, Artificial Intelligence 267 (2019).
-/

@[expose] public section

namespace Inconsistency.Examples

/-! ### The logics of krowlib are monotonic

So the results on monotonic logics apply to them. -/

/-- Propositional logic is monotonic. -/
example {U : Type*} : Antitone (PL.Satisfiable (U := U)) :=
  -- A subset of a satisfiable set is satisfiable.
  fun _ _ h hsat ↦ hsat.mono h

/-- First-order logic is monotonic. -/
example {L : FirstOrder.Language} : Antitone fun T : L.Theory ↦ T.IsSatisfiable :=
  -- A subset of a satisfiable theory is satisfiable.
  fun _ _ h hsat ↦ hsat.mono h

/-- Every description logic is monotonic. -/
example {𝒞 NC NR NI : Type} [DL.ConceptLanguage 𝒞 NC NR NI] :
    Antitone fun T : DL.TBox 𝒞 ↦ DL.Consistent T :=
  -- A subset of a consistent TBox is consistent.
  fun _ _ h hcon ↦ hcon.mono h

/-! ### Propositional logic -/

section Propositional

open PL PL.Formula

/-- The atom `a`. -/
abbrev a : Formula (Fin 3) := atom 0

/-- The atom `b`. -/
abbrev b : Formula (Fin 3) := atom 1

/-- The atom `c`. -/
abbrev c : Formula (Fin 3) := atom 2

/-- The knowledge base `{a, a ⇒ b, ¬b, c, ¬c}`.
Brewka, Thimm, Ulbricht (2019), Example 3.7(a). -/
abbrev K : Finset (Formula (Fin 3)) := {a, a ⟹ b, ∼b, c, ∼c}

/-- The minimal inconsistent subsets of `K` are `{a, a ⇒ b, ¬b}` and `{c, ¬c}`.
Brewka, Thimm, Ulbricht (2019), Example 3.7(a). -/
theorem minInconsistent_K : minInconsistent Satisfiable K = {{a, a ⟹ b, ∼b}, {c, ∼c}} := by
  -- Among the subsets of `K`, exactly these two are minimal inconsistent.
  have h : ∀ M ∈ K.powerset, M ∈ minInconsistent Satisfiable K ↔
      M = {a, a ⟹ b, ∼b} ∨ M = {c, ∼c} := by decide +kernel
  ext M
  -- All sets on both sides are subsets of `K`.
  refine ⟨fun hM ↦ (h M (Finset.mem_powerset.2 (mem_minInconsistent.1 hM).prop.1)).1 hM,
    fun hM ↦ (h M ?_).2 hM⟩
  rcases hM with rfl | rfl <;> decide

/-- `K` has 6 maximal consistent subsets. Brewka, Thimm, Ulbricht (2019), Example 3.7(a). -/
theorem card_maxConsistent_K :
    (K.powerset.filter (· ∈ maxConsistent Satisfiable K)).card = 6 := by
  -- Check all subsets of `K`.
  decide +kernel

/-- `{a, c}` is a minimal hitting set of the minimal inconsistent subsets of `K`: by the hitting set
duality, since `{a ⇒ b, ¬b, ¬c}` is maximal consistent. -/
example : Minimal (IsHittingSet (minInconsistent Satisfiable K)) {a, c} := by
  -- Propositional logic is monotonic, and `{a, c} ⊆ K`.
  refine (minimal_isHittingSet_minInconsistent_iff (fun _ _ h hsat ↦ hsat.mono h) (by decide)).2 ?_
  -- Check that the remaining formulas are a maximal consistent subset.
  decide +kernel

end Propositional

end Inconsistency.Examples

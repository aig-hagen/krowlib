/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.BeliefChange.AGM.LeviHarper
public import Krowlib.Logic.Tarskian.FromPropositional

/-!
# Withdrawal functions and superexpansion

The Levi identity turns every withdrawal function, i.e. every contraction without the recovery
postulate, into a basic revision. This file shows that recovery is needed for the next step:
conjunctive overlap for a withdrawal function does not imply superexpansion for its revision.

## Main results

* `AGM.exists_isWithdrawal_not_superexpansion`: a withdrawal function that satisfies conjunctive
  overlap, while the revision defined by the Levi identity violates superexpansion.

## Implementation notes

* The counterexample is a withdrawal function in propositional logic with two atoms `0` and `1`. It
  is described by sets of interpretations: withdrawing `φ` from the theory of the interpretation `∅`
  gives the theory of `Withdrawal.worlds N`, where `N` is the set of interpretations that violate
  `φ`. Recovery fails, since `worlds N` may contain interpretations other than `∅` outside `N`.

## References

* P. Gärdenfors, *Knowledge in Flux: Modeling the Dynamics of Epistemic States*, MIT Press (1988).
-/

@[expose] public section

namespace AGM

open Tarskian

namespace Withdrawal

/-- The interpretations that are possible after the withdrawal of a formula that is violated exactly
by the interpretations in `N`. Before the withdrawal only `∅` is possible. If `N` contains `∅` or is
empty, nothing changes. Otherwise add `{0}` and `{1}` if `{1} ∈ N`; else add `{0, 1}` if it is in
`N`; else add `{0}`. -/
def worlds (N : Set (Set (Fin 2))) : Set (Set (Fin 2)) :=
  {I | I = ∅ ∨ (∅ ∉ N ∧ (({1} ∈ N ∧ (I = {0} ∨ I = {1})) ∨
    ({1} ∉ N ∧ {0, 1} ∈ N ∧ I = {0, 1}) ∨ ({1} ∉ N ∧ {0, 1} ∉ N ∧ {0} ∈ N ∧ I = {0})))}

/-- There are four interpretations over two atoms. -/
theorem eq_or (I : Set (Fin 2)) : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by
  -- An interpretation is determined by whether it contains `0` and whether it contains `1`.
  by_cases h₀ : 0 ∈ I <;> by_cases h₁ : 1 ∈ I <;> simp [Set.ext_iff, Fin.forall_fin_two, h₀, h₁]

/-- If some interpretation is in `N`, then one of the possible interpretations is. This gives the
success postulate. -/
theorem exists_mem_worlds {N : Set (Set (Fin 2))} (hN : N.Nonempty) : ∃ I ∈ worlds N, I ∈ N := by
  obtain ⟨J, hJ⟩ := hN
  -- Go through the cases of the definition; the interpretation in `N` is the one that is added.
  by_cases h : ∅ ∈ N
  · exact ⟨∅, .inl rfl, h⟩
  by_cases h₁ : {1} ∈ N
  · exact ⟨{1}, .inr ⟨h, .inl ⟨h₁, .inr rfl⟩⟩, h₁⟩
  by_cases h₂ : {0, 1} ∈ N
  · exact ⟨{0, 1}, .inr ⟨h, .inr (.inl ⟨h₁, h₂, rfl⟩)⟩, h₂⟩
  -- The only remaining interpretation is `{0}`.
  have h₀ : {0} ∈ N := by rcases eq_or J with rfl | rfl | rfl | rfl <;> tauto
  exact ⟨{0}, .inr ⟨h, .inr (.inr ⟨h₁, h₂, h₀, rfl⟩)⟩, h₀⟩

/-- What is possible for a union is possible for one of its parts. This gives conjunctive
overlap. -/
theorem worlds_union (N N' : Set (Set (Fin 2))) : worlds (N ∪ N') ⊆ worlds N ∪ worlds N' := by
  -- Unfold the definition; the claim is propositional reasoning about which interpretations are in
  -- `N` and `N'`.
  intro I
  simp only [worlds, Set.mem_union, Set.mem_ofPred_eq]
  tauto

end Withdrawal

open Withdrawal in
/-- Superexpansion of the revision defined by the Levi identity does not follow from conjunctive
overlap for withdrawal functions. So Gärdenfors (1988), Theorem 3.3(a), needs recovery, which is not
among the assumptions stated there; with recovery it holds, see
`IsBasicContraction.superexpansion_levi`. -/
theorem exists_isWithdrawal_not_superexpansion :
    ∃ (K : Set (PL.Formula (Fin 2))) (con : PL.Formula (Fin 2) → Set (PL.Formula (Fin 2))),
      (PL.satisfactionSystem (Fin 2)).toConsequenceSystem.IsClosed K ∧
      IsWithdrawal (PL.satisfactionSystem (Fin 2)).toConsequenceSystem K con ∧
      Contraction.ConjunctiveOverlap con ∧
      ¬Revision.Superexpansion (PL.satisfactionSystem (Fin 2)).toConsequenceSystem
        (levi (PL.satisfactionSystem (Fin 2)).toConsequenceSystem con) := by
  -- Withdrawing `φ` from the theory of `∅` gives the theory of `worlds {I | I ⊭ φ}`.
  let S := PL.satisfactionSystem (Fin 2)
  refine ⟨S.theoryOf {∅}, fun φ ↦ S.theoryOf (worlds {I | ¬S.Sat I φ}),
    SatisfactionSystem.isClosed_theoryOf _, ?_, ?_, ?_⟩
  · -- It is a withdrawal function. Closure holds since the results are theories.
    refine ⟨fun φ ↦ SatisfactionSystem.isClosed_theoryOf _, fun φ ψ hψ I hI ↦ ?_, fun φ hφ ↦ ?_,
      fun φ hφ hmem ↦ ?_, fun φ ψ h ↦ ?_⟩
    · -- Inclusion: `∅` stays possible.
      exact hψ I (.inl hI)
    · -- Vacuity: if `∅` violates `φ`, then only `∅` is possible.
      have h : ¬S.Sat ∅ φ := fun h ↦ hφ fun I hI ↦ hI ▸ h
      congr 1
      ext I
      simp [worlds, h]
    · -- Success: if some interpretation violates `φ`, then a possible one does.
      have hne : {I | ¬S.Sat I φ}.Nonempty := by
        by_contra hempty
        exact hφ fun I _ ↦ by_contra fun hI ↦ hempty ⟨I, hI⟩
      obtain ⟨I, hI, hIφ⟩ := exists_mem_worlds hne
      exact hIφ (hmem I hI)
    · -- Extensionality: equivalent formulas are violated by the same interpretations.
      have hsat : ∀ I, S.Sat I φ ↔ S.Sat I ψ := by
        have hm := congrArg S.models h
        rw [SatisfactionSystem.models_toConsequenceSystem,
          SatisfactionSystem.models_toConsequenceSystem] at hm
        exact fun I ↦ by simpa using Set.ext_iff.1 hm I
      simp only [hsat]
  · -- Conjunctive overlap: `φ ⊓ ψ` is violated by the interpretations that violate `φ` or `ψ`.
    rintro φ ψ χ ⟨hφ, hψ⟩ I hI
    have hunion : {I | ¬S.Sat I (φ ⊓ ψ)} = {I | ¬S.Sat I φ} ∪ {I | ¬S.Sat I ψ} := by
      ext I
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      exact (not_congr (SatisfactionSystem.IsClassical.sat_and I φ ψ)).trans not_and_or
    rw [hunion] at hI
    exact (worlds_union _ _ hI).elim (hφ I) (hψ I)
  · -- Superexpansion fails for `φ = 0 ∨ 1`, `ψ = 0`: revising by `φ ⊓ ψ` gives the belief `1`.
    intro h
    have hmem := h (.atom 0 ⊔ .atom 1) (.atom 0) (a := .atom 1) ?_
    · -- But revising by `φ` and then adding `ψ` does not: `{0}` satisfies all formulas believed
      -- then, and not `1`.
      refine absurd (hmem {0} ?_) (by simp)
      rintro χ (rfl | hχ)
      · -- `{0}` satisfies `ψ`.
        simp
      · -- `{0}` satisfies `φ`, and it is possible after the withdrawal of `∼φ`, since `{1}`
        -- satisfies `φ` and `∅` does not.
        refine hχ {0} ?_
        rintro θ (rfl | hθ)
        · exact .inl (by simp)
        · refine hθ {0} (.inr ⟨?_, .inl ⟨?_, .inl rfl⟩⟩) <;>
            simp [S]
    · -- For the first belief: `{0, 1}` satisfies `φ ⊓ ψ` and `{1}` does not, so after withdrawing
      -- `∼(φ ⊓ ψ)` only `∅` and `{0, 1}` are possible. Both satisfy `φ ⊓ ψ ⟹ 1`.
      refine ConsequenceSystem.mem_insert_iff.2 (ConsequenceSystem.mem_of_mem ?_)
      rintro I (rfl | ⟨-, ⟨h₁, -⟩ | ⟨-, -, rfl⟩ | ⟨-, h₂, -⟩⟩)
      · simp [S]
      · exact absurd h₁ (by simp [S])
      · simp [S]
      · exact absurd h₂ (by simp [S])

end AGM

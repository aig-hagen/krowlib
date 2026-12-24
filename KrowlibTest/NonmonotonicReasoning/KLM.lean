/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.FromPropositional
public import Krowlib.NonmonotonicReasoning.KLM.KnowledgeBase
public import Krowlib.NonmonotonicReasoning.KLM.Rational

/-!
# Sanity checks for nonmonotonic consequence relations

The example of the penguins: birds normally fly, penguins are birds, and penguins normally do not
fly. A ranked model with two states satisfies this, so rational relations need not be monotonic.
Classical entailment is monotonic.
-/

@[expose] public section

namespace KLM.Examples

open Tarskian PL ConsequenceSystem

/-! ### Classical entailment -/

/-- Classical entailment between formulas is a monotonic consequence relation. -/
theorem isMonotonic_entails {L : Type*} [Connectives L] {C : ConsequenceSystem L}
    [C.IsClassical] : IsMonotonic C fun α β ↦ β ∈ C {α} := by
  -- By the deduction theorem, `β` follows from `α` iff `α ⟹ β` is a tautology.
  have h : (fun α β ↦ β ∈ C {α}) = fun α β ↦ (α ⟹ β) ∈ C ∅ := by
    funext α β
    rw [← mem_insert_iff, insert_empty_eq]
  exact h ▸ isMonotonic_imp_mem ∅

/-- So it belongs to all systems, in particular to CM and R. -/
example {L : Type*} [Connectives L] {C : ConsequenceSystem L} [C.IsClassical] :
    IsCumulativeMonotonic C (fun α β ↦ β ∈ C {α}) ∧ IsRational C fun α β ↦ β ∈ C {α} :=
  -- The system M contains both.
  ⟨isMonotonic_entails.isCumulativeMonotonic, isMonotonic_entails.isRational⟩

/-! ### Penguins -/

/-- The atom "is a bird". -/
abbrev bird : Formula (Fin 3) := .atom 0

/-- The atom "is a penguin". -/
abbrev penguin : Formula (Fin 3) := .atom 1

/-- The atom "flies". -/
abbrev flies : Formula (Fin 3) := .atom 2

/-- A model with two states: a flying bird that is no penguin, and a penguin that does not fly. The
first one is preferred. -/
def birds : PreferentialModel (satisfactionSystem (Fin 3)) Bool where
  label s := if s then {0, 1} else {0, 2}
  prec s t := s = false ∧ t = true
  isStrictOrder :=
    { irrefl := by decide
      trans := by decide }
  smooth α := by
    -- The state `false` is minimal in every set that contains it. The state `true` is minimal in
    -- the other ones.
    intro s hs
    by_cases h : (satisfactionSystem (Fin 3)).Sat {0, 2} α
    · have hmin : IsMinimalIn (fun s t : Bool ↦ s = false ∧ t = true)
          {s | (satisfactionSystem (Fin 3)).Sat (if s then {0, 1} else {0, 2}) α} false :=
        ⟨by simpa using h, by simp⟩
      cases s with
      | false => exact .inl hmin
      | true => exact .inr ⟨false, hmin, rfl, rfl⟩
    · refine .inl ⟨hs, fun t ht hts ↦ h ?_⟩
      simpa [hts.1] using ht

/-- Birds normally fly: the only minimal state with a bird is the flying one. -/
theorem birds_infers_bird_flies : birds.Infers bird flies := by
  intro s hs
  cases s with
  -- The flying bird flies.
  | false => simp [birds]
  -- The penguin is not minimal, since the other state also has a bird.
  | true => exact absurd ⟨rfl, rfl⟩ (hs.2 false (by simp [birds]))

/-- Penguins are birds, and they normally do not fly. -/
example : birds.Infers penguin bird ∧ birds.Infers penguin (∼flies) := by
  -- Only the state `true` has a penguin.
  constructor <;> intro s hs <;> cases s <;> simp_all [birds, IsMinimalIn]

/-- Birds that are penguins do not normally fly. -/
theorem birds_not_infers_and : ¬birds.Infers (bird ⊓ penguin) flies := by
  -- The state `true` is the only one with a bird that is a penguin, and it does not fly.
  intro h
  have := h true ⟨by simp [birds], fun t ht hts ↦ by simp [birds, hts.1] at ht⟩
  simp [birds] at this

/-- The model is ranked, so its consequence relation is rational. -/
example : IsRational (satisfactionSystem (Fin 3)).toConsequenceSystem birds.Infers :=
  -- Modularity can be checked for the two states.
  PreferentialModel.IsRanked.isRational_infers (W := birds) (by
    intro s t u
    change (s = false ∧ t = true) → (u = false ∧ t = true) ∨ (s = false ∧ u = true)
    revert s t u
    decide)

/-- Rational consequence relations need not be monotonic. -/
example : ¬Rule.Monotonicity birds.Infers (satisfactionSystem (Fin 3)).toConsequenceSystem := by
  -- Birds normally fly, but birds that are penguins do not.
  refine fun h ↦ birds_not_infers_and (h _ bird _ ?_ birds_infers_bird_flies)
  exact fun I _ ↦ by simp; tauto

end KLM.Examples

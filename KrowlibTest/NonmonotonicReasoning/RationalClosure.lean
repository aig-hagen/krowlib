/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.FromPropositional
public import Krowlib.NonmonotonicReasoning.KLM.Monotonic
public import Krowlib.NonmonotonicReasoning.KLM.RationalClosure

/-!
# Sanity checks for rational closure

The knowledge base about penguins: birds normally fly, penguins are normally birds, and penguins
normally do not fly. Its rational closure ignores irrelevant information, such as the color of a
bird, which preferential entailment does not.
-/

@[expose] public section

namespace KLM.PenguinExample

open Tarskian PL ConsequenceSystem

/-- The consequence operator of propositional logic over four atoms. -/
abbrev Cn : ConsequenceSystem (Formula (Fin 4)) := (satisfactionSystem (Fin 4)).toConsequenceSystem

/-- The atom "is a bird". -/
abbrev bird : Formula (Fin 4) := .atom 0

/-- The atom "is a penguin". -/
abbrev penguin : Formula (Fin 4) := .atom 1

/-- The atom "flies". -/
abbrev flies : Formula (Fin 4) := .atom 2

/-- The atom "is red". -/
abbrev red : Formula (Fin 4) := .atom 3

/-- Birds normally fly, penguins are normally birds, and penguins normally do not fly. -/
def K : Set (Formula (Fin 4) × Formula (Fin 4)) :=
  {(bird, flies), (penguin, bird), (penguin, ∼flies)}

/-- A formula is not exceptional if some interpretation satisfies it and the material counterpart of
the knowledge base. -/
theorem not_exceptional {K' : Set (Formula (Fin 4) × Formula (Fin 4))} {α : Formula (Fin 4)}
    (I : Set (Fin 4)) (hI : ∀ p ∈ K', p.1.Satisfies I → p.2.Satisfies I) (hα : α.Satisfies I) :
    ¬Exceptional Cn K' α := by
  -- Otherwise `∼α` would follow from the material counterpart.
  rw [exceptional_iff]
  exact fun h ↦ h I (by rintro _ ⟨p, hp, rfl⟩; exact hI p hp) hα

/-- Birds are not exceptional: some birds fly and are no penguins. -/
theorem not_exceptional_bird : ¬Exceptional Cn K bird :=
  -- The interpretation of a flying bird.
  not_exceptional {0, 2} (by simp [K]) (by simp)

/-- Penguins are exceptional: they would have to fly, as birds, and not to fly. -/
theorem exceptional_penguin : Exceptional Cn K penguin := by
  -- No interpretation satisfies `penguin` and the material counterpart.
  rw [exceptional_iff]
  intro I hI
  have h₁ := hI _ ⟨_, .inl rfl, rfl⟩
  have h₂ := hI _ ⟨_, .inr (.inl rfl), rfl⟩
  have h₃ := hI _ ⟨_, .inr (.inr rfl), rfl⟩
  simp at h₁ h₂ h₃ ⊢
  tauto

/-- In the rational closure, red birds normally fly. -/
example : RationalClosure Cn K (bird ⊓ red) flies := by
  -- Red birds have rank `0`, and red birds that do not fly have a larger rank.
  refine .inl (rank_lt_rank_iff.2 ⟨0, ?_, ?_⟩) <;> rw [level_zero]
  · exact not_exceptional {0, 2, 3} (by simp [K]) (by simp)
  · -- The material counterpart says that birds fly.
    rw [exceptional_iff]
    intro I hI
    have h₁ := hI _ ⟨_, .inl rfl, rfl⟩
    simp at h₁ ⊢
    tauto

/-- In the rational closure, red penguins normally do not fly, although they are birds. -/
example : RationalClosure Cn K (penguin ⊓ red) (∼flies) := by
  -- Red penguins have rank `1`: the assertion about birds is no longer in the first level.
  refine .inl (rank_lt_rank_iff.2 ⟨0 + 1, ?_, ?_⟩)
  · refine not_exceptional {0, 1, 3} (fun p hp ↦ ?_) (by simp)
    rw [level_add_one, level_zero] at hp
    obtain ⟨rfl | rfl | rfl, hexc⟩ := hp
    · exact absurd hexc not_exceptional_bird
    · simp
    · simp
  · -- Red penguins that fly have a larger rank: the assertion that penguins do not fly is still
    -- in the first level.
    rw [exceptional_iff]
    intro I hI
    have hmem : (penguin, ∼flies) ∈ level Cn K (0 + 1) := by
      rw [level_add_one, level_zero]
      exact ⟨.inr (.inr rfl), exceptional_penguin⟩
    have h₁ := hI _ ⟨_, hmem, rfl⟩
    simp at h₁ ⊢
    tauto

/-- The knowledge base is finite, so this relation is its rational closure in the sense of the
definition by preference. -/
example : IsRationalClosure Cn K (RationalClosure Cn K) :=
  -- Finite knowledge bases are admissible.
  isRationalClosure_rationalClosure (isAdmissible_of_finite (by simp [K]))

/-- A preferential model with two states: a flying bird, which is preferred, and a red bird that
does not fly. -/
def redBirds : PreferentialModel (satisfactionSystem (Fin 4)) Bool where
  label s := if s then {0, 3} else {0, 2}
  prec s t := s = false ∧ t = true
  isStrictOrder :=
    { irrefl := by decide
      trans := by decide }
  smooth α := by
    -- The state `false` is minimal in every set that contains it, and `true` in the other ones.
    intro s hs
    by_cases h : (satisfactionSystem (Fin 4)).Sat {0, 2} α
    · have hmin : IsMinimalIn (fun s t : Bool ↦ s = false ∧ t = true)
          {s | (satisfactionSystem (Fin 4)).Sat (if s then {0, 3} else {0, 2}) α} false :=
        ⟨by simpa using h, by simp⟩
      cases s with
      | false => exact .inl hmin
      | true => exact .inr ⟨false, hmin, rfl, rfl⟩
    · refine .inl ⟨hs, fun t ht hts ↦ h ?_⟩
      simpa [hts.1] using ht

/-- Preferential entailment does not tell whether red birds normally fly. So the rational closure
properly extends the preferential closure. -/
example : ¬PreferentialClosure Cn K (bird ⊓ red) flies := by
  -- The model satisfies the knowledge base, but its minimal red bird does not fly.
  intro h
  have hK : Satisfies redBirds.Infers K := by
    rintro _ (rfl | rfl | rfl) s hs
    · -- The minimal bird is the flying one.
      cases s with
      | false => simp [redBirds]
      | true => exact absurd ⟨rfl, rfl⟩ (hs.2 false (by simp [redBirds]))
    · -- There are no penguins in the model.
      cases s <;> simp [redBirds, IsMinimalIn] at hs
    · cases s <;> simp [redBirds, IsMinimalIn] at hs
  have hred := h _ redBirds.isPreferential_infers hK true
    ⟨by simp [redBirds], fun t ht hts ↦ by simp [redBirds, hts.1] at ht⟩
  simp [redBirds] at hred

/-- In the material reading of the knowledge base there are no penguins. So monotonic entailment is
too strong for it: penguins would fly. -/
example (R : Formula (Fin 4) → Formula (Fin 4) → Prop) (hR : IsMonotonic Cn R)
    (hK : Satisfies R K) : R penguin flies :=
  -- `∼penguin` follows from the material counterpart, and hence `penguin ⟹ flies`.
  forall_isMonotonic_iff.2 (mem_of_taut₁ (exceptional_iff.1 exceptional_penguin)
    fun v hv ↦ (v.holds_imp _ _).2 fun hp ↦ absurd hp ((v.holds_not _).1 hv)) R hR hK

end KLM.PenguinExample

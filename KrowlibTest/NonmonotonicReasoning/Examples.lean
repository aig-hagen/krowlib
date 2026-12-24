/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.FromPropositional
public import Krowlib.NonmonotonicReasoning.KLM.Horn

/-!
# Examples of preferential entailment

The Nixon diamond and the penguin triangle of Kraus, Lehmann, Magidor (1990), Examples 5.19 and
5.20: assertions that are preferentially entailed, derived with the rules of the system P. The
assertions of both knowledge bases without negation are Horn assertions.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990).
-/

@[expose] public section

namespace KLM.Examples

open Tarskian ConsequenceSystem

variable {L : Type*} [Connectives L] {C : ConsequenceSystem L} [C.IsClassical]

/-! ### Penguin triangle -/

section Penguin

variable (p b f : L)

/-- Penguins are birds, penguins do not fly, and birds fly, each time normally. Kraus, Lehmann,
Magidor (1990), Example 5.20. -/
def triangle : Set (L × L) := {(p, b), (p, ∼f), (b, f)}

/-- Penguins that are birds normally do not fly: the more specific information is used. Kraus,
Lehmann, Magidor (1990), Example 5.20, item 1. -/
example : PreferentialClosure C (triangle p b f) (p ⊓ b) (∼f) := fun _ hR hK ↦
  -- By cautious monotonicity.
  hR.cautiousMonotonicity _ _ _ (hK (p, b) (.inl rfl)) (hK (p, ∼f) (.inr (.inl rfl)))

/-- Birds are normally no penguins. Kraus, Lehmann, Magidor (1990), Example 5.20, item 3. -/
example : PreferentialClosure C (triangle p b f) b (∼p) := by
  intro R hR hK
  -- By the first two assertions `p ⊓ b |~ ∼f`, so `b |~ p ⟹ ∼f` by the rule S. Combine this with
  -- `b |~ f`.
  have h₁ : R (b ⊓ p) (∼f) := hR.congr_left (hR.cautiousMonotonicity _ _ _
    (hK (p, b) (.inl rfl)) (hK (p, ∼f) (.inr (.inl rfl)))) fun v ↦ by simp; tauto
  exact hR.weaken₂ (hR.s _ _ _ h₁) (hK (b, f) (.inr (.inr rfl))) fun v ↦ by simp; tauto

end Penguin

/-! ### Nixon diamond -/

section Diamond

variable (t p s e : L)

/-- Teenagers are poor, teenagers are students, poor persons are employed, and students are not
employed, each time normally. Kraus, Lehmann, Magidor (1990), Example 5.19. -/
def diamond : Set (L × L) := {(t, p), (t, s), (p, e), (s, ∼e)}

/-- People are normally not poor students. Kraus, Lehmann, Magidor (1990), Example 5.19. -/
example : PreferentialClosure C (diamond t p s e) ⊤ (∼(p ⊓ s)) := by
  intro R hR hK
  -- By the rule S, `⊤ |~ p ⟹ e` and `⊤ |~ s ⟹ ∼e`.
  have h₁ : R ⊤ (p ⟹ e) := hR.s _ _ _ (hR.congr_left (hK (p, e) (.inr (.inr (.inl rfl))))
    fun v ↦ by simp)
  have h₂ : R ⊤ (s ⟹ ∼e) := hR.s _ _ _ (hR.congr_left (hK (s, ∼e) (.inr (.inr (.inr rfl))))
    fun v ↦ by simp)
  exact hR.weaken₂ h₁ h₂ fun v ↦ by simp; tauto

/-- People are normally no teenagers. Kraus, Lehmann, Magidor (1990), Example 5.19. -/
example : PreferentialClosure C (diamond t p s e) ⊤ (∼t) := by
  intro R hR hK
  -- By the rule S, all material counterparts are consequences of `⊤`.
  have hS : ∀ {α β}, R α β → R ⊤ (α ⟹ β) := fun h ↦
    hR.s _ _ _ (hR.congr_left h fun v ↦ by simp)
  -- A teenager would be poor and a student, hence employed and not employed.
  have h₁ : R ⊤ (t ⟹ e) := hR.weaken₂ (hS (hK (t, p) (.inl rfl)))
    (hS (hK (p, e) (.inr (.inr (.inl rfl))))) fun v ↦ by simp; tauto
  have h₂ : R ⊤ (t ⟹ ∼e) := hR.weaken₂ (hS (hK (t, s) (.inr (.inl rfl))))
    (hS (hK (s, ∼e) (.inr (.inr (.inr rfl))))) fun v ↦ by simp; tauto
  exact hR.weaken₂ h₁ h₂ fun v ↦ by simp; tauto

end Diamond

/-! ### Horn assertions -/

/-- The first assertion of the penguin triangle is a Horn assertion. -/
example : IsHorn ((.atom 0, .atom 1) : PL.Formula ℕ × PL.Formula ℕ) :=
  -- The antecedent is an atom, and so is the consequent.
  ⟨.atom 0, .inl ⟨1, rfl⟩⟩

end KLM.Examples

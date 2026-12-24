/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.NonmonotonicReasoning.KLM.Counterexamples
public import Krowlib.NonmonotonicReasoning.KLM.KnowledgeBase
public import Krowlib.NonmonotonicReasoning.KLM.Preference

/-!
# Perfect extensions

A rational extension of a knowledge base is perfect if each of its assertions is supported by the
preferential closure. Such extensions need not exist, which motivates the definition of rational
closure by a preference between rational extensions. Lehmann, Magidor (1992), Section 5.2.

## Main definitions

* `KLM.IsSupported C P α β`: some assertion `γ |~ β` of `P` with `α ⊨ γ` supports `α |~ β`.
* `KLM.IsPerfectExtension C K R`: `R` is a rational extension of `K` whose assertions are supported.

## Main results

* `KLM.IsPreferential.isSupported_bot_iff`, `KLM.IsPreferential.isSupported_top_iff`: assertions
  `α |~ ⊥` and `⊤ |~ α` are only supported if they are contained. Lehmann, Magidor (1992),
  Lemma 5.4.
* `KLM.not_exists_isPerfectExtension`: a finite knowledge base without perfect extension. Lehmann,
  Magidor (1992), Lemma 5.3.

## References

* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

namespace KLM

open Tarskian ConsequenceSystem SatisfactionSystem

section Definitions

variable {L : Type*} [Connectives L] (C : ConsequenceSystem L) (K : Set (L × L))
  {P : L → L → Prop} {α β : L}

/-- The assertion `α |~ β` is supported by `P`: there is a formula `γ` with `α ⊨ γ` such that `P`
contains `γ |~ β`. Lehmann, Magidor (1992), Definition 5.1. -/
def IsSupported (P : L → L → Prop) (α β : L) : Prop := ∃ γ, (α ⟹ γ) ∈ C ∅ ∧ P γ β

/-- `R` is a perfect extension of `K`: a rational relation that contains `K`, all of whose
assertions are supported by the preferential closure of `K`. Lehmann, Magidor (1992), Definition
5.2. -/
structure IsPerfectExtension (R : L → L → Prop) : Prop where
  /-- A perfect extension is rational. -/
  isRational : IsRational C R
  /-- A perfect extension contains the knowledge base. -/
  satisfies : Satisfies R K
  /-- Each assertion is supported by the preferential closure. -/
  isSupported : ∀ α β, R α β → IsSupported C (PreferentialClosure C K) α β

variable {C} [C.IsClassical]

/-- An assertion `α |~ ⊥` is supported by a preferential relation iff it is contained in it.
Lehmann, Magidor (1992), Lemma 5.4. -/
theorem IsPreferential.isSupported_bot_iff (hP : IsPreferential C P) :
    IsSupported C P α ⊥ ↔ P α ⊥ := by
  constructor
  · -- (→) If `α ⊨ γ` and `γ |~ ⊥`, then `γ |~ α`. Add this to the premise: `γ ⊓ α` is equivalent to
    -- `α`.
    rintro ⟨γ, hγ, hbot⟩
    have hα : P γ α := hP.weaken hbot fun v hv ↦ (v.not_holds_bot hv).elim
    exact hP.leftLogicalEquivalence (γ ⊓ α) α ⊥ (mem_of_taut₁ hγ fun v ↦ by simp)
      (hP.cautiousMonotonicity γ α ⊥ hα hbot)
  · -- (←) `α` supports itself.
    exact fun h ↦ ⟨α, mem_of_taut₀ fun v ↦ by simp, h⟩

/-- An assertion `⊤ |~ β` is supported by a preferential relation iff it is contained in it.
Lehmann, Magidor (1992), Lemma 5.4. -/
theorem IsPreferential.isSupported_top_iff (hP : IsPreferential C P) :
    IsSupported C P ⊤ β ↔ P ⊤ β := by
  constructor
  · -- (→) If `⊤ ⊨ γ`, then `γ` is equivalent to `⊤`.
    rintro ⟨γ, hγ, hβ⟩
    exact hP.leftLogicalEquivalence γ ⊤ β (mem_of_taut₁ hγ fun v ↦ by simp) hβ
  · -- (←) `⊤` supports itself.
    exact fun h ↦ ⟨⊤, mem_of_taut₀ fun v ↦ by simp, h⟩

end Definitions

/-! ### A knowledge base without perfect extension -/

open PL

/-- The model of the counterexample: three states, in which only the atom `0`, only the atom `1`,
and only the atoms `2` and `3` are true. The first state is preferred to the second one. Lehmann,
Magidor (1992), proof of Lemma 5.3. -/
def perfectModel : PreferentialModel (satisfactionSystem (Fin 4)) (Fin 3) :=
  finiteModel ![{0}, {1}, {2, 3}] (fun s t ↦ s = 0 ∧ t = 1)
    { irrefl := by decide, trans := by decide }

/-- The knowledge base with the assertions `0 ⊔ 1 |~ ∼1` and `2 |~ 3`.

Deviation: Lehmann and Magidor (1992), proof of Lemma 5.3, take all assertions that hold in
`perfectModel`; these two are the ones used there. -/
def perfectKB : Set (Formula (Fin 4) × Formula (Fin 4)) :=
  {(.atom 0 ⊔ .atom 1, ∼(.atom 1)), (.atom 2, .atom 3)}

/-- `perfectModel` is a model of `perfectKB`. -/
theorem satisfies_perfectModel : Satisfies perfectModel.Infers perfectKB := by
  have hcases : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
  rintro _ (rfl | rfl) s hs
  · -- `0 ⊔ 1 |~ ∼1`: the first state is the only minimal one.
    rcases hcases s with rfl | rfl | rfl
    · exact show ¬(1 : Fin 4) ∈ ({0} : Set (Fin 4)) by simp
    · exact absurd ⟨rfl, rfl⟩ (hs.2 0 (.inl (show (0 : Fin 4) ∈ ({0} : Set (Fin 4)) by simp)))
    · exact show ¬(1 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) by simp
  · -- `2 |~ 3`: only the last state satisfies the atom `2`.
    have h₂ := hs.1
    rcases hcases s with rfl | rfl | rfl
    · exact absurd (show (2 : Fin 4) ∈ ({0} : Set (Fin 4)) from h₂) (by simp)
    · exact absurd (show (2 : Fin 4) ∈ ({1} : Set (Fin 4)) from h₂) (by simp)
    · exact show (3 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) by simp

/-- There is a finite knowledge base without perfect extension. Lehmann, Magidor (1992),
Lemma 5.3. -/
theorem not_exists_isPerfectExtension : perfectKB.Finite ∧
    ¬∃ R, IsPerfectExtension (satisfactionSystem (Fin 4)).toConsequenceSystem perfectKB R := by
  refine ⟨by simp [perfectKB], ?_⟩
  rintro ⟨R, h⟩
  have hR := h.isRational
  -- Supported assertions are supported by assertions that hold in the model.
  have hsupp : ∀ {α β}, R α β → ∃ γ, (∀ I, α.Satisfies I → γ.Satisfies I) ∧
      perfectModel.Infers γ β := by
    intro α β hαβ
    obtain ⟨γ, hγ, hβ⟩ := h.isSupported α β hαβ
    exact ⟨γ, fun I ↦ hγ I (by simp), hβ _ perfectModel.isPreferential_infers
      satisfies_perfectModel⟩
  -- By the first assertion `0 < 1`. Since `<` is modular, `0 < 2` or `2 < 1`.
  have hlt : MoreNormal R (.atom 0) (.atom 1) := h.satisfies _ (.inl rfl)
  rcases hR.moreNormal_or hlt (.atom 2) with h₀₂ | h₂₁
  · -- `0 ⊔ 2 |~ ∼2` is not supported: the last state is minimal for every formula that it
    -- satisfies.
    obtain ⟨γ, hγ, hinf⟩ := hsupp h₀₂
    exact hinf 2 ⟨hγ _ (.inr (show (2 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) by simp)),
      fun t _ hts ↦ absurd hts.2 (by decide)⟩ (show (2 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) by simp)
  · -- If `2 ⊔ 1 |~ ∼1`, then `2 ⊔ 1 |~ 2`, and hence `2 ⊔ 1 |~ 3` by the second assertion.
    have h₂ : R (.atom 2 ⊔ .atom 1) (.atom 2) :=
      hR.weaken₂ (hR.reflexivity _) h₂₁ fun v ↦ by
        rw [v.holds_or, v.holds_not]
        tauto
    obtain ⟨γ, hγ, hinf⟩ := hsupp (hR.or_of_or_left h₂ (h.satisfies _ (.inr rfl)))
    -- This is not supported: one of the first two states is minimal for `γ`, and does not satisfy
    -- the atom `3`.
    have h₁ : γ.Satisfies {1} := hγ _ (.inr rfl)
    by_cases h₀ : γ.Satisfies {0}
    · have h₃ : (3 : Fin 4) ∈ ({0} : Set (Fin 4)) :=
        hinf 0 ⟨h₀, fun t _ hts ↦ absurd hts.2 (by decide)⟩
      simp at h₃
    · have h₃ : (3 : Fin 4) ∈ ({1} : Set (Fin 4)) := hinf 1 ⟨h₁, by
        rintro t ht ⟨rfl, -⟩
        exact h₀ ht⟩
      simp at h₃

end KLM

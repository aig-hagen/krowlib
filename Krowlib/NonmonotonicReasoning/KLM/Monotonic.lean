/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.NonmonotonicReasoning.KLM.Preferential

/-!
# Simple models

Cumulative and preferential models without preferences between states, and the representation
theorems for the systems CM and M.

## Main definitions

* `KLM.CumulativeModel.IsSimple W`, `KLM.PreferentialModel.IsSimple W`: the preference relation of
  `W` is empty.

## Main results

* `KLM.isCumulativeMonotonic_iff_exists_model`: a consequence relation is cumulative monotonic iff
  it is defined by a simple cumulative model. Kraus, Lehmann, Magidor (1990), Theorem 6.3.
* `KLM.isMonotonic_iff_exists_model`: a consequence relation is monotonic iff it is defined by a
  simple preferential model. Kraus, Lehmann, Magidor (1990), Theorem 7.5.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990).
-/

@[expose] public section

namespace KLM

open Tarskian ConsequenceSystem SatisfactionSystem

universe u v

variable {M : Type u} {L : Type v} {S : SatisfactionSystem M L} {St : Type*} {α β : L}

/-! ### Simple models -/

/-- With an empty relation, every element of a set is minimal. -/
theorem isMinimalIn_of_empty {prec : St → St → Prop} (hprec : ∀ s t, ¬prec s t) {V : Set St}
    {s : St} : IsMinimalIn prec V s ↔ s ∈ V :=
  -- Nothing is preferred to `s`.
  ⟨And.left, fun hs ↦ ⟨hs, fun t _ ↦ hprec t s⟩⟩

/-- A cumulative model is simple if its preference relation is empty. Kraus, Lehmann, Magidor
(1990), Definition 6.2. -/
def CumulativeModel.IsSimple (W : CumulativeModel S St) : Prop := ∀ s t, ¬W.prec s t

/-- A preferential model is simple if its preference relation is empty. Kraus, Lehmann, Magidor
(1990), Definition 7.4. -/
def PreferentialModel.IsSimple (W : PreferentialModel S St) : Prop := ∀ s t, ¬W.prec s t

/-- In a simple cumulative model, `β` is a consequence of `α` iff all states that satisfy `α`
satisfy `β`. -/
theorem CumulativeModel.IsSimple.infers_iff {W : CumulativeModel S St} (hW : W.IsSimple) :
    W.Infers α β ↔ W.states α ⊆ W.states β :=
  -- All states that satisfy `α` are minimal.
  forall_congr' fun _ ↦ imp_congr (isMinimalIn_of_empty hW) Iff.rfl

/-- In a simple preferential model, `β` is a consequence of `α` iff the worlds of all states satisfy
`β` if they satisfy `α`. -/
theorem PreferentialModel.IsSimple.infers_iff {W : PreferentialModel S St} (hW : W.IsSimple) :
    W.Infers α β ↔ ∀ s, S.Sat (W.label s) α → S.Sat (W.label s) β :=
  -- All states that satisfy `α` are minimal.
  forall_congr' fun _ ↦ imp_congr (isMinimalIn_of_empty hW) Iff.rfl

variable [Connectives L] [S.IsClassical] {R : L → L → Prop}

/-! ### The system CM -/

/-- Soundness: the consequence relation of a simple cumulative model is cumulative monotonic. Kraus,
Lehmann, Magidor (1990), Section 6.2. -/
theorem CumulativeModel.IsSimple.isCumulativeMonotonic_infers {W : CumulativeModel S St}
    (hW : W.IsSimple) : IsCumulativeMonotonic S.toConsequenceSystem W.Infers where
  toIsCumulative := W.isCumulative_infers
  monotonicity α β γ hαβ hγ := by
    -- A state that satisfies `α` satisfies `β`, and so `γ`.
    rw [hW.infers_iff] at hγ ⊢
    exact fun s hs ↦ hγ fun m hm ↦ (IsClassical.sat_imp m α β).1 (hαβ m (by simp)) (hs m hm)

/-- **Representation theorem for cumulative monotonic relations**: a consequence relation is
cumulative monotonic iff it is defined by some simple cumulative model. Kraus, Lehmann, Magidor
(1990), Theorem 6.3. -/
theorem isCumulativeMonotonic_iff_exists_model [S.toConsequenceSystem.IsCompact] :
    IsCumulativeMonotonic S.toConsequenceSystem R ↔ ∃ (St : Type v) (W : CumulativeModel S St),
      W.IsSimple ∧ ∀ α β, R α β ↔ W.Infers α β := by
  constructor
  · -- (→) The states are the formulas with a normal world, labelled with their normal worlds.
    intro h
    let W : CumulativeModel S {α : L // ∃ m, IsNormal S R α m} :=
      { label := fun α ↦ {m | IsNormal S R α.val m}
        label_nonempty := fun α ↦ α.property
        prec := fun _ _ ↦ False
        smooth := fun _ _ hs ↦ .inl ((isMinimalIn_of_empty fun _ _ ↦ id).2 hs) }
    have hW : W.IsSimple := fun _ _ ↦ id
    refine ⟨_, W, hW, fun α β ↦ ?_⟩
    rw [hW.infers_iff]
    constructor
    · -- Let `α |~ β`. A state `γ` satisfies `α` iff `γ |~ α`. Then `γ |~ β` by transitivity.
      exact fun hβ γ hγ ↦ h.iff_forall_isNormal.1
        (h.transitivity _ _ _ (h.iff_forall_isNormal.2 hγ) hβ)
    · -- Conversely, `α` is a state that satisfies `α`, unless it has no normal world. So all normal
      -- worlds for `α` satisfy `β`.
      exact fun hsub ↦ h.iff_forall_isNormal.2 fun m hm ↦
        hsub (a := ⟨α, m, hm⟩) (fun _ hn ↦ hn.sat h.toIsCumulative) m hm
  · -- (←) Soundness.
    rintro ⟨St, W, hsimple, hW⟩
    obtain rfl : R = W.Infers := funext₂ fun α β ↦ propext (hW α β)
    exact hsimple.isCumulativeMonotonic_infers

/-! ### The system M -/

/-- Soundness: the consequence relation of a simple preferential model is monotonic. Kraus, Lehmann,
Magidor (1990), Theorem 7.5, from right to left. -/
theorem PreferentialModel.IsSimple.isMonotonic_infers {W : PreferentialModel S St}
    (hW : W.IsSimple) : IsMonotonic S.toConsequenceSystem W.Infers where
  toIsCumulative := W.isPreferential_infers.toIsCumulative
  contraposition α β hβ := by
    -- If a world violates `β`, then it violates `α`.
    rw [hW.infers_iff] at hβ ⊢
    exact fun s hs ↦ (IsClassical.sat_not _ α).2 fun hα ↦
      (IsClassical.sat_not _ β).1 hs (hβ s hα)

/-- **Representation theorem for monotonic relations**: a consequence relation is monotonic iff it
is defined by some simple preferential model. Kraus, Lehmann, Magidor (1990), Theorem 7.5. -/
theorem isMonotonic_iff_exists_model [S.toConsequenceSystem.IsCompact] :
    IsMonotonic S.toConsequenceSystem R ↔ ∃ (St : Type u) (W : PreferentialModel S St),
      W.IsSimple ∧ ∀ α β, R α β ↔ W.Infers α β := by
  constructor
  · -- (→) The states are the worlds that satisfy `φ ⟹ ψ` whenever `φ |~ ψ`.
    intro h
    let W : PreferentialModel S {m : M // ∀ φ ψ, R φ ψ → S.Sat m (φ ⟹ ψ)} :=
      { label := Subtype.val
        prec := fun _ _ ↦ False
        isStrictOrder := { irrefl := fun _ ↦ id, trans := fun _ _ _ h _ ↦ h }
        smooth := fun _ _ hs ↦ .inl ((isMinimalIn_of_empty fun _ _ ↦ id).2 hs) }
    have hW : W.IsSimple := fun _ _ ↦ id
    refine ⟨_, W, hW, fun α β ↦ ?_⟩
    rw [hW.infers_iff]
    constructor
    · -- Let `α |~ β`. All states satisfy `α ⟹ β`.
      exact fun hβ m ↦ (IsClassical.sat_imp _ α β).1 (m.property α β hβ)
    · -- Conversely, every normal world `m` for `α` is a state: if `φ |~ ψ`, then `⊤ |~ φ ⟹ ψ` by
      -- the rule S, and `α |~ φ ⟹ ψ` by monotonicity. So `m` satisfies `β`.
      refine fun hβ ↦ h.iff_forall_isNormal.2 fun m hm ↦
        hβ ⟨m, fun φ ψ hψ ↦ hm _ ?_⟩ (hm.sat h.toIsCumulative)
      have h₁ : R ⊤ (φ ⟹ ψ) :=
        h.isPreferential.s _ _ _ (h.congr_left hψ fun v ↦ by simp)
      exact h.isCumulativeMonotonic.monotonicity _ _ _ (mem_of_taut₀ fun v ↦ by simp) h₁
  · -- (←) Soundness.
    rintro ⟨St, W, hsimple, hW⟩
    obtain rfl : R = W.Infers := funext₂ fun α β ↦ propext (hW α β)
    exact hsimple.isMonotonic_infers

end KLM

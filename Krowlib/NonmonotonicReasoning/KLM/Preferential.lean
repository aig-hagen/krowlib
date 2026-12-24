/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.NonmonotonicReasoning.KLM.Cumulative

/-!
# Preferential models

Preferential models, whose states are labelled with single worlds and ordered by a strict partial
order, and the representation theorem for the system P.

## Main definitions

* `KLM.PreferentialModel S St`: a strict partial order on states `St` labelled with worlds.
* `KLM.PreferentialModel.Infers W`: the consequence relation defined by the model `W`.

## Main results

* `KLM.isPreferential_iff_exists_model`: a consequence relation is preferential iff it is defined by
  a preferential model. Kraus, Lehmann, Magidor (1990), Theorem 5.18.
* `KLM.IsPreferential.isLoopCumulative`: Loop is a derived rule of the system P.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990).
-/

@[expose] public section

namespace KLM

open Tarskian ConsequenceSystem SatisfactionSystem

universe u v

/-! ### Models -/

/-- A preferential model: a set of states, each labelled with a world, and a strict partial order on
the states such that the states satisfying a formula always form a smooth set. Kraus, Lehmann,
Magidor (1990), Definition 5.6. -/
structure PreferentialModel {M L : Type*} (S : SatisfactionSystem M L) (St : Type*) where
  /-- The world of a state. -/
  label : St → M
  /-- The preference relation. -/
  prec : St → St → Prop
  /-- The preference relation is a strict partial order. -/
  isStrictOrder : IsStrictOrder St prec
  /-- The smoothness condition. -/
  smooth : ∀ α : L, IsSmooth prec {s | S.Sat (label s) α}

/-- For a well-founded and transitive relation, every set is smooth. In particular this holds for
strict partial orders on finite sets. Kraus, Lehmann, Magidor (1990), Section 4.1. -/
theorem isSmooth_of_wellFounded {St : Type*} {prec : St → St → Prop} (hwf : WellFounded prec)
    (htrans : ∀ {s t u}, prec s t → prec t u → prec s u) (V : Set St) : IsSmooth prec V := by
  intro s hs
  -- Take a minimal element `t` among `s` and the elements of `V` that are preferred to `s`.
  obtain ⟨t, ⟨ht, hts⟩, hmin⟩ := hwf.has_min {t | t ∈ V ∧ (t = s ∨ prec t s)} ⟨s, hs, .inl rfl⟩
  have htmin : IsMinimalIn prec V t := ⟨ht, fun u hu hut ↦
    hmin u ⟨hu, .inr (hts.elim (fun h ↦ h ▸ hut) (htrans hut))⟩ hut⟩
  exact hts.elim (fun h ↦ .inl (h ▸ htmin)) fun h ↦ .inr ⟨t, htmin, h⟩

variable {M : Type u} {L : Type v} {S : SatisfactionSystem M L} {St : Type*}

namespace PreferentialModel

variable (W : PreferentialModel S St) {α β γ : L}

/-- The consequence relation defined by `W`: `α |~ β` holds iff the worlds of all minimal states
among those satisfying `α` satisfy `β`. Kraus, Lehmann, Magidor (1990), Definition 3.13. -/
def Infers (α β : L) : Prop :=
  ∀ s, IsMinimalIn W.prec {s | S.Sat (W.label s) α} s → S.Sat (W.label s) β

/-- A preferential model as a cumulative model, in which every state is labelled with a set of one
world. Kraus, Lehmann, Magidor (1990), Section 5.2. -/
def toCumulativeModel : CumulativeModel S St where
  label s := {W.label s}
  label_nonempty _ := Set.singleton_nonempty _
  prec := W.prec
  smooth α := by simpa using W.smooth α

variable {W}

/-- A preferential model defines the same consequence relation as its cumulative model. -/
theorem infers_toCumulativeModel : W.toCumulativeModel.Infers = W.Infers := by
  -- All worlds of a state satisfy a formula iff its only world does.
  funext α β
  simp [CumulativeModel.Infers, Infers, CumulativeModel.states, toCumulativeModel]

variable [Connectives L] [S.IsClassical]

/-- Soundness: the consequence relation of a preferential model is preferential. Kraus, Lehmann,
Magidor (1990), Lemma 5.8. -/
theorem isPreferential_infers (W : PreferentialModel S St) :
    IsPreferential S.toConsequenceSystem W.Infers where
  -- The rules of C hold in all cumulative models.
  toIsCumulative := infers_toCumulativeModel (W := W) ▸ W.toCumulativeModel.isCumulative_infers
  or α β γ hα hβ s hs := by
    -- A minimal state for `α ⊔ β` satisfies `α` or `β`, and it is minimal there.
    rcases (IsClassical.sat_or _ α β).1 hs.1 with h | h
    · exact hα s ⟨h, fun t ht ↦ hs.2 t ((IsClassical.sat_or _ α β).2 (.inl ht))⟩
    · exact hβ s ⟨h, fun t ht ↦ hs.2 t ((IsClassical.sat_or _ α β).2 (.inr ht))⟩

end PreferentialModel

/-! ### Completeness -/

variable [Connectives L] [S.IsClassical] {R : L → L → Prop} {α β γ : L} {m : M}

omit [S.IsClassical] in
/-- `α` is not less ordinary than `β`, written `α ≤ β`: `α` is a consequence of `α ⊔ β`. Kraus,
Lehmann, Magidor (1990), Definition 5.9. -/
def OrdinaryLE (R : L → L → Prop) (α β : L) : Prop := R (α ⊔ β) α

/-- The relation `≤` is reflexive. Kraus, Lehmann, Magidor (1990), Lemma 5.10. -/
theorem IsPreferential.ordinaryLE_refl (h : IsPreferential S.toConsequenceSystem R) (α : L) :
    OrdinaryLE R α α :=
  -- `α ⊔ α` implies `α`.
  h.of_taut fun v ↦ by simp

/-- The relation `≤` is transitive. Kraus, Lehmann, Magidor (1990), Lemma 5.10. -/
theorem IsPreferential.ordinaryLE_trans (h : IsPreferential S.toConsequenceSystem R)
    (hαβ : OrdinaryLE R α β) (hβγ : OrdinaryLE R β γ) : OrdinaryLE R α γ :=
  -- This is rule (21).
  h.or_trans hαβ hβγ

/-- If `α ≤ β`, then a normal world for `α` that satisfies `β` is normal for `β`. Kraus, Lehmann,
Magidor (1990), Lemma 5.11. -/
theorem IsNormal.of_ordinaryLE (hm : IsNormal S R α m)
    (h : IsPreferential S.toConsequenceSystem R) (hαβ : OrdinaryLE R α β) (hβ : S.Sat m β) :
    IsNormal S R β m := by
  intro δ hδ
  -- Let `β |~ δ`. By rule (20), `α |~ β ⟹ δ`, so `m` satisfies `β ⟹ δ` and `β`.
  have himp : R α (β ⟹ δ) :=
    h.imp_of_or (h.congr_left hαβ fun v ↦ by simp; tauto) hδ
  exact (IsClassical.sat_imp m β δ).1 (hm _ himp) hβ

/-- If `α ≤ β ≤ γ`, then a normal world for `α` that satisfies `γ` is normal for `β`. Kraus,
Lehmann, Magidor (1990), Lemma 5.12. -/
theorem IsNormal.of_ordinaryLE_of_ordinaryLE (hm : IsNormal S R α m)
    (h : IsPreferential S.toConsequenceSystem R) (hαβ : OrdinaryLE R α β)
    (hβγ : OrdinaryLE R β γ) (hγ : S.Sat m γ) : IsNormal S R β m :=
  -- By rule (22), `α |~ γ ⟹ β`, so `m` satisfies `β`. Use the previous lemma.
  hm.of_ordinaryLE h hαβ
    ((IsClassical.sat_imp m γ β).1 (hm _ (h.imp_of_or_of_or hαβ hβγ)) hγ)

/-- The states of the canonical model are the pairs of a formula and a normal world for it. The
state `(m, α)` is preferred to `(n, β)` if `α ≤ β` and `m` does not satisfy `β`. Kraus, Lehmann,
Magidor (1990), Section 5.3. -/
def PreferredState (R : L → L → Prop) (S : SatisfactionSystem M L)
    (s t : {p : M × L // IsNormal S R p.2 p.1}) : Prop :=
  OrdinaryLE R s.val.2 t.val.2 ∧ ¬S.Sat s.val.1 t.val.2

/-- A state `(m, β)` with `β ≤ α` is minimal among the states satisfying `α` if `m` satisfies `α`.
Kraus, Lehmann, Magidor (1990), Lemma 5.14, from right to left. -/
theorem IsPreferential.isMinimalIn_of_ordinaryLE (h : IsPreferential S.toConsequenceSystem R)
    {s : {p : M × L // IsNormal S R p.2 p.1}} (hs : S.Sat s.val.1 α)
    (hle : OrdinaryLE R s.val.2 α) :
    IsMinimalIn (PreferredState R S) {s | S.Sat s.val.1 α} s := by
  refine ⟨hs, fun t ht ⟨hts, hn⟩ ↦ hn ?_⟩
  -- Let `(n, γ)` be preferred to `(m, β)`, and let `n` satisfy `α`. Then `γ ≤ β ≤ α`, so `n` is
  -- normal for `β`, and it satisfies `β`, a contradiction.
  exact (t.property.of_ordinaryLE_of_ordinaryLE h hts hle ht).sat h.toIsCumulative

variable [S.toConsequenceSystem.IsCompact]

/-- If a state `(m, β)` satisfies `α`, then `β ≤ α`, or some state `(n, α ⊔ β)` that satisfies `α`
is preferred to it and minimal. Kraus, Lehmann, Magidor (1990), Lemma 5.14, from left to right, and
Lemma 5.15. -/
theorem IsPreferential.ordinaryLE_or_exists (h : IsPreferential S.toConsequenceSystem R)
    (s : {p : M × L // IsNormal S R p.2 p.1}) (α : L) :
    OrdinaryLE R s.val.2 α ∨ ∃ t, IsMinimalIn (PreferredState R S) {s | S.Sat s.val.1 α} t ∧
      PreferredState R S t s := by
  by_cases hle : R (α ⊔ s.val.2) s.val.2
  · -- If `α ⊔ β |~ β`, then `β ≤ α`.
    exact .inl (h.congr_left hle fun v ↦ by simp; tauto)
  -- Otherwise some normal world `n` for `α ⊔ β` does not satisfy `β`. So it satisfies `α`.
  rw [h.iff_forall_isNormal] at hle
  push Not at hle
  obtain ⟨n, hn, hnβ⟩ := hle
  have hnα : S.Sat n α := ((IsClassical.sat_or n _ _).1 (hn.sat h.toIsCumulative)).resolve_right hnβ
  -- The state `(n, α ⊔ β)` is minimal, since `α ⊔ β ≤ α`; and `α ⊔ β ≤ β`.
  exact .inr ⟨⟨(n, α ⊔ s.val.2), hn⟩,
    h.isMinimalIn_of_ordinaryLE hnα (h.of_taut fun v ↦ by simp; tauto),
    h.of_taut fun v ↦ by simp, hnβ⟩

/-- The canonical model of a preferential consequence relation. Kraus, Lehmann, Magidor (1990),
Section 5.3. -/
def IsPreferential.model (h : IsPreferential S.toConsequenceSystem R) :
    PreferentialModel S {p : M × L // IsNormal S R p.2 p.1} where
  label s := s.val.1
  prec := PreferredState R S
  -- Kraus, Lehmann, Magidor (1990), Lemma 5.13.
  isStrictOrder :=
    { -- A normal world for `α` satisfies `α`.
      irrefl := fun s hs ↦ hs.2 (s.property.sat h.toIsCumulative)
      -- `≤` is transitive. If the world of the first state satisfied the third formula, then it
      -- would be normal for the second one, and satisfy it.
      trans := fun s _ _ hst htu ↦ ⟨h.ordinaryLE_trans hst.1 htu.1, fun hsu ↦
        hst.2 ((s.property.of_ordinaryLE_of_ordinaryLE h hst.1 htu.1 hsu).sat h.toIsCumulative)⟩ }
  -- Kraus, Lehmann, Magidor (1990), Lemma 5.15.
  smooth α s hs := (h.ordinaryLE_or_exists s α).imp (h.isMinimalIn_of_ordinaryLE hs) id

/-- The canonical model defines the relation it is built from. Kraus, Lehmann, Magidor (1990),
Lemmas 5.16 and 5.17. -/
theorem IsPreferential.infers_model (h : IsPreferential S.toConsequenceSystem R) :
    R α β ↔ h.model.Infers α β := by
  constructor
  · -- (→) A minimal state `(m, γ)` for `α` satisfies `γ ≤ α`. So `m` is normal for `α`.
    intro hβ s hs
    have hle : OrdinaryLE R s.val.2 α := (h.ordinaryLE_or_exists s α).resolve_right
      fun ⟨t, ht, hts⟩ ↦ hs.2 t ht.1 hts
    exact s.property.of_ordinaryLE h hle hs.1 β hβ
  · -- (←) If `m` is normal for `α`, then `(m, α)` is minimal for `α`, so `m` satisfies `β`.
    intro hβ
    exact h.iff_forall_isNormal.2 fun m hm ↦ hβ ⟨(m, α), hm⟩
      (h.isMinimalIn_of_ordinaryLE (hm.sat h.toIsCumulative) (h.ordinaryLE_refl α))

/-- **Representation theorem for preferential relations**: a consequence relation is preferential
iff it is defined by some preferential model. Kraus, Lehmann, Magidor (1990), Theorem 5.18. -/
theorem isPreferential_iff_exists_model : IsPreferential S.toConsequenceSystem R ↔
    ∃ (St : Type (max u v)) (W : PreferentialModel S St), ∀ α β, R α β ↔ W.Infers α β := by
  constructor
  · -- (→) Take the canonical model.
    exact fun h ↦ ⟨_, h.model, fun _ _ ↦ h.infers_model⟩
  · -- (←) Soundness.
    rintro ⟨St, W, hW⟩
    obtain rfl : R = W.Infers := funext₂ fun α β ↦ propext (hW α β)
    exact W.isPreferential_infers

/-- Loop is a derived rule of the system P. Kraus, Lehmann, Magidor (1990), remark after
Definition 5.1. As suggested there, the proof uses the representation theorem: preferential models
are cumulative models with a transitive preference relation. -/
theorem IsPreferential.isLoopCumulative (h : IsPreferential S.toConsequenceSystem R) :
    IsLoopCumulative S.toConsequenceSystem R := by
  obtain ⟨St, W, hW⟩ := isPreferential_iff_exists_model.1 h
  obtain rfl : R = W.Infers := funext₂ fun α β ↦ propext (hW α β)
  -- Loop holds in the corresponding cumulative model.
  have hloop := W.toCumulativeModel.loop_infers W.isStrictOrder.toIsTrans
  rw [PreferentialModel.infers_toCumulativeModel] at hloop
  exact ⟨h.toIsCumulative, hloop⟩

end KLM

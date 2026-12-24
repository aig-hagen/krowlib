/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.NonmonotonicReasoning.KLM.RationalClosure
public import Mathlib.SetTheory.Ordinal.Family

/-!
# A model-theoretic description of rational closure

The rational closure of a knowledge base is defined by a ranked model that is obtained from a
well-founded preferential model of the preferential closure, by letting all states sink as low as
the preferences permit. Lehmann, Magidor (1992), Section 5.7.

## Main definitions

* `KLM.IsWellFoundedRelation P`: the strict order between formulas defined by the preferential
  relation `P` is well-founded.
* `KLM.PreferentialModel.reached W τ`: the formulas that are satisfied by states of height at most
  `τ`.
* `KLM.PreferentialModel.height W s`: the height of the state `s`.
* `KLM.PreferentialModel.heightModel W`: the ranked model in which the states are ordered by height.

## Main results

* `KLM.isAdmissible_of_wellFounded`: if the preferential closure is defined by a well-founded model,
  then the knowledge base is admissible. Lehmann, Magidor (1992), Lemma 2.24.
* `KLM.PreferentialModel.mem_reached_iff`: a formula is satisfied by a state of height at most `τ`
  iff its rank is at most `τ`. Lehmann, Magidor (1992), Lemmas 5.18 and 5.19, corrected.
* `KLM.PreferentialModel.infers_heightModel_iff`: ordering the states by height gives a model of the
  rational closure.

## Implementation notes

* **Correction of the construction.** The paper defines the height of states by two sequences `U_τ`
  and `V_τ` of sets of states, equations (19) and (20). In the step to `U_τ` it adds the states
  below which there are only states in some `V_ρ` with `ρ < τ`. If `τ` is a limit, there may be a
  state `t` that is in no such `V_ρ`, although each formula that `t` satisfies is satisfied by a
  state in some `V_ρ`. Such a `t` prevents the states above it from being added, and then Lemma 5.19
  fails; this is shown in `Krowlib.NonmonotonicReasoning.KLM.HeightCounterexample`. Here states
  below `s` do not count if all their formulas are satisfied by states considered before. For
  successor ordinals this makes no difference.
* **Formulas instead of states.** `reached W τ` is the set of formulas satisfied by the states of
  the paper's `V_τ`; a state is in `V_τ` iff all formulas it satisfies are in this set.
* The paper assumes that the preferential relation is well-founded, and so does this file.

## References

* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

namespace KLM

open Tarskian ConsequenceSystem SatisfactionSystem

universe u v w

/-- The preferential relation `P` is well-founded: there is no infinite descending chain with
respect to the relation that holds between `α` and `β` if `α ⊔ β |~ α`, but not `α ⊔ β |~ β`.
Lehmann, Magidor (1992), Definition 2.13. -/
def IsWellFoundedRelation {L : Type v} [Connectives L] (P : L → L → Prop) : Prop :=
  WellFounded fun α β ↦ P (α ⊔ β) α ∧ ¬P (α ⊔ β) β

variable {M : Type u} {L : Type v} {S : SatisfactionSystem M L} {St : Type w}

namespace PreferentialModel

variable (W : PreferentialModel S St)

/-- The formulas that are satisfied by states of height at most `τ`: those satisfied by states of
smaller height, and those satisfied by a state `s` such that all states preferred to `s` only
satisfy formulas of the first kind. Lehmann, Magidor (1992), (19) and (20).

Deviation: the construction is corrected and phrased with formulas, see the implementation notes. -/
def reached (τ : Ordinal.{v}) : Set L :=
  {α | (∃ ρ, ∃ _ : ρ < τ, α ∈ reached ρ) ∨ ∃ s, S.Sat (W.label s) α ∧
    ∀ t, W.prec t s → ∀ β, S.Sat (W.label t) β → ∃ ρ, ∃ _ : ρ < τ, β ∈ reached ρ}
termination_by τ

/-- The height of a state: the least `τ` such that all formulas that the state satisfies are
satisfied by states of height at most `τ`. Lehmann, Magidor (1992), Section 5.7. -/
noncomputable def height (s : St) : WithTop Ordinal.{v} :=
  ⨅ (τ : Ordinal.{v}) (_ : ∀ α, S.Sat (W.label s) α → α ∈ W.reached τ), (τ : WithTop Ordinal.{v})

variable {W} {α β : L} {σ τ : Ordinal.{v}} {s : St}

/-- Membership in `reached`, unfolded once. -/
theorem mem_reached : α ∈ W.reached τ ↔ (∃ ρ < τ, α ∈ W.reached ρ) ∨
    ∃ s, S.Sat (W.label s) α ∧
      ∀ t, W.prec t s → ∀ β, S.Sat (W.label t) β → ∃ ρ < τ, β ∈ W.reached ρ := by
  -- Unfold the recursive definition.
  rw [reached]
  simp only [exists_prop, Set.mem_ofPred_eq]

/-- A state of which all formulas are reached at `τ` has at most the height `τ`. -/
theorem height_le (h : ∀ α, S.Sat (W.label s) α → α ∈ W.reached τ) :
    W.height s ≤ (τ : WithTop Ordinal.{v}) :=
  -- The height is the least such `τ`.
  iInf₂_le (α := WithTop Ordinal.{v})
    (f := fun (τ : Ordinal.{v}) (_ : ∀ α, S.Sat (W.label s) α → α ∈ W.reached τ) ↦ τ) τ h

/-- The ranked model in which the states of `W` are ordered by their height. Lehmann, Magidor
(1992), Section 5.7. -/
noncomputable def heightModel (W : PreferentialModel S St) : PreferentialModel S St where
  label := W.label
  prec s t := W.height s < W.height t
  isStrictOrder := { irrefl := fun _ ↦ lt_irrefl _, trans := fun _ _ _ ↦ lt_trans }
  smooth α s hs := by
    -- There is a state for `α` of smallest height, since ordinals are well-founded.
    obtain ⟨t, ht, hmin⟩ := (InvImage.wf W.height wellFounded_lt).has_min
      {s | S.Sat (W.label s) α} ⟨s, hs⟩
    by_cases hlt : W.height t < W.height s
    · exact .inr ⟨t, ⟨ht, hmin⟩, hlt⟩
    · -- If its height is not smaller than that of `s`, then `s` has the smallest height as well.
      exact .inl ⟨hs, fun r hr hrs ↦ hmin r hr (lt_of_lt_of_le hrs (not_lt.1 hlt))⟩

/-- Ordering the states by height gives a ranked model. -/
theorem isRanked_heightModel : W.heightModel.IsRanked :=
  -- Heights are linearly ordered.
  fun _ _ u hst ↦ (lt_or_ge (W.height u) _).imp id fun h ↦ lt_of_lt_of_le hst h

end PreferentialModel

variable [Connectives L] [S.IsClassical] [S.toConsequenceSystem.IsCompact]
  {W : PreferentialModel S St} {K : Set (L × L)} {α β : L} {τ : Ordinal.{v}}

/-! ### Well-founded models -/

omit [S.IsClassical] [S.toConsequenceSystem.IsCompact] in
/-- The sequence of knowledge bases becomes stationary, and then the antecedents of all remaining
assertions have no rank. Lehmann, Magidor (1992), Section 2.6. -/
theorem exists_forall_rank_eq_top (C : ConsequenceSystem L) (K : Set (L × L)) :
    ∃ τ : Ordinal.{v}, ∀ p ∈ level C K τ, rank C K p.1 = ⊤ := by
  -- There are more ordinals than knowledge bases, so two members of the sequence are equal.
  obtain ⟨σ, σ', heq, hne⟩ : ∃ σ σ' : Ordinal.{v}, level C K σ = level C K σ' ∧ σ ≠ σ' := by
    have h := not_injective_of_ordinal (level C K)
    simpa [Function.Injective] using h
  obtain ⟨σ, σ', heq, hlt⟩ : ∃ σ σ' : Ordinal.{v}, level C K σ = level C K σ' ∧ σ < σ' :=
    hne.lt_or_gt.elim (fun h ↦ ⟨σ, σ', heq, h⟩) fun h ↦ ⟨σ', σ, heq.symm, h⟩
  -- So all antecedents of `level σ` are exceptional for `level σ`.
  have hexc : ∀ p ∈ level C K σ, Exceptional C (level C K σ) p.1 := fun p hp ↦
    (mem_level.1 (heq ▸ hp)).2 σ hlt
  -- By induction, all assertions of `level σ` stay in the sequence.
  have hstay : ∀ τ, level C K σ ⊆ level C K τ := by
    intro τ
    induction τ using WellFoundedLT.induction with
    | ind τ ih =>
      exact fun p hp ↦ mem_level.2 ⟨level_subset hp, fun ρ hρ ↦ (hexc p hp).mono (ih ρ hρ)⟩
  -- Hence their antecedents are exceptional for all members of the sequence.
  refine ⟨σ, fun p hp ↦ eq_of_forall_coe_lt_iff fun τ ↦ iff_of_true (coe_lt_rank_iff.2 ?_)
    (WithTop.coe_lt_top τ)⟩
  exact (hexc p hp).mono (hstay τ)

/-- In a well-founded model of `K`, no state satisfies a formula without a rank. Lehmann, Magidor
(1992), Lemma 5.18, last claim. -/
theorem not_sat_of_rank_eq_top (hwf : WellFounded W.prec) (hK : Satisfies W.Infers K)
    (hα : rank S.toConsequenceSystem K α = ⊤) (s : St) : ¬S.Sat (W.label s) α := by
  intro hs
  -- Among the states that satisfy some formula without a rank, take a minimal one, `t`.
  obtain ⟨t, ⟨β, hβ, ht⟩, hmin⟩ := hwf.has_min
    {t | ∃ β, rank S.toConsequenceSystem K β = ⊤ ∧ S.Sat (W.label t) β} ⟨s, α, hα, hs⟩
  -- `t` satisfies the material counterpart of the stationary part of the sequence: if it satisfies
  -- an antecedent, which has no rank, then it is minimal for it, and so satisfies the consequent.
  obtain ⟨τ, hτ⟩ := exists_forall_rank_eq_top S.toConsequenceSystem K
  have hmat : W.label t ∈ S.models (material (level S.toConsequenceSystem K τ)) := by
    rintro _ ⟨p, hp, rfl⟩
    exact (IsClassical.sat_imp _ _ _).2 fun hp₁ ↦ hK p (level_subset hp) t
      ⟨hp₁, fun r hr ↦ hmin r ⟨p.1, hτ p hp, hr⟩⟩
  -- But `β` is exceptional for this part, so `t` does not satisfy `β`.
  have hexc : Exceptional S.toConsequenceSystem (level S.toConsequenceSystem K τ) β :=
    coe_lt_rank_iff.1 (hβ ▸ WithTop.coe_lt_top τ)
  exact (IsClassical.sat_not _ β).1 (exceptional_iff.1 hexc _ hmat) ht

/-- If the preferential closure of `K` is defined by a well-founded model, then `K` is admissible.
Lehmann, Magidor (1992), Lemma 2.24, first part. -/
theorem isAdmissible_of_wellFounded (hwf : WellFounded W.prec)
    (hW : W.Infers = PreferentialClosure S.toConsequenceSystem K) :
    IsAdmissible S.toConsequenceSystem K := by
  -- Formulas without a rank are satisfied by no state, so they are inconsistent for the model.
  intro α hα
  rw [← hW, PreferentialModel.infers_bot_iff]
  exact not_sat_of_rank_eq_top hwf (hW ▸ satisfies_preferentialClosure) hα

/-! ### Heights and ranks -/

namespace PreferentialModel

/-- Let `W` be a well-founded model that defines the preferential closure of `K`, and let this be a
well-founded relation. Then a formula is satisfied by a state of height at most `τ` iff its rank is
at most `τ`, i.e. iff it is not exceptional for `level τ`. Lehmann, Magidor (1992), Lemmas 5.18(1)
and 5.19, for the corrected construction. -/
theorem mem_reached_iff (hwf : WellFounded W.prec)
    (hW : W.Infers = PreferentialClosure S.toConsequenceSystem K)
    (hrel : IsWellFoundedRelation (PreferentialClosure S.toConsequenceSystem K)) :
    α ∈ W.reached τ ↔ rank S.toConsequenceSystem K α ≤ τ := by
  have hK : Satisfies W.Infers K := hW ▸ satisfies_preferentialClosure
  have hpref : IsPreferential S.toConsequenceSystem W.Infers := W.isPreferential_infers
  -- Induction on `τ`. The formulas reached before `τ` are those of rank smaller than `τ`.
  induction τ using WellFoundedLT.induction generalizing α with
  | ind τ ih =>
  have hbefore : ∀ {β}, (∃ ρ < τ, β ∈ W.reached ρ) ↔ rank S.toConsequenceSystem K β < τ := by
    intro β
    constructor
    · rintro ⟨ρ, hρ, hβ⟩
      exact ((ih ρ hρ).1 hβ).trans_lt (WithTop.coe_lt_coe.2 hρ)
    · intro hlt
      obtain ⟨ρ, hρ⟩ := WithTop.ne_top_iff_exists.1 hlt.ne_top
      have hρτ : ρ < τ := WithTop.coe_lt_coe.1 (hρ ▸ hlt)
      exact ⟨ρ, hρτ, (ih ρ hρτ).2 hρ.ge⟩
  rw [mem_reached]
  simp only [hbefore]
  constructor
  · rintro (hlt | ⟨s, hs, hbelow⟩)
    · -- (→) Formulas reached before have a smaller rank.
      exact hlt.le
    -- Let `s` satisfy `α`, and let all states below `s` only satisfy formulas of rank smaller than
    -- `τ`. Then `s` satisfies the material counterpart of `level τ`: the antecedents have at least
    -- the rank `τ`, so if `s` satisfies one of them, then `s` is minimal for it.
    refine not_lt.1 fun hlt ↦ ?_
    have hmat : W.label s ∈ S.models (material (level S.toConsequenceSystem K τ)) := by
      rintro _ ⟨p, hp, rfl⟩
      refine (IsClassical.sat_imp _ _ _).2 fun hp₁ ↦ hK p (level_subset hp) s
        ⟨hp₁, fun t ht hts ↦ (hbelow t hts p.1 ht).not_ge ?_⟩
      exact coe_le_rank_iff.2 (mem_level.1 hp).2
    -- So `α` is not exceptional for `level τ`.
    exact (IsClassical.sat_not _ α).1 (exceptional_iff.1 (coe_lt_rank_iff.1 hlt) _ hmat) hs
  · -- (←) Let the rank of `α` be at most `τ`, and suppose that `α` is not reached at `τ`. Then the
    -- rank is `τ`.
    intro hle
    by_contra hn
    rw [not_or, not_lt] at hn
    obtain ⟨hge, hn⟩ := hn
    -- Let `β` be minimal among the formulas of rank at least `τ`, with respect to the order of the
    -- preferential relation.
    obtain ⟨β, hβ, hmin⟩ := hrel.has_min
      {β | (τ : WithTop Ordinal.{v}) ≤ rank S.toConsequenceSystem K β} ⟨α, hge⟩
    -- We show that `∼α` is a consequence of `α ⊔ β` in `W`.
    have hnot : W.Infers (α ⊔ β) (∼α) := by
      refine fun s hs ↦ (IsClassical.sat_not _ α).2 fun hsα ↦ hn ⟨s, hsα, fun t hts γ hγ ↦ ?_⟩
      -- Otherwise a minimal state `s` for `α ⊔ β` satisfies `α`. Suppose that some state below `s`
      -- satisfies a formula `γ` of rank at least `τ`. Take a minimal such state `r`.
      by_contra hγτ
      obtain ⟨r, ⟨hrs, δ, hδ, hrδ⟩, hrmin⟩ := hwf.has_min
        {r | W.prec r s ∧ ∃ δ, (τ : WithTop Ordinal.{v}) ≤ rank S.toConsequenceSystem K δ ∧
          S.Sat (W.label r) δ} ⟨t, hts, γ, not_lt.1 hγτ, hγ⟩
      -- `β ⊔ δ` has at least the rank `τ`, so `r` is minimal for it.
      have hβδ : (τ : WithTop Ordinal.{v}) ≤ rank S.toConsequenceSystem K (β ⊔ δ) := by
        rw [rank_or]
        exact le_min hβ hδ
      have hr : IsMinimalIn W.prec {s | S.Sat (W.label s) (β ⊔ δ)} r :=
        ⟨(IsClassical.sat_or _ β δ).2 (.inr hrδ), fun q hq hqr ↦
          hrmin q ⟨W.isStrictOrder.trans _ _ _ hqr hrs, _, hβδ, hq⟩ hqr⟩
      -- By minimality of `β`, `β` is a consequence of `β ⊔ δ`. So `r` satisfies `β`, and `s` is not
      -- minimal for `α ⊔ β`, a contradiction.
      have hβ' : W.Infers (β ⊔ δ) β := by
        have h := hmin (β ⊔ δ) hβδ
        rw [← hW, not_and_not_right] at h
        exact hpref.congr_left (h (hpref.of_taut fun v ↦ by simp; tauto)) fun v ↦ by simp; tauto
      exact hs.2 r ((IsClassical.sat_or _ α β).2 (.inr (hβ' r hr))) hrs
    -- Since `α ⊔ β` has at least the rank `τ`, this is already entailed by `level τ`. So `α` is
    -- exceptional for `level τ`, and has a larger rank, a contradiction.
    have hlevel : PreferentialClosure S.toConsequenceSystem (level S.toConsequenceSystem K τ)
        (α ⊔ β) (∼α) := preferentialClosure_level (by rw [← hW]; exact hnot) (by
      rw [rank_or]
      exact le_min hge hβ)
    refine hle.not_gt (coe_lt_rank_iff.2 ?_)
    have hP := isPreferential_preferentialClosure (C := S.toConsequenceSystem)
      (K := level S.toConsequenceSystem K τ)
    exact hP.weaken (hP.s ⊤ (α ⊔ β) (∼α) (hP.congr_left hlevel fun v ↦ by simp))
      fun v ↦ by simp; tauto

/-- The rank of a formula is at most the height of every state that satisfies it. Lehmann, Magidor
(1992), Lemma 5.18(1). -/
theorem rank_le_height (hwf : WellFounded W.prec)
    (hW : W.Infers = PreferentialClosure S.toConsequenceSystem K)
    (hrel : IsWellFoundedRelation (PreferentialClosure S.toConsequenceSystem K)) {s : St}
    (hs : S.Sat (W.label s) α) : rank S.toConsequenceSystem K α ≤ W.height s :=
  -- If all formulas of `s` are reached at `τ`, then so is `α`.
  le_iInf₂ fun _ hτ ↦ (mem_reached_iff hwf hW hrel).1 (hτ α hs)

/-- Every formula with a rank is satisfied by a state whose height is this rank. Lehmann, Magidor
(1992), Lemma 5.19, for the corrected construction. -/
theorem exists_height_eq_rank (hwf : WellFounded W.prec)
    (hW : W.Infers = PreferentialClosure S.toConsequenceSystem K)
    (hrel : IsWellFoundedRelation (PreferentialClosure S.toConsequenceSystem K))
    (hα : rank S.toConsequenceSystem K α ≠ ⊤) :
    ∃ s, S.Sat (W.label s) α ∧ W.height s = rank S.toConsequenceSystem K α := by
  obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.1 hα
  -- `α` is reached at its rank `τ`, and not before.
  rcases mem_reached.1 ((mem_reached_iff hwf hW hrel).2 hτ.ge) with ⟨ρ, hρ, hαρ⟩ | ⟨s, hs, hbelow⟩
  · have := (mem_reached_iff hwf hW hrel).1 hαρ
    rw [← hτ] at this
    exact absurd (WithTop.coe_le_coe.1 this) hρ.not_ge
  · -- So there is a state `s` for `α` below which only formulas reached before are satisfied. All
    -- formulas that `s` satisfies are reached at `τ`, for the same reason.
    refine ⟨s, hs, le_antisymm (hτ ▸ height_le fun β hβ ↦ ?_) (rank_le_height hwf hW hrel hs)⟩
    exact mem_reached.2 (.inr ⟨s, hβ, hbelow⟩)

/-- **Model-theoretic description of rational closure**: let `W` be a well-founded model that
defines the preferential closure of `K`, and let this be a well-founded relation. Then the ranked
model that orders the states of `W` by their height defines the rational closure of `K`. Lehmann,
Magidor (1992), Section 5.7, for the corrected construction. -/
theorem infers_heightModel_iff (hwf : WellFounded W.prec)
    (hW : W.Infers = PreferentialClosure S.toConsequenceSystem K)
    (hrel : IsWellFoundedRelation (PreferentialClosure S.toConsequenceSystem K)) :
    W.heightModel.Infers α β ↔ RationalClosure S.toConsequenceSystem K α β := by
  constructor
  · -- (→) Let `α` have a rank. If the rank of `α ⊓ ∼β` is not larger, then some state for `α ⊓ ∼β`
    -- has the rank of `α` as its height. It is minimal for `α`, but does not satisfy `β`.
    intro h
    refine or_iff_not_imp_right.2 fun htop ↦ lt_of_not_ge fun hle ↦ ?_
    obtain ⟨s, hs, hheight⟩ := exists_height_eq_rank hwf hW hrel
      (ne_top_of_le_ne_top htop hle)
    rw [IsClassical.sat_and, IsClassical.sat_not] at hs
    refine hs.2 (h s ⟨hs.1, fun t ht hlt ↦ ?_⟩)
    exact (lt_of_lt_of_le hlt (hheight.trans_le hle)).not_ge (rank_le_height hwf hW hrel ht)
  · rintro h s ⟨hs, hmin⟩
    -- (←) Let `s` be a state for `α` of smallest height. Then `α` has a rank.
    have htop : rank S.toConsequenceSystem K α ≠ ⊤ := fun htop ↦
      not_sat_of_rank_eq_top hwf (hW ▸ satisfies_preferentialClosure) htop s hs
    -- The height of `s` is the rank of `α`. If `s` does not satisfy `β`, then the rank of `α ⊓ ∼β`
    -- is not larger, a contradiction.
    obtain ⟨t, ht, hheight⟩ := exists_height_eq_rank hwf hW hrel htop
    by_contra hβ
    have hsβ : S.Sat (W.label s) (α ⊓ ∼β) :=
      (IsClassical.sat_and _ _ _).2 ⟨hs, (IsClassical.sat_not _ _).2 hβ⟩
    refine (h.resolve_right htop).not_ge ((rank_le_height hwf hW hrel hsβ).trans ?_)
    exact hheight ▸ not_lt.1 (hmin t ht)

end PreferentialModel

end KLM

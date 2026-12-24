/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.FromPropositional
public import Krowlib.NonmonotonicReasoning.KLM.Height

/-!
# Heights and ranks at limit ordinals

Lehmann, Magidor (1992), Lemma 5.19, says that the rank of a formula is the least height of a state
that satisfies it. This file shows that this fails for the definition of heights in the paper: there
is a formula of rank at most `ω`, while all states that satisfy it have a height larger than `ω`.
The corrected construction is in `Krowlib.NonmonotonicReasoning.KLM.Height`.

## Main definitions

* `KLM.PreferentialModel.printedLevel W τ`: the set `V_τ` as defined in the paper.
* `KLM.limitModel`: the model of the counterexample.
* `KLM.limitKB`: the assertions that hold in this model.

## Main results

* `KLM.limitModel_counterexample`: `limitModel` satisfies all assumptions of Lemma 5.19, but not its
  claim for the atom `0`.

## Implementation notes

* The states are `0 < 1 < 2 < … < t < s`, ordered like the ordinals up to `ω + 1`. The atoms are
  `r`, which is `0`, and `pₖ`, which is `k + 1`. In the state `n` the atoms `p₀`, …, `pₙ` are true,
  in `t` all `pₖ`, and in `s` only `r`.
* In the paper `V_n` contains the states `0`, …, `n`. The state `t` satisfies all `pₖ`, so it is in
  no `V_n`. Hence it is only added at `ω`, and `s` after `ω`. But each formula that `t` satisfies is
  satisfied by some state `n`, since it contains finitely many atoms. So `t` does not contribute to
  the ranks, and `r` is not exceptional for the assertions left at `ω`.

## References

* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

namespace KLM

open Tarskian PL ConsequenceSystem SatisfactionSystem

/-- The set `V_τ` of the paper: the states that only satisfy formulas that are satisfied by a state
of `U_τ`. Here `t` is in `U_τ` if it is in some `V_ρ` with `ρ < τ`, or if all states below `t` are.
Lehmann, Magidor (1992), (19) and (20). -/
def PreferentialModel.printedLevel {M : Type*} {L : Type*} {S : SatisfactionSystem M L}
    {St : Type*} (W : PreferentialModel S St) (τ : Ordinal.{0}) : Set St :=
  {s | ∀ α, S.Sat (W.label s) α → ∃ t, S.Sat (W.label t) α ∧
    ((∃ ρ, ∃ _ : ρ < τ, t ∈ printedLevel W ρ) ∨
      ∀ u, W.prec u t → ∃ ρ, ∃ _ : ρ < τ, u ∈ printedLevel W ρ)}
termination_by τ

/-- Membership in `printedLevel`, unfolded once. -/
theorem PreferentialModel.mem_printedLevel {M L St : Type*} {S : SatisfactionSystem M L}
    {W : PreferentialModel S St} {τ : Ordinal.{0}} {s : St} : s ∈ W.printedLevel τ ↔
      ∀ α, S.Sat (W.label s) α → ∃ t, S.Sat (W.label t) α ∧ ((∃ ρ < τ, t ∈ W.printedLevel ρ) ∨
        ∀ u, W.prec u t → ∃ ρ < τ, u ∈ W.printedLevel ρ) := by
  -- Unfold the recursive definition.
  rw [printedLevel]
  simp only [exists_prop, Set.mem_ofPred_eq]

/-! ### The model -/

/-- The states: the natural numbers, followed by the states `t` and `s`. -/
abbrev LimitState : Type := WithTop (WithTop ℕ)

/-- The interpretation of a state: only `0` is true in the last state; `k + 1` is true in the other
states from `k` on. -/
def limitLabel : LimitState → Set ℕ
  | ⊤ => {0}
  | (y : WithTop ℕ) => {a | ∃ k : ℕ, a = k + 1 ∧ (k : WithTop ℕ) ≤ y}

/-- The model of the counterexample: smaller states are preferred. -/
def limitModel : PreferentialModel (satisfactionSystem ℕ) LimitState where
  label := limitLabel
  prec s t := s < t
  isStrictOrder := { irrefl := lt_irrefl, trans := fun _ _ _ ↦ lt_trans }
  smooth α s hs := by
    -- The states are well-ordered, so every nonempty set has a least element.
    obtain ⟨t, ht, hmin⟩ := wellFounded_lt.has_min
      {s | (satisfactionSystem ℕ).Sat (limitLabel s) α} ⟨s, hs⟩
    rcases (not_lt.1 (hmin s hs)).eq_or_lt with rfl | hlt
    · exact .inl ⟨ht, hmin⟩
    · exact .inr ⟨t, ⟨ht, hmin⟩, hlt⟩

/-- The knowledge base of all assertions that hold in the model. -/
def limitKB : Set (Formula ℕ × Formula ℕ) := {p | limitModel.Infers p.1 p.2}

/-- The model defines the preferential closure of its knowledge base. -/
theorem infers_limitModel_eq : limitModel.Infers =
    PreferentialClosure (satisfactionSystem ℕ).toConsequenceSystem limitKB := by
  funext α β
  -- The assertions of the model already form a preferential relation.
  exact propext ⟨fun h _ _ hK ↦ hK (α, β) h,
    fun h ↦ h _ limitModel.isPreferential_infers fun _ hp ↦ hp⟩

/-- The relation defined by the model is well-founded. -/
theorem isWellFoundedRelation_limitModel : IsWellFoundedRelation limitModel.Infers := by
  refine WellFounded.wellFounded_iff_has_min.2 fun A ⟨α₀, hα₀⟩ ↦ ?_
  by_cases hT : ∃ x, ∃ α ∈ A, (satisfactionSystem ℕ).Sat (limitModel.label x) α
  · -- Let `x` be the least state that satisfies some formula in `A`, say `α`.
    obtain ⟨x, ⟨α, hα, hx⟩, hmin⟩ := wellFounded_lt.has_min
      {x : LimitState | ∃ α ∈ A, (satisfactionSystem ℕ).Sat (limitModel.label x) α} hT
    refine ⟨α, hα, fun γ hγ ⟨_, hn⟩ ↦ ?_⟩
    -- If `γ` in `A` is below `α`, then some minimal state `y` for `γ ⊔ α` does not satisfy `α`. It
    -- satisfies `γ`, so it is `x`, a contradiction.
    simp only [PreferentialModel.Infers, not_forall] at hn
    obtain ⟨y, hy, hyα⟩ := hn
    have hyγ := ((IsClassical.sat_or _ γ α).1 hy.1).resolve_right hyα
    have hxy : ¬x < y := hy.2 x ((IsClassical.sat_or _ γ α).2 (.inr hx))
    exact hyα (le_antisymm (not_lt.1 hxy) (not_lt.1 (hmin y ⟨γ, hγ, hyγ⟩)) ▸ hx)
  · -- If no formula in `A` is satisfiable in the model, then all of them are minimal.
    refine ⟨α₀, hα₀, fun γ hγ ⟨_, hn⟩ ↦ hn fun y hy ↦ ?_⟩
    exact absurd ((IsClassical.sat_or _ γ α₀).1 hy.1) fun h ↦
      h.elim (fun h ↦ hT ⟨y, γ, hγ, h⟩) fun h ↦ hT ⟨y, α₀, hα₀, h⟩

/-! ### The rank of the atom `0` -/

/-- Formulas satisfied in the state `n` have at most the height `n` in the corrected
construction. -/
theorem mem_reached_of_sat_nat (n : ℕ) (β : Formula ℕ)
    (hβ : (satisfactionSystem ℕ).Sat (limitModel.label ((n : WithTop ℕ) : LimitState)) β) :
    β ∈ limitModel.reached (n : Ordinal.{0}) := by
  -- Induction on `n`; the states below `n` are the smaller numbers.
  induction n using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  refine PreferentialModel.mem_reached.2 (.inr ⟨_, hβ, fun u hu γ hγ ↦ ?_⟩)
  obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.1 (LT.lt.ne_top hu)
  have hy : y < (n : WithTop ℕ) := WithTop.coe_lt_coe.1 hu
  obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.1 hy.ne_top
  have hm : m < n := WithTop.coe_lt_coe.1 hy
  exact ⟨m, Nat.cast_lt.2 hm, ih m hm γ hγ⟩

/-- The atom `0` is reached at `ω` in the corrected construction. -/
theorem atom_zero_mem_reached : (.atom 0 : Formula ℕ) ∈ limitModel.reached Ordinal.omega0 := by
  -- It is satisfied in the last state. The formulas satisfied in the states below are reached
  -- before.
  refine PreferentialModel.mem_reached.2 (.inr ⟨⊤, rfl, fun u hu γ hγ ↦ ?_⟩)
  obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.1 (LT.lt.ne_top hu)
  rcases eq_or_ne y ⊤ with rfl | hy
  · -- In the state `t`: let `b` be an upper bound of the atoms of `γ`. The state `b` agrees with
    -- `t` on these atoms.
    obtain ⟨b, hb⟩ := γ.atoms_finite.bddAbove
    refine ⟨b, Ordinal.natCast_lt_omega0 b, mem_reached_of_sat_nat b γ
      ((Formula.satisfies_congr fun a ha ↦ ?_).1 hγ)⟩
    constructor
    · rintro ⟨k, rfl, -⟩
      exact ⟨k, rfl, WithTop.coe_le_coe.2 ((Nat.le_succ k).trans (hb ha))⟩
    · rintro ⟨k, rfl, -⟩
      exact ⟨k, rfl, le_top⟩
  · -- In a state `n`: by the previous lemma.
    obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.1 hy
    exact ⟨n, Ordinal.natCast_lt_omega0 n, mem_reached_of_sat_nat n γ hγ⟩

/-! ### The heights of the paper -/

/-- For finite `ρ`, the set `V_ρ` of the paper only contains the states `0`, …, `ρ`. -/
theorem eq_nat_of_mem_printedLevel {ρ : Ordinal.{0}} (hρ : ρ < Ordinal.omega0) {x : LimitState}
    (hx : x ∈ limitModel.printedLevel ρ) :
    ∃ n : ℕ, x = ((n : WithTop ℕ) : LimitState) ∧ (n : Ordinal.{0}) ≤ ρ := by
  induction ρ using WellFoundedLT.induction generalizing x with
  | ind ρ ih =>
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hρ
  rw [PreferentialModel.mem_printedLevel] at hx
  induction x using WithTop.recTopCoe with
  | top =>
    -- The last state `s` is the only one that satisfies the atom `0`. By induction neither `s` nor
    -- the state `t` below it is in an earlier set.
    obtain ⟨t, ht, hor⟩ := hx (.atom 0) rfl
    obtain rfl : t = ⊤ := by
      induction t using WithTop.recTopCoe with
      | top => rfl
      | coe y => obtain ⟨k, hk, -⟩ := ht; exact absurd hk (Nat.succ_ne_zero k).symm
    rcases hor with ⟨σ, hσ, hmem⟩ | hbelow
    · obtain ⟨n, hn, -⟩ := ih σ hσ (hσ.trans hρ) hmem
      exact absurd hn WithTop.top_ne_coe
    · obtain ⟨σ, hσ, hmem⟩ := hbelow ((⊤ : WithTop ℕ) : LimitState) (WithTop.coe_lt_top _)
      obtain ⟨n, hn, -⟩ := ih σ hσ (hσ.trans hρ) hmem
      exact absurd (WithTop.coe_injective hn) WithTop.top_ne_coe
  | coe y =>
    by_cases hy : y ≤ (k : WithTop ℕ)
    · -- The states up to `k`.
      obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hy)
      exact ⟨n, rfl, Nat.cast_le.2 (WithTop.coe_le_coe.1 hy)⟩
    -- A later state satisfies the atom `k + 2`, and so does only a state after `k`. By induction
    -- neither this state nor the state `k` below it is in an earlier set.
    have hy' : ((k + 1 : ℕ) : WithTop ℕ) ≤ y := by
      induction y using WithTop.recTopCoe with
      | top => exact le_top
      | coe m => exact WithTop.coe_le_coe.2 (not_le.1 fun h ↦ hy (WithTop.coe_le_coe.2 h))
    obtain ⟨t, ht, hor⟩ := hx (.atom (k + 2)) ⟨k + 1, rfl, hy'⟩
    have hkt : ((k : WithTop ℕ) : LimitState) < t := by
      induction t using WithTop.recTopCoe with
      | top => exact WithTop.coe_lt_top _
      | coe z =>
        obtain ⟨l, hl, hlz⟩ := ht
        obtain rfl : k + 1 = l := by lia
        exact WithTop.coe_lt_coe.2 ((WithTop.coe_lt_coe.2 (Nat.lt_succ_self k)).trans_le hlz)
    rcases hor with ⟨σ, hσ, hmem⟩ | hbelow
    · obtain ⟨n, rfl, hn⟩ := ih σ hσ (hσ.trans hρ) hmem
      have h₁ : k < n := WithTop.coe_lt_coe.1 (WithTop.coe_lt_coe.1 hkt)
      exact absurd (Nat.cast_lt.1 (hn.trans_lt hσ)) h₁.not_gt
    · obtain ⟨σ, hσ, hmem⟩ := hbelow _ hkt
      obtain ⟨n, hn, hnσ⟩ := ih σ hσ (hσ.trans hρ) hmem
      obtain rfl : k = n := WithTop.coe_injective (WithTop.coe_injective hn)
      exact absurd (hnσ.trans_lt hσ) (lt_irrefl _)

/-- **Lemma 5.19 fails at limit ordinals.** The model is well-founded, it defines the preferential
closure of `limitKB`, and this is a well-founded relation. The rank of the atom `0` is at most `ω`,
but no state that satisfies it is in the set `V_τ` of the paper for some `τ ≤ ω`. According to
Lehmann, Magidor (1992), Lemma 5.19, there would be such a state for the rank `τ` of the atom. -/
theorem limitModel_counterexample :
    WellFounded limitModel.prec ∧
    limitModel.Infers =
      PreferentialClosure (satisfactionSystem ℕ).toConsequenceSystem limitKB ∧
    IsWellFoundedRelation
      (PreferentialClosure (satisfactionSystem ℕ).toConsequenceSystem limitKB) ∧
    rank (satisfactionSystem ℕ).toConsequenceSystem limitKB (.atom 0) ≤
      ((Ordinal.omega0 : Ordinal.{0}) : WithTop Ordinal.{0}) ∧
    ∀ x, (satisfactionSystem ℕ).Sat (limitModel.label x) (.atom 0) →
      ∀ τ ≤ Ordinal.omega0, x ∉ limitModel.printedLevel τ := by
  have hwf : WellFounded limitModel.prec := wellFounded_lt
  have hrel : IsWellFoundedRelation
      (PreferentialClosure (satisfactionSystem ℕ).toConsequenceSystem limitKB) :=
    infers_limitModel_eq ▸ isWellFoundedRelation_limitModel
  refine ⟨hwf, infers_limitModel_eq, hrel, ?_, fun x _ τ hτ hmem ↦ ?_⟩
  · -- The atom is reached at `ω` in the corrected construction, whose heights are the ranks.
    exact (PreferentialModel.mem_reached_iff hwf infers_limitModel_eq hrel).1 atom_zero_mem_reached
  · -- The set `V_τ` contains a state that satisfies the atom, so some state of `U_τ` satisfies it.
    -- This is the last state `s`.
    obtain ⟨t, ht, hor⟩ := PreferentialModel.mem_printedLevel.1 hmem (.atom 0) ‹_›
    obtain rfl : t = ⊤ := by
      induction t using WithTop.recTopCoe with
      | top => rfl
      | coe y => obtain ⟨k, hk, -⟩ := ht; exact absurd hk (Nat.succ_ne_zero k).symm
    -- But neither `s` nor the state `t` below it is in some `V_ρ` with `ρ < τ ≤ ω`.
    rcases hor with ⟨ρ, hρ, hs⟩ | hbelow
    · obtain ⟨n, hn, -⟩ := eq_nat_of_mem_printedLevel (hρ.trans_le hτ) hs
      exact absurd hn WithTop.top_ne_coe
    · obtain ⟨ρ, hρ, ht⟩ := hbelow ((⊤ : WithTop ℕ) : LimitState) (WithTop.coe_lt_top _)
      obtain ⟨n, hn, -⟩ := eq_nat_of_mem_printedLevel (hρ.trans_le hτ) ht
      exact absurd (WithTop.coe_injective hn) WithTop.top_ne_coe

end KLM

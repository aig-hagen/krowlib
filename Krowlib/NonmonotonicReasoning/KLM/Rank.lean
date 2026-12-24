/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.NonmonotonicReasoning.KLM.KnowledgeBase
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# The rank of a formula

A conditional knowledge base assigns to each formula a rank, which measures how exceptional the
formula is. Lehmann, Magidor (1992), Section 2.6.

## Main definitions

* `KLM.Exceptional C K α`: `K` preferentially entails `⊤ |~ ∼α`.
* `KLM.level C K τ`: the decreasing sequence of knowledge bases obtained from `K` by repeatedly
  keeping only the assertions with an exceptional antecedent.
* `KLM.rank C K α`: the first `τ` such that `α` is not exceptional for `level C K τ`.
* `KLM.IsAdmissible C K`: formulas without a rank are inconsistent for `K`.

## Main results

* `KLM.exceptional_iff`: `α` is exceptional iff `∼α` follows from the material counterpart. Lehmann,
  Magidor (1992), Corollary 5.22.
* `KLM.preferentialClosure_level`: assertions of lower rank do not help to derive assertions of
  higher rank. Lehmann, Magidor (1992), Lemma 2.21.
* `KLM.isAdmissible_of_finite`: finite knowledge bases are admissible. Lehmann, Magidor (1992),
  Lemma 2.24.

## Implementation notes

* Ranks are elements of `WithTop Ordinal`; a formula has no rank in the sense of the paper iff
  `rank C K α = ⊤`. All statements about ranks are derived from `coe_lt_rank_iff`.
* The sequence `level` is defined by a single recursive equation instead of one for each kind of
  ordinal. `level_zero`, `level_add_one` and `level_of_isSuccLimit` give the equations of the paper.

## References

* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

namespace KLM

open Tarskian ConsequenceSystem

universe v

variable {L : Type v} [Connectives L] (C : ConsequenceSystem L) (K : Set (L × L))

/-! ### Exceptional formulas -/

/-- The formula `α` is exceptional for `K`: `K` preferentially entails `⊤ |~ ∼α`. Lehmann, Magidor
(1992), Definition 2.20. -/
def Exceptional (α : L) : Prop := PreferentialClosure C K ⊤ (∼α)

/-- The sequence of knowledge bases of the paper, there written `C_τ`: an assertion of `K` is in
`level C K τ` iff its antecedent is exceptional for all earlier knowledge bases of the sequence.
Lehmann, Magidor (1992), Section 2.6. -/
def level (τ : Ordinal.{v}) : Set (L × L) :=
  {p | p ∈ K ∧ ∀ σ, ∀ _ : σ < τ, Exceptional C (level σ) p.1}
termination_by τ

/-- The rank of `α`: the least `τ` such that `α` is not exceptional for `level C K τ`, and `⊤` if
there is none. Lehmann, Magidor (1992), Section 2.6. -/
noncomputable def rank (α : L) : WithTop Ordinal.{v} :=
  ⨅ (τ : Ordinal.{v}) (_ : ¬Exceptional C (level C K τ) α), (τ : WithTop Ordinal.{v})

/-- `K` is admissible: formulas without a rank are inconsistent for `K`. Lehmann, Magidor (1992),
Definition 2.23. -/
def IsAdmissible : Prop := ∀ α, rank C K α = ⊤ → PreferentialClosure C K α ⊥

variable {C K} {K' : Set (L × L)} {α β : L} {σ τ : Ordinal.{v}} {p : L × L}

/-- What is exceptional for a knowledge base is exceptional for every larger one. -/
theorem Exceptional.mono (h : Exceptional C K α) (hK : K ⊆ K') : Exceptional C K' α :=
  -- Larger knowledge bases entail more.
  PreferentialClosure.mono h hK

/-! ### The sequence of knowledge bases -/

/-- Membership in `level`, unfolded once. -/
theorem mem_level : p ∈ level C K τ ↔ p ∈ K ∧ ∀ σ < τ, Exceptional C (level C K σ) p.1 := by
  -- Unfold the recursive definition.
  rw [level]
  rfl

/-- All knowledge bases of the sequence are contained in `K`. -/
theorem level_subset : level C K τ ⊆ K :=
  -- By definition.
  fun _ hp ↦ (mem_level.1 hp).1

/-- The sequence is decreasing. -/
theorem level_antitone (h : σ ≤ τ) : level C K τ ⊆ level C K σ :=
  -- There are more conditions for larger ordinals.
  fun _ hp ↦ mem_level.2 ⟨(mem_level.1 hp).1, fun ρ hρ ↦ (mem_level.1 hp).2 ρ (hρ.trans_le h)⟩

/-- The sequence starts with `K`. -/
theorem level_zero : level C K 0 = K :=
  -- There is no smaller ordinal.
  Set.ext fun _ ↦ mem_level.trans (and_iff_left fun _ hσ ↦ absurd hσ not_lt_zero)

/-- The next knowledge base consists of the assertions whose antecedent is exceptional. -/
theorem level_add_one :
    level C K (τ + 1) = {p | p ∈ level C K τ ∧ Exceptional C (level C K τ) p.1} := by
  ext p
  constructor
  · -- "⊆": `level` is decreasing, and `τ < τ + 1`.
    exact fun hp ↦ ⟨level_antitone (Order.le_succ τ) hp, (mem_level.1 hp).2 τ (Order.lt_succ τ)⟩
  · -- "⊇": an ordinal `σ < τ + 1` is smaller than `τ` or equal to it.
    rintro ⟨hp, hexc⟩
    refine mem_level.2 ⟨level_subset hp, fun σ hσ ↦ ?_⟩
    rcases (Order.lt_succ_iff.1 hσ).lt_or_eq with hlt | rfl
    · exact (mem_level.1 hp).2 σ hlt
    · exact hexc

/-- At limits the sequence is the intersection of all earlier knowledge bases. -/
theorem level_of_isSuccLimit (hτ : Order.IsSuccLimit τ) :
    level C K τ = ⋂ σ < τ, level C K σ := by
  ext p
  simp only [Set.mem_iInter]
  constructor
  · -- "⊆": `level` is decreasing.
    exact fun hp σ hσ ↦ level_antitone hσ.le hp
  · -- "⊇": for `σ < τ` also `σ + 1 < τ`, and `level (σ + 1)` requires an exceptional antecedent.
    refine fun hp ↦ mem_level.2 ⟨level_subset (hp 0 hτ.bot_lt), fun σ hσ ↦ ?_⟩
    exact (mem_level.1 (hp _ (hτ.succ_lt hσ))).2 σ (Order.lt_succ σ)

/-! ### Ranks -/

/-- The rank of `α` is larger than `τ` iff `α` is exceptional for `level C K τ`. All other
statements about ranks follow from this one. -/
theorem coe_lt_rank_iff : (τ : WithTop Ordinal.{v}) < rank C K α ↔
    Exceptional C (level C K τ) α := by
  constructor
  · -- (→) Otherwise `τ` is one of the ordinals of which the rank is the least.
    exact fun h ↦ by_contra fun hn ↦ (iInf₂_le (α := WithTop Ordinal.{v})
      (f := fun (τ : Ordinal.{v}) (_ : ¬Exceptional C (level C K τ) α) ↦ τ) τ hn).not_gt h
  · -- (←) If `α` is not exceptional for `level σ`, then `τ < σ`, since `level` is decreasing.
    intro h
    have hlt : (τ : WithTop Ordinal.{v}) < ((Order.succ τ : Ordinal.{v}) : WithTop Ordinal.{v}) :=
      WithTop.coe_lt_coe.2 (Order.lt_succ τ)
    refine hlt.trans_le (le_iInf₂ fun σ hσ ↦ WithTop.coe_le_coe.2 (Order.succ_le_of_lt ?_))
    exact lt_of_not_ge fun hle ↦ hσ (h.mono (level_antitone hle))

/-- Two ranks are equal if they are larger than the same ordinals. -/
theorem eq_of_forall_coe_lt_iff {x y : WithTop Ordinal.{v}}
    (h : ∀ τ : Ordinal.{v}, (τ : WithTop Ordinal.{v}) < x ↔ (τ : WithTop Ordinal.{v}) < y) :
    x = y := by
  -- If `x < y`, then `x` is an ordinal below `y` and so below itself; and symmetrically.
  rcases lt_trichotomy x y with hlt | heq | hlt
  · obtain ⟨τ, rfl⟩ := WithTop.ne_top_iff_exists.1 hlt.ne_top
    exact absurd ((h τ).2 hlt) (lt_irrefl _)
  · exact heq
  · obtain ⟨τ, rfl⟩ := WithTop.ne_top_iff_exists.1 hlt.ne_top
    exact absurd ((h τ).1 hlt) (lt_irrefl _)

/-- `α` has a smaller rank than `β` iff at some point of the sequence `β` is exceptional and `α` is
not. Used to compute ranks in examples. -/
theorem rank_lt_rank_iff : rank C K α < rank C K β ↔
    ∃ τ, ¬Exceptional C (level C K τ) α ∧ Exceptional C (level C K τ) β := by
  constructor
  · -- (→) Take the rank of `α`.
    intro h
    obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
    exact ⟨τ, fun hexc ↦ (coe_lt_rank_iff.2 hexc).ne hτ, coe_lt_rank_iff.1 (hτ ▸ h)⟩
  · -- (←) The rank of `α` is at most `τ`, and that of `β` is larger than `τ`.
    rintro ⟨τ, hα, hβ⟩
    exact (not_lt.1 (mt coe_lt_rank_iff.1 hα)).trans_lt (coe_lt_rank_iff.2 hβ)

/-- `τ` is at most the rank of `α` iff `α` is exceptional for all earlier knowledge bases. -/
theorem coe_le_rank_iff : (τ : WithTop Ordinal.{v}) ≤ rank C K α ↔
    ∀ σ < τ, Exceptional C (level C K σ) α := by
  constructor
  · -- (→) Smaller ordinals are smaller than the rank.
    exact fun h σ hσ ↦ coe_lt_rank_iff.1 ((WithTop.coe_lt_coe.2 hσ).trans_le h)
  · -- (←) If `α` is not exceptional for `level σ`, then `σ` is not smaller than `τ`.
    exact fun h ↦ le_iInf₂ fun σ hσ ↦ WithTop.coe_le_coe.2 (not_lt.1 fun hlt ↦ hσ (h σ hlt))

variable [C.IsClassical] [C.IsCompact]

/-- `α` is exceptional for `K` iff `∼α` follows from the material counterpart of `K`. Lehmann,
Magidor (1992), Corollary 5.22. -/
theorem exceptional_iff : Exceptional C K α ↔ ∼α ∈ C (material K) :=
  -- This is Lemma 5.21 for `∼α`.
  preferentialClosure_top_iff

/-- A disjunction is exceptional iff both disjuncts are. -/
theorem exceptional_or : Exceptional C K (α ⊔ β) ↔ Exceptional C K α ∧ Exceptional C K β := by
  -- `∼(α ⊔ β)` is equivalent to `∼α ⊓ ∼β`.
  simp only [exceptional_iff]
  exact ⟨fun h ↦ ⟨mem_of_taut₁ h fun v ↦ by simp; tauto, mem_of_taut₁ h fun v ↦ by simp⟩,
    fun h ↦ mem_of_taut₂ h.1 h.2 fun v ↦ by simp; tauto⟩

/-- A formula that implies an exceptional formula is exceptional. -/
theorem Exceptional.of_taut (h : Exceptional C K β)
    (himp : ∀ v : Valuation L, v.Holds α → v.Holds β) : Exceptional C K α := by
  -- `∼β` implies `∼α`.
  rw [exceptional_iff] at h ⊢
  exact mem_of_taut₁ h fun v ↦ by have := himp v; simp; tauto

/-- If all formulas in `G` are exceptional, then so is a formula that implies their disjunction. -/
theorem exceptional_of_forall {G : Set L} {θ : L} (hG : ∀ γ ∈ G, Exceptional C K γ)
    (hθ : ∀ v : Valuation L, v.Holds θ → ∃ γ ∈ G, v.Holds γ) : Exceptional C K θ := by
  -- `∼θ` is tautologically implied by the negations of the formulas in `G`.
  rw [exceptional_iff]
  refine mem_trans (Y := {χ | ∃ γ ∈ G, χ = ∼γ})
    (IsClassical.mem_of_tautEntails fun v hv ↦ (v.holds_not θ).2 fun hvθ ↦ ?_) ?_
  · -- If `θ` is true, then some `γ` in `G` is true, whose negation is assumed to be true.
    obtain ⟨γ, hγ, hvγ⟩ := hθ v hvθ
    exact (v.holds_not γ).1 (hv _ ⟨γ, hγ, rfl⟩) hvγ
  · -- These negations follow from the material counterpart.
    rintro _ ⟨γ, hγ, rfl⟩
    exact exceptional_iff.1 (hG γ hγ)

/-- Equivalent formulas have the same rank. -/
theorem rank_congr (h : C {α} = C {β}) : rank C K α = rank C K β := by
  -- Equivalent formulas are exceptional for the same knowledge bases.
  have hiff := singleton_eq_iff_iff_mem.1 h
  refine eq_of_forall_coe_lt_iff fun τ ↦ ?_
  simp only [coe_lt_rank_iff, exceptional_iff]
  exact ⟨fun h ↦ mem_of_taut₂ (mem_mono hiff (Set.empty_subset _)) h fun v ↦ by simp; tauto,
    fun h ↦ mem_of_taut₂ (mem_mono hiff (Set.empty_subset _)) h fun v ↦ by simp; tauto⟩

/-- The rank of a disjunction is the smaller of the ranks of the disjuncts. Lehmann, Magidor (1992),
proof of Lemma 2.21. -/
theorem rank_or : rank C K (α ⊔ β) = min (rank C K α) (rank C K β) :=
  -- A disjunction is exceptional iff both disjuncts are.
  eq_of_forall_coe_lt_iff fun τ ↦ by simp only [coe_lt_rank_iff, lt_min_iff, exceptional_or]

/-- A formula that implies `α` has at least the rank of `α`. -/
theorem rank_le_rank_of_taut (himp : ∀ v : Valuation L, v.Holds β → v.Holds α) :
    rank C K α ≤ rank C K β := by
  -- `α` is equivalent to `β ⊔ α`.
  rw [rank_congr (β := β ⊔ α) (singleton_eq_of_taut fun v ↦ by have := himp v; simp; tauto),
    rank_or]
  exact min_le_left _ _

/-- `⊥` has no rank. -/
theorem rank_bot : rank C K ⊥ = ⊤ := by
  -- `⊥` is exceptional for every knowledge base, since `∼⊥` is a tautology.
  refine eq_of_forall_coe_lt_iff fun τ ↦ iff_of_true (coe_lt_rank_iff.2 ?_) (WithTop.coe_lt_top τ)
  exact exceptional_iff.2 (mem_of_taut₀ fun v ↦ by simp)

/-- Assertions of lower rank do not help to derive assertions of higher rank: if the rank of `α` is
at least `τ`, then what `K` entails about `α` is already entailed by `level C K τ`. Lehmann, Magidor
(1992), Lemma 2.21.

Deviation: the paper uses induction on proofs in the system P. Here the assertions with this
property are shown to form a preferential relation that contains `K`, which is the same argument. -/
theorem preferentialClosure_level (h : PreferentialClosure C K α β)
    (hτ : (τ : WithTop Ordinal.{v}) ≤ rank C K α) : PreferentialClosure C (level C K τ) α β := by
  -- Consider the assertions that are entailed by all `level τ` with `τ` at most the rank of the
  -- antecedent.
  refine h (fun α β ↦ ∀ τ : Ordinal.{v}, (τ : WithTop Ordinal.{v}) ≤ rank C K α →
    PreferentialClosure C (level C K τ) α β) ?_ ?_ τ hτ
  swap
  · -- They contain `K`: an assertion of `K` stays in the sequence up to the rank of its antecedent.
    exact fun p hp τ hτ ↦
      satisfies_preferentialClosure p (mem_level.2 ⟨hp, coe_le_rank_iff.1 hτ⟩)
  have hpref : ∀ τ, IsPreferential C (PreferentialClosure C (level C K τ)) := fun τ ↦
    isPreferential_preferentialClosure
  -- The rules of the system P hold for them.
  refine ⟨⟨fun α τ _ ↦ (hpref τ).reflexivity α, fun α β γ hαβ hγ τ hτ ↦ ?_,
    fun α β γ hαβ hα τ hτ ↦ (hpref τ).rightWeakening α β γ hαβ (hα τ hτ),
    fun α β γ hγ hβ τ hτ ↦ ?_, fun α β γ hβ hγ τ hτ ↦ ?_⟩, fun α β γ hα hβ τ hτ ↦ ?_⟩
  · -- Left logical equivalence: equivalent formulas have the same rank.
    rw [← rank_congr (singleton_eq_iff_iff_mem.2 hαβ)] at hτ
    exact (hpref τ).leftLogicalEquivalence α β γ hαβ (hγ τ hτ)
  · -- Cut: the rank of `α ⊓ β` is at least that of `α`.
    exact (hpref τ).cut α β γ (hγ τ (hτ.trans (rank_le_rank_of_taut fun v ↦ by simp; tauto)))
      (hβ τ hτ)
  · -- Cautious monotonicity: it suffices that `τ` is at most the rank of `α`.
    refine (hpref τ).cautiousMonotonicity α β γ (hβ τ ?_) (hγ τ ?_) <;>
    · -- Otherwise let `σ < τ` be the rank of `α`. Then `level σ` entails `α |~ β`, and `α ⊓ β` is
      -- exceptional for it. So `α` is exceptional for it, a contradiction.
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨σ, hσ⟩ := WithTop.ne_top_iff_exists.1 hlt.ne_top
      have hexc : Exceptional C (level C K σ) (α ⊓ β) := coe_lt_rank_iff.1 (hσ ▸ hlt.trans_le hτ)
      have himp : PreferentialClosure C (level C K σ) ⊤ (α ⟹ β) :=
        (hpref σ).s _ _ _ ((hpref σ).congr_left (hβ σ hσ.le) fun v ↦ by simp)
      have hα : Exceptional C (level C K σ) α :=
        (hpref σ).weaken₂ hexc himp fun v ↦ by simp; tauto
      exact (coe_lt_rank_iff.2 hα).ne hσ
  · -- Or: the rank of `α ⊔ β` is at most those of `α` and `β`.
    rw [rank_or, le_min_iff] at hτ
    exact (hpref τ).or α β γ (hα τ hτ.1) (hβ τ hτ.2)

/-- Adding assertions that are preferentially entailed changes no rank. In particular `K` and its
preferential closure define the same ranks. Lehmann, Magidor (1992), Lemma 2.22. -/
theorem rank_eq_of_subset {K' : Set (L × L)} (hK : K ⊆ K')
    (hK' : ∀ p ∈ K', PreferentialClosure C K p.1 p.2) : rank C K α = rank C K' α := by
  -- By induction on `τ`, the same formulas are exceptional for `level K τ` and for `level K' τ`.
  have key : ∀ τ : Ordinal.{v}, ∀ α, Exceptional C (level C K τ) α ↔
      Exceptional C (level C K' τ) α := by
    intro τ
    induction τ using WellFoundedLT.induction with
    | ind τ ih =>
      intro α
      constructor
      · -- (→) By induction, `level K τ` is contained in `level K' τ`.
        exact fun h ↦ h.mono fun p hp ↦ mem_level.2 ⟨hK (level_subset hp),
          fun σ hσ ↦ (ih σ hσ p.1).1 ((mem_level.1 hp).2 σ hσ)⟩
      · -- (←) By induction, the antecedents of `level K' τ` have at least the rank `τ` for `K`. So
        -- these assertions, which are entailed by `K`, are entailed by `level K τ`.
        exact fun h ↦ h _ isPreferential_preferentialClosure fun p hp ↦
          preferentialClosure_level (hK' p (level_subset hp)) (coe_le_rank_iff.2 fun σ hσ ↦
            (ih σ hσ p.1).2 ((mem_level.1 hp).2 σ hσ))
  exact eq_of_forall_coe_lt_iff fun τ ↦ by rw [coe_lt_rank_iff, coe_lt_rank_iff, key]

/-! ### Finite knowledge bases -/

omit [C.IsClassical] [C.IsCompact] in
/-- Finitely many formulas have a disjunction. Used to treat all antecedents of a finite knowledge
base at once. -/
theorem exists_finite_or {G : Set L} (hG : G.Finite) :
    ∃ θ : L, ∀ v : Valuation L, v.Holds θ ↔ ∃ γ ∈ G, v.Holds γ := by
  induction G, hG using Set.Finite.induction_on with
  -- No formulas: `⊥`.
  | empty => exact ⟨⊥, fun v ↦ by simp⟩
  -- One more formula: add it to the disjunction.
  | @insert γ G _ _ ih =>
    obtain ⟨θ, hθ⟩ := ih
    exact ⟨γ ⊔ θ, fun v ↦ by simp [hθ]⟩

/-- Finite knowledge bases are admissible. Lehmann, Magidor (1992), Lemma 2.24.

Deviation: the paper derives this from the existence of a well-founded model, which it obtains by
combining models for finite sublanguages. This is a direct proof with the rules of the system P. -/
theorem isAdmissible_of_finite (hK : K.Finite) : IsAdmissible C K := by
  intro α hα
  -- Choose `τ` such that `level τ` has as few assertions as possible. Then `level (τ + 1)` is the
  -- same, i.e. all antecedents of `level τ` are exceptional for it.
  obtain ⟨τ, hτ⟩ : ∃ τ, ∀ σ, (level C K τ).ncard ≤ (level C K σ).ncard :=
    ⟨_, fun σ ↦ Function.argmin_le (fun τ : Ordinal.{v} ↦ (level C K τ).ncard) σ⟩
  have hfin : (level C K τ).Finite := hK.subset level_subset
  have heq : level C K (τ + 1) = level C K τ :=
    Set.eq_of_subset_of_ncard_le (level_antitone (Order.le_succ τ)) (hτ _) hfin
  have hexc : ∀ p ∈ level C K τ, Exceptional C (level C K τ) p.1 := fun p hp ↦ by
    rw [← heq, level_add_one] at hp
    exact hp.2
  -- Let `θ` be the disjunction of these antecedents and `α`.
  obtain ⟨θ, hθ⟩ := exists_finite_or ((hfin.image Prod.fst).insert α)
  have hpref : IsPreferential C (PreferentialClosure C (level C K τ)) :=
    isPreferential_preferentialClosure
  -- All antecedents and `α` are exceptional, hence so is `θ`: its negation follows from the
  -- material counterpart of `level τ`.
  have hnot : ∼θ ∈ C (material (level C K τ)) := by
    refine exceptional_iff.1 (exceptional_of_forall ?_ fun v ↦ (hθ v).1)
    rintro _ (rfl | ⟨p, hp, rfl⟩)
    · -- `α` has no rank.
      exact coe_lt_rank_iff.1 (hα ▸ WithTop.coe_lt_top τ)
    · -- The antecedents of `level τ`.
      exact hexc p hp
  -- Since `θ` is implied by all antecedents, `level τ` entails `θ |~ ∼θ`, hence `θ |~ ⊥`.
  have h₁ : PreferentialClosure C (level C K τ) θ (∼θ) := hpref.of_mem_material
    satisfies_preferentialClosure (fun p hp v hv ↦ (hθ v).2 ⟨p.1, .inr ⟨p, hp, rfl⟩, hv⟩) hnot
  have h₂ : PreferentialClosure C (level C K τ) θ ⊥ :=
    hpref.weaken₂ (hpref.reflexivity θ) h₁ fun v ↦ by simp
  -- Then `θ |~ α`, so `θ ⊓ α |~ ⊥`, and this premise is equivalent to `α`.
  have h₃ : PreferentialClosure C (level C K τ) α ⊥ := by
    refine hpref.congr_left (hpref.cautiousMonotonicity θ α ⊥
      (hpref.weaken h₂ fun v hv ↦ (v.not_holds_bot hv).elim) h₂) fun v ↦ ?_
    rw [v.holds_and]
    exact and_iff_right_of_imp fun hv ↦ (hθ v).2 ⟨α, .inl rfl, hv⟩
  exact h₃.mono level_subset

end KLM

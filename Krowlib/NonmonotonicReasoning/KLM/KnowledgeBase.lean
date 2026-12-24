/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.NonmonotonicReasoning.KLM.Preferential

/-!
# Conditional knowledge bases

Sets of conditional assertions, and what they entail preferentially and monotonically.

## Main definitions

* `KLM.Satisfies R K`: the consequence relation `R` contains the assertions of `K`.
* `KLM.PreferentialClosure C K`: the assertions that are preferentially entailed by `K`, written
  `Kᴾ` in the literature.
* `KLM.CumulativeClosure C K`, `KLM.LoopCumulativeClosure C K`: the same for the systems C and CL.
* `KLM.material K`: the material counterparts `α ⟹ β` of the assertions `α |~ β` of `K`.

## Main results

* `KLM.isPreferential_preferentialClosure`: the preferential closure is the smallest preferential
  consequence relation that contains `K`.
* `KLM.preferentialClosure_iff_forall_model`: preferential entailment in terms of models. Lehmann,
  Magidor (1992), Theorem 2.9.
* `KLM.cumulativeClosure_iff_forall_model`, `KLM.loopCumulativeClosure_iff_forall_model`: the same
  for the systems C and CL. Kraus, Lehmann, Magidor (1990), Corollary 3.26.
* `KLM.PreferentialClosure.exists_finite`, `KLM.CumulativeClosure.exists_finite`,
  `KLM.LoopCumulativeClosure.exists_finite`, `KLM.exists_finite_of_forall_isMonotonic`: entailment
  in the systems P, C, CL and M is compact. Lehmann, Magidor (1992), Corollary 2.10; Kraus, Lehmann,
  Magidor (1990), Corollaries 3.28 and 7.7.
* `KLM.preferentialClosure_top_iff`: `K` preferentially entails `⊤ |~ α` iff `α` follows from the
  material counterpart. Lehmann, Magidor (1992), Lemma 5.21.
* `KLM.forall_isMonotonic_iff`: monotonic entailment is entailment from the material counterpart.
  Kraus, Lehmann, Magidor (1990), Corollary 7.6.

## Conventions

* Knowledge bases `K`; the pair `(α, β)` stands for the conditional assertion `α |~ β`.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990).
* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

namespace KLM

open Tarskian ConsequenceSystem SatisfactionSystem

universe u v

variable {L : Type v}

/-- `R` satisfies the knowledge base `K`: it contains all assertions of `K`. -/
def Satisfies (R : L → L → Prop) (K : Set (L × L)) : Prop := ∀ p ∈ K, R p.1 p.2

variable [Connectives L] (C : ConsequenceSystem L) (K : Set (L × L))

/-- The preferential closure of `K`: `K` preferentially entails `α |~ β` iff all preferential
consequence relations that contain `K` contain `α |~ β`. Lehmann, Magidor (1992), Definition 2.8.

Deviation: the paper quantifies over preferential models of `K`. By the representation theorem this
is the same, see `preferentialClosure_iff_forall_model`. -/
def PreferentialClosure (α β : L) : Prop :=
  ∀ R : L → L → Prop, IsPreferential C R → Satisfies R K → R α β

/-- The material counterpart of `K`: the formulas `α ⟹ β` for the assertions `α |~ β` of `K`.
Lehmann, Magidor (1992), Definition 5.20. -/
def material : Set L := (fun p ↦ p.1 ⟹ p.2) '' K

variable {C K} {K' : Set (L × L)} {R : L → L → Prop} {α β : L}

/-! ### Preferential entailment -/

/-- The preferential closure contains the knowledge base. -/
theorem satisfies_preferentialClosure : Satisfies (PreferentialClosure C K) K :=
  -- All relations considered contain `K`.
  fun p hp _ _ hK ↦ hK p hp

/-- Larger knowledge bases entail more. Lehmann, Magidor (1992), Corollary 2.11. -/
theorem PreferentialClosure.mono (h : PreferentialClosure C K α β) (hK : K ⊆ K') :
    PreferentialClosure C K' α β :=
  -- A relation that contains `K'` contains `K`.
  fun R hR hK' ↦ h R hR fun p hp ↦ hK' p (hK hp)

/-- The preferential closure is a preferential consequence relation, so it is the smallest one that
contains `K`. Lehmann, Magidor (1992), Corollary 2.11. -/
theorem isPreferential_preferentialClosure : IsPreferential C (PreferentialClosure C K) where
  -- Each rule holds in all relations considered, hence in their intersection.
  reflexivity α _ hR _ := hR.reflexivity α
  leftLogicalEquivalence α β γ hαβ hγ R hR hK := hR.leftLogicalEquivalence α β γ hαβ (hγ R hR hK)
  rightWeakening α β γ hαβ hα R hR hK := hR.rightWeakening α β γ hαβ (hα R hR hK)
  cut α β γ hγ hβ R hR hK := hR.cut α β γ (hγ R hR hK) (hβ R hR hK)
  cautiousMonotonicity α β γ hβ hγ R hR hK :=
    hR.cautiousMonotonicity α β γ (hβ R hR hK) (hγ R hR hK)
  or α β γ hα hβ R hR hK := hR.or α β γ (hα R hR hK) (hβ R hR hK)

/-- `K` preferentially entails `α |~ β` iff all preferential models of `K` satisfy it. Lehmann,
Magidor (1992), Theorem 2.9, where condition (2) speaks about proofs in the system P, i.e. about the
smallest relation that contains `K` and is closed under the rules. -/
theorem preferentialClosure_iff_forall_model {M : Type u} {S : SatisfactionSystem M L}
    [S.IsClassical] [S.toConsequenceSystem.IsCompact] :
    PreferentialClosure S.toConsequenceSystem K α β ↔
      ∀ (St : Type (max u v)) (W : PreferentialModel S St),
        Satisfies W.Infers K → W.Infers α β := by
  constructor
  · -- (→) Models define preferential relations.
    exact fun h St W hW ↦ h _ W.isPreferential_infers hW
  · -- (←) Every preferential relation is defined by a model.
    intro h R hR hK
    obtain ⟨St, W, hW⟩ := isPreferential_iff_exists_model.1 hR
    exact (hW α β).2 (h St W fun p hp ↦ (hW _ _).1 (hK p hp))

omit [Connectives L] in
/-- Let `P K` be a relation for each knowledge base `K` that grows with `K`. Then two assertions
that are entailed by finite subsets of `K` are entailed by a common finite subset. Used for the
compactness of entailment. -/
theorem exists_finite_common {P : Set (L × L) → L → L → Prop}
    (hP : ∀ {F F' α β}, F ⊆ F' → P F α β → P F' α β) {α β γ δ : L}
    (h₁ : ∃ F ⊆ K, F.Finite ∧ P F α β) (h₂ : ∃ F ⊆ K, F.Finite ∧ P F γ δ) :
    ∃ F ⊆ K, F.Finite ∧ P F α β ∧ P F γ δ := by
  -- Take the union of both subsets.
  obtain ⟨F₁, hF₁, hfin₁, h₁⟩ := h₁
  obtain ⟨F₂, hF₂, hfin₂, h₂⟩ := h₂
  exact ⟨F₁ ∪ F₂, Set.union_subset hF₁ hF₂, hfin₁.union hfin₂,
    hP Set.subset_union_left h₁, hP Set.subset_union_right h₂⟩

/-- Preferential entailment is compact. Lehmann, Magidor (1992), Corollary 2.10. -/
theorem PreferentialClosure.exists_finite (h : PreferentialClosure C K α β) :
    ∃ F ⊆ K, F.Finite ∧ PreferentialClosure C F α β := by
  have hcommon : ∀ {α β γ δ : L}, (∃ F ⊆ K, F.Finite ∧ PreferentialClosure C F α β) →
      (∃ F ⊆ K, F.Finite ∧ PreferentialClosure C F γ δ) →
      ∃ F ⊆ K, F.Finite ∧ PreferentialClosure C F α β ∧ PreferentialClosure C F γ δ :=
    exists_finite_common fun hF h ↦ h.mono hF
  have hpref : ∀ F, IsPreferential C (PreferentialClosure C F) := fun _ ↦
    isPreferential_preferentialClosure
  -- The assertions entailed by finite subsets contain `K`. They form a preferential relation, since
  -- each rule has at most two premises.
  refine h (fun α β ↦ ∃ F ⊆ K, F.Finite ∧ PreferentialClosure C F α β) ?_ fun p hp ↦
    ⟨{p}, Set.singleton_subset_iff.2 hp, Set.finite_singleton p,
      satisfies_preferentialClosure p rfl⟩
  refine ⟨⟨fun α ↦ ⟨∅, Set.empty_subset K, Set.finite_empty, (hpref ∅).reflexivity α⟩,
    fun α β γ hαβ ⟨F, hF, hfin, h⟩ ↦ ⟨F, hF, hfin, (hpref F).leftLogicalEquivalence α β γ hαβ h⟩,
    fun α β γ hαβ ⟨F, hF, hfin, h⟩ ↦ ⟨F, hF, hfin, (hpref F).rightWeakening α β γ hαβ h⟩,
    fun α β γ h₁ h₂ ↦ ?_, fun α β γ h₁ h₂ ↦ ?_⟩, fun α β γ h₁ h₂ ↦ ?_⟩
  · -- Cut: both premises are entailed by a common finite subset.
    obtain ⟨F, hF, hfin, h₁, h₂⟩ := hcommon h₁ h₂
    exact ⟨F, hF, hfin, (hpref F).cut α β γ h₁ h₂⟩
  · -- Cautious monotonicity: both premises are entailed by a common finite subset.
    obtain ⟨F, hF, hfin, h₁, h₂⟩ := hcommon h₁ h₂
    exact ⟨F, hF, hfin, (hpref F).cautiousMonotonicity α β γ h₁ h₂⟩
  · -- Or: both premises are entailed by a common finite subset.
    obtain ⟨F, hF, hfin, h₁, h₂⟩ := hcommon h₁ h₂
    exact ⟨F, hF, hfin, (hpref F).or α β γ h₁ h₂⟩

/-! ### Entailment in the systems C and CL -/

variable (C K) in
/-- `K` cumulatively entails `α |~ β`: all cumulative consequence relations that contain `K` contain
`α |~ β`. Kraus, Lehmann, Magidor (1990), Corollary 3.26. -/
def CumulativeClosure (α β : L) : Prop :=
  ∀ R : L → L → Prop, IsCumulative C R → Satisfies R K → R α β

variable (C K) in
/-- The same as `CumulativeClosure` for the system CL. -/
def LoopCumulativeClosure (α β : L) : Prop :=
  ∀ R : L → L → Prop, IsLoopCumulative C R → Satisfies R K → R α β

/-- The cumulative closure is a cumulative consequence relation. Kraus, Lehmann, Magidor (1990),
proof of Corollary 3.26. -/
theorem isCumulative_cumulativeClosure : IsCumulative C (CumulativeClosure C K) where
  -- Each rule holds in all relations considered, hence in their intersection.
  reflexivity α _ hR _ := hR.reflexivity α
  leftLogicalEquivalence α β γ hαβ hγ R hR hK := hR.leftLogicalEquivalence α β γ hαβ (hγ R hR hK)
  rightWeakening α β γ hαβ hα R hR hK := hR.rightWeakening α β γ hαβ (hα R hR hK)
  cut α β γ hγ hβ R hR hK := hR.cut α β γ (hγ R hR hK) (hβ R hR hK)
  cautiousMonotonicity α β γ hβ hγ R hR hK :=
    hR.cautiousMonotonicity α β γ (hβ R hR hK) (hγ R hR hK)

/-- The closure of `K` for the system CL is a loop-cumulative consequence relation. -/
theorem isLoopCumulative_loopCumulativeClosure :
    IsLoopCumulative C (LoopCumulativeClosure C K) where
  -- Each rule holds in all relations considered, hence in their intersection.
  reflexivity α _ hR _ := hR.reflexivity α
  leftLogicalEquivalence α β γ hαβ hγ R hR hK := hR.leftLogicalEquivalence α β γ hαβ (hγ R hR hK)
  rightWeakening α β γ hαβ hα R hR hK := hR.rightWeakening α β γ hαβ (hα R hR hK)
  cut α β γ hγ hβ R hR hK := hR.cut α β γ (hγ R hR hK) (hβ R hR hK)
  cautiousMonotonicity α β γ hβ hγ R hR hK :=
    hR.cautiousMonotonicity α β γ (hβ R hR hK) (hγ R hR hK)
  loop k α hstep hback R hR hK :=
    hR.loop k α (fun i hi ↦ hstep i hi R hR hK) (hback R hR hK)

/-- `K` cumulatively entails `α |~ β` iff all cumulative models of `K` satisfy it. Kraus, Lehmann,
Magidor (1990), Corollary 3.26, where condition (2) speaks about proofs in the system C, i.e. about
the smallest relation that contains `K` and is closed under the rules. -/
theorem cumulativeClosure_iff_forall_model {M : Type u} {S : SatisfactionSystem M L}
    [S.IsClassical] [S.toConsequenceSystem.IsCompact] :
    CumulativeClosure S.toConsequenceSystem K α β ↔
      ∀ (St : Type v) (W : CumulativeModel S St), Satisfies W.Infers K → W.Infers α β := by
  constructor
  · -- (→) Models define cumulative relations.
    exact fun h St W hW ↦ h _ W.isCumulative_infers hW
  · -- (←) Every cumulative relation is defined by a model.
    intro h R hR hK
    obtain ⟨St, W, hW⟩ := isCumulative_iff_exists_model.1 hR
    exact (hW α β).2 (h St W fun p hp ↦ (hW _ _).1 (hK p hp))

/-- `K` entails `α |~ β` in the system CL iff all cumulative ordered models of `K` satisfy it.
Kraus, Lehmann, Magidor (1990), end of Section 4. -/
theorem loopCumulativeClosure_iff_forall_model {M : Type u} {S : SatisfactionSystem M L}
    [S.IsClassical] [S.toConsequenceSystem.IsCompact] :
    LoopCumulativeClosure S.toConsequenceSystem K α β ↔
      ∀ (St : Type v) (W : CumulativeModel S St), IsStrictOrder St W.prec →
        Satisfies W.Infers K → W.Infers α β := by
  constructor
  · -- (→) Models with a strict partial order define loop-cumulative relations.
    exact fun h St W hord hW ↦ h _ ⟨W.isCumulative_infers, W.loop_infers hord.toIsTrans⟩ hW
  · -- (←) Every loop-cumulative relation is defined by such a model.
    intro h R hR hK
    obtain ⟨St, W, hord, hW⟩ := isLoopCumulative_iff_exists_model.1 hR
    exact (hW α β).2 (h St W hord fun p hp ↦ (hW _ _).1 (hK p hp))

/-- Cumulative entailment is compact. Kraus, Lehmann, Magidor (1990), Corollary 3.28. -/
theorem CumulativeClosure.exists_finite (h : CumulativeClosure C K α β) :
    ∃ F ⊆ K, F.Finite ∧ CumulativeClosure C F α β := by
  have hcommon : ∀ {α β γ δ : L}, (∃ F ⊆ K, F.Finite ∧ CumulativeClosure C F α β) →
      (∃ F ⊆ K, F.Finite ∧ CumulativeClosure C F γ δ) →
      ∃ F ⊆ K, F.Finite ∧ CumulativeClosure C F α β ∧ CumulativeClosure C F γ δ :=
    exists_finite_common fun hF h R hR hK ↦ h R hR fun p hp ↦ hK p (hF hp)
  have hcum : ∀ F, IsCumulative C (CumulativeClosure C F) := fun _ ↦ isCumulative_cumulativeClosure
  -- The assertions entailed by finite subsets contain `K`, and form a cumulative relation.
  refine h (fun α β ↦ ∃ F ⊆ K, F.Finite ∧ CumulativeClosure C F α β) ?_ fun p hp ↦
    ⟨{p}, Set.singleton_subset_iff.2 hp, Set.finite_singleton p, fun _ _ hK ↦ hK p rfl⟩
  refine ⟨fun α ↦ ⟨∅, Set.empty_subset K, Set.finite_empty, (hcum ∅).reflexivity α⟩,
    fun α β γ hαβ ⟨F, hF, hfin, h⟩ ↦ ⟨F, hF, hfin, (hcum F).leftLogicalEquivalence α β γ hαβ h⟩,
    fun α β γ hαβ ⟨F, hF, hfin, h⟩ ↦ ⟨F, hF, hfin, (hcum F).rightWeakening α β γ hαβ h⟩,
    fun α β γ h₁ h₂ ↦ ?_, fun α β γ h₁ h₂ ↦ ?_⟩
  · -- Cut: both premises are entailed by a common finite subset.
    obtain ⟨F, hF, hfin, h₁, h₂⟩ := hcommon h₁ h₂
    exact ⟨F, hF, hfin, (hcum F).cut α β γ h₁ h₂⟩
  · -- Cautious monotonicity: both premises are entailed by a common finite subset.
    obtain ⟨F, hF, hfin, h₁, h₂⟩ := hcommon h₁ h₂
    exact ⟨F, hF, hfin, (hcum F).cautiousMonotonicity α β γ h₁ h₂⟩

/-- Entailment in the system CL is compact. Kraus, Lehmann, Magidor (1990), end of Section 4. -/
theorem LoopCumulativeClosure.exists_finite (h : LoopCumulativeClosure C K α β) :
    ∃ F ⊆ K, F.Finite ∧ LoopCumulativeClosure C F α β := by
  have hmono : ∀ {F F' : Set (L × L)} {α β : L}, F ⊆ F' → LoopCumulativeClosure C F α β →
      LoopCumulativeClosure C F' α β := fun hF h R hR hK ↦ h R hR fun p hp ↦ hK p (hF hp)
  have hcommon : ∀ {α β γ δ : L}, (∃ F ⊆ K, F.Finite ∧ LoopCumulativeClosure C F α β) →
      (∃ F ⊆ K, F.Finite ∧ LoopCumulativeClosure C F γ δ) →
      ∃ F ⊆ K, F.Finite ∧ LoopCumulativeClosure C F α β ∧ LoopCumulativeClosure C F γ δ :=
    fun h₁ h₂ ↦ exists_finite_common (P := fun F ↦ LoopCumulativeClosure C F) hmono h₁ h₂
  have hcum : ∀ F, IsLoopCumulative C (LoopCumulativeClosure C F) := fun _ ↦
    isLoopCumulative_loopCumulativeClosure
  -- The assertions entailed by finite subsets contain `K`, and form a loop-cumulative relation.
  refine h (fun α β ↦ ∃ F ⊆ K, F.Finite ∧ LoopCumulativeClosure C F α β) ?_ fun p hp ↦
    ⟨{p}, Set.singleton_subset_iff.2 hp, Set.finite_singleton p, fun _ _ hK ↦ hK p rfl⟩
  refine ⟨⟨fun α ↦ ⟨∅, Set.empty_subset K, Set.finite_empty, (hcum ∅).reflexivity α⟩,
    fun α β γ hαβ ⟨F, hF, hfin, h⟩ ↦ ⟨F, hF, hfin, (hcum F).leftLogicalEquivalence α β γ hαβ h⟩,
    fun α β γ hαβ ⟨F, hF, hfin, h⟩ ↦ ⟨F, hF, hfin, (hcum F).rightWeakening α β γ hαβ h⟩,
    fun α β γ h₁ h₂ ↦ ?_, fun α β γ h₁ h₂ ↦ ?_⟩, fun k α hstep hback ↦ ?_⟩
  · -- Cut: both premises are entailed by a common finite subset.
    obtain ⟨F, hF, hfin, h₁, h₂⟩ := hcommon h₁ h₂
    exact ⟨F, hF, hfin, (hcum F).cut α β γ h₁ h₂⟩
  · -- Cautious monotonicity: both premises are entailed by a common finite subset.
    obtain ⟨F, hF, hfin, h₁, h₂⟩ := hcommon h₁ h₂
    exact ⟨F, hF, hfin, (hcum F).cautiousMonotonicity α β γ h₁ h₂⟩
  · -- Loop has `k + 1` premises. Take the union of the finite subsets for them.
    choose! F hF hfin hent using hstep
    obtain ⟨F', hF', hfin', hent'⟩ := hback
    refine ⟨F' ∪ ⋃ i ∈ {i | i < k}, F i, Set.union_subset hF' (Set.iUnion₂_subset hF),
      hfin'.union ((Set.finite_lt_nat k).biUnion hfin), (hcum _).loop k α (fun i hi ↦ ?_) ?_⟩
    · exact hmono ((Set.subset_biUnion_of_mem (u := F) (show i ∈ {i | i < k} from hi)).trans
        Set.subset_union_right) (hent i hi)
    · exact hmono Set.subset_union_left hent'

/-! ### The material counterpart -/

variable [C.IsClassical]

/-- For any set of formulas `X`, the assertions `α |~ β` for which `α ⟹ β` follows from `X` form a
monotonic consequence relation. -/
theorem isMonotonic_imp_mem (X : Set L) : IsMonotonic C fun α β ↦ (α ⟹ β) ∈ C X where
  -- Each rule is a tautological implication between the material counterparts.
  reflexivity _ := mem_of_taut₀ fun v ↦ by simp
  leftLogicalEquivalence _ _ _ hαβ hγ :=
    mem_of_taut₂ (mem_mono hαβ (Set.empty_subset X)) hγ fun v ↦ by simp; tauto
  rightWeakening _ _ _ hαβ hα :=
    mem_of_taut₂ (mem_mono hαβ (Set.empty_subset X)) hα fun v ↦ by simp; tauto
  cut _ _ _ hγ hβ := mem_of_taut₂ hγ hβ fun v ↦ by simp; tauto
  cautiousMonotonicity _ _ _ _ hγ := mem_of_taut₁ hγ fun v ↦ by simp; tauto
  contraposition _ _ hβ := mem_of_taut₁ hβ fun v ↦ by simp; tauto

omit [C.IsClassical] in
/-- The relation defined by the material counterpart of `K` contains `K`. -/
theorem satisfies_imp_mem_material : Satisfies (fun α β ↦ (α ⟹ β) ∈ C (material K)) K :=
  -- `α ⟹ β` is one of the premises.
  fun p hp ↦ mem_of_mem ⟨p, hp, rfl⟩

variable [C.IsCompact]

/-- Let `R` be a preferential relation that contains `K`, and let `θ` be implied by all antecedents
of `K`. Then all formulas that follow from the material counterpart of `K` are consequences of `θ`.
This is the common argument for results on exceptional formulas and on rational extensions. -/
theorem IsPreferential.of_mem_material (h : IsPreferential C R) (hK : Satisfies R K) {θ : L}
    (hθ : ∀ p ∈ K, ∀ v : Valuation L, v.Holds p.1 → v.Holds θ) (hα : α ∈ C (material K)) :
    R θ α := by
  -- The consequences of `θ` form a theory, so it suffices that they contain `γ ⟹ δ` for each
  -- assertion `γ |~ δ` of `K`.
  refine C.closure_min ?_ (h.isClosed_consequences θ) hα
  rintro _ ⟨p, hp, rfl⟩
  -- `γ` is equivalent to `θ ⊓ γ`; use the rule S.
  exact h.s _ _ _ (h.congr_left (hK p hp) fun v ↦ by have := hθ p hp v; simp; tauto)

/-- `K` preferentially entails `⊤ |~ α` iff `α` follows from the material counterpart of `K`.
Lehmann, Magidor (1992), Lemma 5.21. -/
theorem preferentialClosure_top_iff : PreferentialClosure C K ⊤ α ↔ α ∈ C (material K) := by
  constructor
  · -- (→) The relation defined by the material counterpart is preferential and contains `K`.
    exact fun h ↦ mem_of_taut₁ (h _ (isMonotonic_imp_mem _).isPreferential
      satisfies_imp_mem_material) fun v ↦ by simp
  · -- (←) `⊤` is implied by all antecedents of `K`.
    exact fun h _ hR hK ↦ hR.of_mem_material hK (fun _ _ v _ ↦ v.holds_top) h

/-- All monotonic consequence relations that contain `K` contain `α |~ β` iff `α ⟹ β` follows from
the material counterpart of `K`. Kraus, Lehmann, Magidor (1990), Corollary 7.6, equivalence of (3)
and (4). -/
theorem forall_isMonotonic_iff :
    (∀ R, IsMonotonic C R → Satisfies R K → R α β) ↔ (α ⟹ β) ∈ C (material K) := by
  constructor
  · -- (→) The relation defined by the material counterpart is monotonic and contains `K`.
    exact fun h ↦ h _ (isMonotonic_imp_mem _) satisfies_imp_mem_material
  · -- (←) `⊤ |~ α ⟹ β`, hence `α |~ α ⟹ β` by monotonicity, and `α |~ β`.
    intro h R hR hK
    have h₁ : R ⊤ (α ⟹ β) :=
      hR.isPreferential.of_mem_material hK (fun _ _ v _ ↦ v.holds_top) h
    exact hR.mpc _ _ _ (hR.isCumulativeMonotonic.monotonicity _ _ _
      (mem_of_taut₀ fun v ↦ by simp) h₁) (hR.reflexivity α)

/-- Entailment in the system M is compact. Kraus, Lehmann, Magidor (1990), Corollary 7.7. -/
theorem exists_finite_of_forall_isMonotonic
    (h : ∀ R, IsMonotonic C R → Satisfies R K → R α β) :
    ∃ F ⊆ K, F.Finite ∧ ∀ R, IsMonotonic C R → Satisfies R F → R α β := by
  -- `α ⟹ β` follows from the material counterpart of a finite subset.
  obtain ⟨F, hF, hfin, hmem⟩ := Set.exists_subset_image_finite_and.1
    (IsCompact.exists_finite_subset (forall_isMonotonic_iff.1 h))
  exact ⟨F, hF, hfin, forall_isMonotonic_iff.2 hmem⟩

end KLM

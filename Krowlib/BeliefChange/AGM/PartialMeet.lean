/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.BeliefChange.AGM.LeviHarper
public import Krowlib.Logic.Tarskian.Lindenbaum

/-!
# Partial meet contraction and revision

Partial meet contraction intersects some of the maximal subsets of the belief set that do not imply
the formula to be given up. The basic postulates characterize exactly these operations.
Alchourrón, Gärdenfors, Makinson (1985), Section 2.

## Main definitions

* `AGM.remainders C K φ` (`K ⊥ φ` in the literature): the maximal subsets of `K` that do not imply
  `φ`.
* `AGM.IsSelection C K γ`: `γ` is a selection function for `K`; it selects some of the remainders.
* `AGM.partialMeet C K γ`: the partial meet contraction determined by `γ`.
* `AGM.selectionOf C K con`: the selection function that selects the remainders containing the
  result of `con`.

## Main results

* `AGM.isBasicContraction_iff_partialMeet`: an operation satisfies the basic postulates for
  contraction iff it is a partial meet contraction. Alchourrón, Gärdenfors, Makinson (1985),
  Observation 2.5.
* `AGM.isBasicRevision_iff_partialMeet`: an operation satisfies the basic postulates for revision
  iff it is a partial meet revision. Fermé, Hansson (2011), Table 1.

## Conventions

* Remainders `B`; selection functions `γ`.

## References

* C. E. Alchourrón, P. Gärdenfors, D. Makinson, *On the logic of theory change: partial meet
  contraction and revision functions*, Journal of Symbolic Logic 50 (1985).
* E. Fermé, S. O. Hansson, *AGM 25 years: twenty-five years of research in belief change*, Journal
  of Philosophical Logic 40 (2011).
-/

@[expose] public section

namespace AGM

open Tarskian ConsequenceSystem

variable {L : Type*} (C : ConsequenceSystem L) (K : Set L)

/-! ### Definitions -/

/-- The remainders of `K` by `φ`, written `K ⊥ φ`: the maximal subsets of `K` that do not imply `φ`.
Alchourrón, Gärdenfors, Makinson (1985), Section 2. -/
def remainders (φ : L) : Set (Set L) := {B | Maximal (fun B ↦ B ⊆ K ∧ φ ∉ C B) B}

/-- `γ` is a selection function for `K`: it selects a nonempty set of remainders from each set of
remainders `K ⊥ φ`, and `{K}` if there are none. Alchourrón, Gärdenfors, Makinson (1985),
Section 2. -/
structure IsSelection (γ : Set (Set L) → Set (Set L)) : Prop where
  /-- If there are remainders, then only remainders are selected. -/
  subset : ∀ φ, (remainders C K φ).Nonempty → γ (remainders C K φ) ⊆ remainders C K φ
  /-- If there are remainders, then some are selected. -/
  nonempty : ∀ φ, (remainders C K φ).Nonempty → (γ (remainders C K φ)).Nonempty
  /-- If there are no remainders, then `K` is selected. -/
  eq_of_empty : ∀ φ, remainders C K φ = ∅ → γ (remainders C K φ) = {K}

/-- The partial meet contraction determined by `γ`: the intersection of the selected remainders.
Alchourrón, Gärdenfors, Makinson (1985), Section 2. -/
def partialMeet (γ : Set (Set L) → Set (Set L)) (φ : L) : Set L := ⋂₀ γ (remainders C K φ)

/-- The selection function of an operation `con`: it selects the remainders in `K ⊥ φ` that contain
`con φ`, and `K` if there are no remainders. Alchourrón, Gärdenfors, Makinson (1985), proof of
Observation 2.5.

Deviation: a selection function is applied to the set `K ⊥ φ` and not to `φ`, so the paper's
definition by `con φ` needs that `con φ` only depends on `K ⊥ φ`. This is not discussed there; it
is shown in `con_eq_of_remainders_eq`. -/
def selectionOf (con : L → Set L) (R : Set (Set L)) : Set (Set L) :=
  {B | (R = ∅ ∧ B = K) ∨ (B ∈ R ∧ ∃ φ, R = remainders C K φ ∧ con φ ⊆ B)}

variable {C K} {B X : Set L} {φ ψ χ : L} {γ : Set (Set L) → Set (Set L)} {con : L → Set L}

/-! ### Remainders -/

/-- Membership in `remainders`, unfolded. -/
theorem mem_remainders : B ∈ remainders C K φ ↔ Maximal (fun B ↦ B ⊆ K ∧ φ ∉ C B) B :=
  -- Holds by definition of `remainders`.
  Iff.rfl

/-- A remainder is a subset of `K`. -/
theorem subset_of_mem_remainders (hB : B ∈ remainders C K φ) : B ⊆ K :=
  -- By definition of `remainders`.
  (mem_remainders.1 hB).prop.1

/-- A remainder for `φ` does not imply `φ`. -/
theorem notMem_of_mem_remainders (hB : B ∈ remainders C K φ) : φ ∉ C B :=
  -- By definition of `remainders`.
  (mem_remainders.1 hB).prop.2

/-- A remainder is maximal: larger subsets of `K` that do not imply `φ` are equal to it. -/
theorem subset_of_superset_remainder (hB : B ∈ remainders C K φ) (hX : X ⊆ K) (hφ : φ ∉ C X)
    (h : B ⊆ X) : X ⊆ B :=
  -- By definition of `remainders`.
  (mem_remainders.1 hB).2 ⟨hX, hφ⟩ h

/-- The remainders of a belief set are belief sets. -/
theorem isClosed_of_mem_remainders (hK : C.IsClosed K) (hB : B ∈ remainders C K φ) :
    C.IsClosed B := by
  -- `C B` is a subset of `K` that does not imply `φ`, so it is contained in the maximal set `B`.
  refine ClosureOperator.isClosed_iff_closure_le.2 (subset_of_superset_remainder hB
    (C.closure_min (subset_of_mem_remainders hB) hK) ?_ (C.le_closure B))
  rw [C.idempotent]
  exact notMem_of_mem_remainders hB

/-- If `φ ∉ K`, then `K` is its only remainder. -/
theorem remainders_eq_of_notMem (hK : C.IsClosed K) (hφ : φ ∉ K) : remainders C K φ = {K} := by
  -- `K` is a subset of itself that does not imply `φ`.
  have h : K ⊆ K ∧ φ ∉ C K := ⟨subset_rfl, by rwa [mem_iff_of_isClosed hK]⟩
  ext B
  constructor
  · -- "⊆": a maximal set `B ⊆ K` is `K`.
    exact fun hB ↦ subset_antisymm (subset_of_mem_remainders hB)
      (subset_of_superset_remainder hB h.1 h.2 (subset_of_mem_remainders hB))
  · -- "⊇": `K` is maximal among its subsets.
    rintro rfl
    exact ⟨h, fun _ h' _ ↦ h'.1⟩

/-- If `φ ∈ K`, then `K` is not a remainder. -/
theorem ne_of_mem_remainders (hφ : φ ∈ K) (hB : B ∈ remainders C K φ) : B ≠ K :=
  -- `K` implies `φ`.
  fun h ↦ notMem_of_mem_remainders hB (h ▸ mem_of_mem hφ)

/-- Equivalent formulas have the same remainders. -/
theorem remainders_congr (h : C {φ} = C {ψ}) : remainders C K φ = remainders C K ψ := by
  obtain ⟨hφ, hψ⟩ := singleton_eq_iff.1 h
  -- A set implies `φ` iff it implies `ψ`.
  have heq : ∀ B, φ ∈ C B ↔ ψ ∈ C B := fun B ↦
    ⟨fun h ↦ mem_trans hψ (Set.singleton_subset_iff.2 h),
      fun h ↦ mem_trans hφ (Set.singleton_subset_iff.2 h)⟩
  simp only [remainders, heq]

/-- In a compact logic, every subset of `K` that does not imply `φ` is contained in a remainder. -/
theorem exists_remainder_superset [C.IsCompact] (hX : X ⊆ K) (hφ : φ ∉ C X) :
    ∃ B ∈ remainders C K φ, X ⊆ B := by
  -- This is Lindenbaum's lemma relative to `K`.
  obtain ⟨B, hXB, hB⟩ := exists_maximal_superset hX hφ
  exact ⟨B, hB, hXB⟩

/-- In a compact logic, a formula that is not a tautology has remainders. -/
theorem remainders_nonempty [C.IsCompact] (hφ : φ ∉ C ∅) : (remainders C K φ).Nonempty := by
  -- The empty set does not imply `φ`, so it is contained in a remainder.
  obtain ⟨B, hB, -⟩ := exists_remainder_superset (K := K) (Set.empty_subset K) hφ
  exact ⟨B, hB⟩

/-- A tautology has no remainders. -/
theorem remainders_eq_empty (hφ : φ ∈ C ∅) : remainders C K φ = ∅ :=
  -- A tautology is implied by every set.
  Set.eq_empty_of_forall_notMem fun _ hB ↦
    notMem_of_mem_remainders hB (mem_mono hφ (Set.empty_subset _))

variable [Connectives L] [C.IsClassical]

/-- A remainder that does not contain `ψ ∈ K` contains `ψ ⟹ φ`: adding `ψ` would imply `φ`. -/
theorem imp_mem_of_notMem (hK : C.IsClosed K) (hB : B ∈ remainders C K φ) (hψ : ψ ∈ K)
    (hψB : ψ ∉ B) : (ψ ⟹ φ) ∈ B := by
  by_contra h
  -- If `ψ ⟹ φ` is not in the belief set `B`, then `B ∪ {ψ}` does not imply `φ`.
  have hn : φ ∉ C (insert ψ B) := fun hmem ↦
    h ((mem_iff_of_isClosed (isClosed_of_mem_remainders hK hB)).1 (mem_insert_iff.1 hmem))
  -- So `B ∪ {ψ} ⊆ B` by maximality, a contradiction.
  exact hψB (subset_of_superset_remainder hB
    (Set.insert_subset hψ (subset_of_mem_remainders hB)) hn (Set.subset_insert _ _)
    (Set.mem_insert _ _))

/-- Every remainder in `K ⊥ φ` contains `φ ⟹ ψ` for all `ψ ∈ K`. This gives the recovery postulate.
Alchourrón, Gärdenfors, Makinson (1985), Lemma 2.1.

Deviation: the paper shows that `K` follows from `φ` and the intersection of all remainders, by a
characterization of this intersection from an earlier paper; this is the same statement for each
remainder, with a direct proof. -/
theorem imp_mem_of_mem_remainders (hK : C.IsClosed K) (hB : B ∈ remainders C K φ) (hψ : ψ ∈ K) :
    (φ ⟹ ψ) ∈ B := by
  have hBc := isClosed_of_mem_remainders hK hB
  by_contra h
  -- `φ ⟹ ψ` is in `K`, so if it is not in `B`, then `(φ ⟹ ψ) ⟹ φ` is.
  have himp : (φ ⟹ ψ) ∈ K :=
    (mem_iff_of_isClosed hK).1 (mem_of_taut₁ (mem_of_mem hψ) fun v ↦ by simp; tauto)
  -- This formula tautologically implies `φ`, but `B` does not imply `φ`.
  exact notMem_of_mem_remainders hB (mem_of_taut₁ (mem_of_mem (imp_mem_of_notMem hK hB himp h))
    fun v ↦ by simp; tauto)

/-- A remainder for `φ` is a remainder for every formula of `K` that it does not contain.
Alchourrón, Gärdenfors, Makinson (1985), Lemma 2.4. -/
theorem mem_remainders_of_notMem (hK : C.IsClosed K) (hB : B ∈ remainders C K φ) (hψ : ψ ∈ K)
    (hψB : ψ ∉ B) : B ∈ remainders C K ψ := by
  have hBc := isClosed_of_mem_remainders hK hB
  -- `B` is a subset of `K` that does not imply `ψ`.
  refine ⟨⟨subset_of_mem_remainders hB, by rwa [mem_iff_of_isClosed hBc]⟩, fun B' hB' hBB' ↦ ?_⟩
  -- Let `B'` be a larger such set. If `B' ⊆ B` fails, then `B'` implies `φ` by maximality of `B`.
  by_contra hne
  have hφ : φ ∈ C B' := by
    by_contra hφ
    exact hne (subset_of_superset_remainder hB hB'.1 hφ hBB')
  -- But `φ ⟹ ψ` is in `B ⊆ B'`, so `B'` implies `ψ`, a contradiction.
  exact hB'.2 (mem_of_taut₂ hφ (mem_of_mem (hBB' (imp_mem_of_mem_remainders hK hB hψ)))
    fun v ↦ by simp; tauto)

/-! ### Partial meet contractions satisfy the basic postulates -/

omit [Connectives L] [C.IsClassical] in
/-- A selection function always selects some set, and it selects only belief sets that are subsets
of `K`. -/
theorem IsSelection.nonempty_and_forall (hK : C.IsClosed K) (hγ : IsSelection C K γ) (φ : L) :
    (γ (remainders C K φ)).Nonempty ∧ ∀ B ∈ γ (remainders C K φ), B ⊆ K ∧ C.IsClosed B := by
  rcases (remainders C K φ).eq_empty_or_nonempty with h | h
  · -- Without remainders, only `K` is selected.
    rw [hγ.eq_of_empty φ h]
    exact ⟨Set.singleton_nonempty K, by rintro _ rfl; exact ⟨subset_rfl, hK⟩⟩
  · -- Otherwise only remainders are selected.
    exact ⟨hγ.nonempty φ h, fun B hB ↦ ⟨subset_of_mem_remainders (hγ.subset φ h hB),
      isClosed_of_mem_remainders hK (hγ.subset φ h hB)⟩⟩

omit [Connectives L] [C.IsClassical] in
/-- If `φ ∉ K`, then only `K` is selected. -/
theorem IsSelection.eq_of_notMem (hK : C.IsClosed K) (hγ : IsSelection C K γ) (hφ : φ ∉ K) :
    γ (remainders C K φ) = {K} := by
  -- `K` is the only remainder, and some remainder is selected.
  have hR := remainders_eq_of_notMem hK hφ
  have hne : (remainders C K φ).Nonempty := hR ▸ Set.singleton_nonempty K
  exact (Set.Nonempty.subset_singleton_iff (hγ.nonempty φ hne)).1 (hR ▸ hγ.subset φ hne)

/-- Partial meet contractions satisfy the basic postulates. Alchourrón, Gärdenfors, Makinson
(1985), Observation 2.3. -/
theorem IsSelection.isBasicContraction [C.IsCompact] (hK : C.IsClosed K)
    (hγ : IsSelection C K γ) : IsBasicContraction C K (partialMeet C K γ) where
  -- The intersection of belief sets is a belief set.
  closure φ := ClosureOperator.sInf_isClosed fun B hB ↦ ((hγ.nonempty_and_forall hK φ).2 B hB).2
  inclusion φ := by
    -- Some set is selected, and it is a subset of `K`.
    obtain ⟨⟨B, hB⟩, h⟩ := hγ.nonempty_and_forall hK φ
    exact (Set.sInter_subset_of_mem hB).trans (h B hB).1
  vacuity φ hφ := by
    -- Only `K` is selected.
    rw [partialMeet, hγ.eq_of_notMem hK hφ, Set.sInter_singleton]
  success φ hφ hmem := by
    -- By compactness there are remainders. One of them is selected, and it does not contain `φ`.
    have hne := remainders_nonempty (K := K) hφ
    obtain ⟨B, hB⟩ := hγ.nonempty φ hne
    exact notMem_of_mem_remainders (hγ.subset φ hne hB) (mem_of_mem (hmem B hB))
  extensionality φ ψ h := by
    -- Equivalent formulas have the same remainders.
    rw [partialMeet, partialMeet, remainders_congr h]
  recovery φ ψ hψ := by
    -- All selected sets contain `φ ⟹ ψ`: remainders by Lemma 2.1, and `K` since it contains `ψ`.
    refine mem_insert_iff.2 (mem_of_mem fun B hB ↦ ?_)
    rcases (remainders C K φ).eq_empty_or_nonempty with h | h
    · rw [hγ.eq_of_empty φ h] at hB
      rw [Set.mem_singleton_iff.1 hB]
      exact (mem_iff_of_isClosed hK).1 (mem_of_taut₁ (mem_of_mem hψ) fun v ↦ by simp; tauto)
    · exact imp_mem_of_mem_remainders hK (hγ.subset φ h hB) hψ

/-! ### Operations satisfying the basic postulates are partial meet contractions -/

omit [Connectives L] [C.IsClassical] in
/-- The result of a basic contraction by `φ` only depends on the remainders of `φ`. Used to show
that `selectionOf` selects as intended. -/
theorem IsBasicContraction.con_eq_of_remainders_eq [C.IsCompact] (hK : C.IsClosed K)
    (h : IsBasicContraction C K con) (heq : remainders C K φ = remainders C K ψ) :
    con φ = con ψ := by
  -- If `φ ∈ K` and both formulas have the same remainders, then `φ` implies `ψ`: otherwise some
  -- remainder for `ψ` contains `φ`, and it is no remainder for `φ`.
  have key : ∀ φ ψ, φ ∈ K → remainders C K φ = remainders C K ψ → ψ ∈ C {φ} := by
    intro φ ψ hφ heq
    by_contra hn
    obtain ⟨B, hB, hφB⟩ := exists_remainder_superset (Set.singleton_subset_iff.2 hφ) hn
    exact notMem_of_mem_remainders (heq ▸ hB) (mem_of_mem (hφB rfl))
  -- If `φ ∉ K`, then `K` is a remainder for both formulas, so `ψ ∉ K`.
  have key' : ∀ φ ψ, φ ∉ K → remainders C K φ = remainders C K ψ → ψ ∉ K := by
    intro φ ψ hφ heq hψ
    have hmem : K ∈ remainders C K ψ := by rw [← heq, remainders_eq_of_notMem hK hφ]; rfl
    exact ne_of_mem_remainders hψ hmem rfl
  by_cases hφ : φ ∈ K
  · -- If `φ ∈ K`, then `ψ ∈ K`, and both formulas are equivalent.
    have hψ : ψ ∈ K := by_contra fun hψ ↦ key' ψ φ hψ heq.symm hφ
    exact h.extensionality φ ψ (singleton_eq_iff.2 ⟨key ψ φ hψ heq.symm, key φ ψ hφ heq⟩)
  · -- If `φ ∉ K`, then `ψ ∉ K`, and both contractions are `K`.
    rw [h.vacuity φ hφ, h.vacuity ψ (key' φ ψ hφ heq)]

omit [Connectives L] [C.IsClassical] in
/-- For a basic contraction, `selectionOf` selects the remainders that contain the result of the
contraction. -/
theorem IsBasicContraction.mem_selectionOf_iff [C.IsCompact] (hK : C.IsClosed K)
    (h : IsBasicContraction C K con) (hne : (remainders C K φ).Nonempty) :
    B ∈ selectionOf C K con (remainders C K φ) ↔ B ∈ remainders C K φ ∧ con φ ⊆ B := by
  constructor
  · -- (→) Go through the two cases of the definition.
    rintro (⟨hempty, -⟩ | ⟨hB, ψ, heq, hψ⟩)
    · -- There are remainders by assumption.
      exact absurd hempty hne.ne_empty
    · -- `ψ` has the same remainders as `φ`, hence the same contraction.
      exact ⟨hB, h.con_eq_of_remainders_eq hK heq ▸ hψ⟩
  · -- (←) `φ` itself is a witness.
    exact fun ⟨hB, hφ⟩ ↦ .inr ⟨hB, φ, rfl, hφ⟩

omit [Connectives L] [C.IsClassical] in
/-- For a basic contraction, `selectionOf` is a selection function. Alchourrón, Gärdenfors,
Makinson (1985), Observation 2.5, parts (i) and (ii) of the proof. -/
theorem IsBasicContraction.isSelection_selectionOf [C.IsCompact] (hK : C.IsClosed K)
    (h : IsBasicContraction C K con) : IsSelection C K (selectionOf C K con) where
  -- Only remainders are selected, by definition.
  subset φ hne B hB := ((h.mem_selectionOf_iff hK hne).1 hB).1
  nonempty φ hne := by
    -- `φ` is no tautology, since it has remainders. So `con φ` does not imply `φ` by success, and
    -- by compactness it is contained in a remainder.
    have hφ : φ ∉ C ∅ := fun hφ ↦ hne.ne_empty (remainders_eq_empty hφ)
    obtain ⟨B, hB, hsub⟩ := exists_remainder_superset (h.inclusion φ) (φ := φ)
      (by rw [mem_iff_of_isClosed (h.closure φ)]; exact h.success φ hφ)
    exact ⟨B, (h.mem_selectionOf_iff hK hne).2 ⟨hB, hsub⟩⟩
  eq_of_empty φ hempty := by
    -- Without remainders, `K` is selected by definition.
    ext B
    simp [selectionOf, hempty]

/-- A basic contraction is the partial meet contraction determined by `selectionOf`. Alchourrón,
Gärdenfors, Makinson (1985), Observation 2.5, part (iii) of the proof. -/
theorem IsBasicContraction.partialMeet_selectionOf [C.IsCompact] (hK : C.IsClosed K)
    (h : IsBasicContraction C K con) : partialMeet C K (selectionOf C K con) = con := by
  have hγ := h.isSelection_selectionOf hK
  funext φ
  by_cases hφ : φ ∈ C ∅
  · -- If `φ` is a tautology, then only `K` is selected, and `con φ = K` by recovery.
    rw [partialMeet, hγ.eq_of_empty φ (remainders_eq_empty hφ), Set.sInter_singleton]
    refine subset_antisymm (fun ψ hψ ↦ (mem_iff_of_isClosed (h.closure φ)).1 ?_) (h.inclusion φ)
    exact mem_trans (h.recovery φ hψ)
      (Set.insert_subset (mem_mono hφ (Set.empty_subset _)) (C.le_closure _))
  have hne := remainders_nonempty (K := K) hφ
  -- "⊇": all selected remainders contain `con φ` by definition.
  refine subset_antisymm (fun ψ hψ ↦ ?_)
    (Set.subset_sInter fun B hB ↦ ((h.mem_selectionOf_iff hK hne).1 hB).2)
  -- "⊆": let `ψ` be in all selected remainders. If `φ ∉ K`, then `con φ = K` by vacuity.
  have hψK : ψ ∈ K := (hγ.isBasicContraction hK).inclusion φ hψ
  by_cases hφK : φ ∈ K
  swap
  · exact h.vacuity φ hφK ▸ hψK
  by_contra hψc
  -- Otherwise suppose `ψ ∉ con φ`. By recovery `ψ` follows from `con φ` and `φ`, so it does not
  -- follow from `con φ` and `∼φ`. Hence `con φ` does not imply `φ ⊔ ψ`.
  have hor : φ ⊔ ψ ∉ C (con φ) := fun hor ↦ hψc ((mem_iff_of_isClosed (h.closure φ)).1
    (mem_of_taut₂ hor (mem_insert_iff.1 (h.recovery φ hψK)) fun v ↦ by simp; tauto))
  -- So some remainder `B` for `φ ⊔ ψ` contains `con φ`. It contains neither `φ` nor `ψ`.
  obtain ⟨B, hB, hsub⟩ := exists_remainder_superset (h.inclusion φ) hor
  have hφB : φ ∉ B := fun hmem ↦ notMem_of_mem_remainders hB
    (mem_of_taut₁ (mem_of_mem hmem) fun v ↦ by simp; tauto)
  have hψB : ψ ∉ B := fun hmem ↦ notMem_of_mem_remainders hB
    (mem_of_taut₁ (mem_of_mem hmem) fun v ↦ by simp; tauto)
  -- By Lemma 2.4 it is a remainder for `φ`, so it is selected, a contradiction.
  exact hψB (hψ B ((h.mem_selectionOf_iff hK hne).2
    ⟨mem_remainders_of_notMem hK hB hφK hφB, hsub⟩))

/-- **Representation theorem for basic contraction**: an operation on a belief set satisfies the
basic postulates for contraction iff it is a partial meet contraction. Alchourrón, Gärdenfors,
Makinson (1985), Observation 2.5. -/
theorem isBasicContraction_iff_partialMeet [C.IsCompact] (hK : C.IsClosed K) :
    IsBasicContraction C K con ↔ ∃ γ, IsSelection C K γ ∧ con = partialMeet C K γ := by
  constructor
  · -- (→) Take the selection function of `con`.
    exact fun h ↦ ⟨_, h.isSelection_selectionOf hK, (h.partialMeet_selectionOf hK).symm⟩
  · -- (←) Partial meet contractions satisfy the postulates.
    rintro ⟨γ, hγ, rfl⟩
    exact hγ.isBasicContraction hK

/-- **Representation theorem for basic revision**: an operation on a belief set satisfies the basic
postulates for revision iff it is a partial meet revision, i.e. defined from a partial meet
contraction by the Levi identity. Fermé, Hansson (2011), Table 1. -/
theorem isBasicRevision_iff_partialMeet [C.IsCompact] (hK : C.IsClosed K) {rev : L → Set L} :
    IsBasicRevision C K rev ↔
      ∃ γ, IsSelection C K γ ∧ rev = levi C (partialMeet C K γ) := by
  constructor
  · -- (→) The Harper identity gives a basic contraction, which is a partial meet contraction; the
    -- Levi identity gives `rev` back.
    intro h
    obtain ⟨γ, hγ, heq⟩ := (isBasicContraction_iff_partialMeet hK).1 (h.harper hK)
    exact ⟨γ, hγ, by rw [← heq, levi_harper hK h]⟩
  · -- (←) The Levi identity turns basic contractions into basic revisions.
    rintro ⟨γ, hγ, rfl⟩
    exact (hγ.isBasicContraction hK).toIsWithdrawal.levi

end AGM

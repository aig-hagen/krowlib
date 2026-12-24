/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.Classical
public import Mathlib.Order.Zorn

/-!
# Complete theories and Lindenbaum's lemma

Every classical and compact consequence system is the semantic entailment of a classical
satisfaction system, whose models are the complete theories. So results that are proved with models
hold for all such consequence systems.

## Main definitions

* `Tarskian.ConsequenceSystem.IsComplete C K`: the theory `K` contains exactly one of `φ` and `∼φ`,
  for every formula `φ`.
* `Tarskian.ConsequenceSystem.completeTheories C`: the satisfaction system of the complete theories.

## Main results

* `Tarskian.ConsequenceSystem.exists_maximal_superset`: Lindenbaum's lemma. In a compact logic, a
  set that does not imply `φ` can be extended to a maximal one.
* `Tarskian.ConsequenceSystem.toConsequenceSystem_completeTheories`: a classical and compact
  consequence system is the entailment of its complete theories.

## References

* A. Tarski, *Fundamentale Begriffe der Methodologie der deduktiven Wissenschaften I*, Monatshefte
  für Mathematik und Physik 37 (1930).
-/

@[expose] public section

namespace Tarskian.ConsequenceSystem

variable {L : Type*} (C : ConsequenceSystem L) {X K : Set L} {φ : L}

variable {C} in
/-- Lindenbaum's lemma, relative to a set `K`: in a compact logic, every subset of `K` that does not
imply `φ` is contained in a maximal such subset. Tarski (1930) attributes the case that `K` contains
all formulas to Lindenbaum. -/
theorem exists_maximal_superset [hC : C.IsCompact] (hX : X ⊆ K) (hφ : φ ∉ C X) :
    ∃ B, X ⊆ B ∧ Maximal (fun B ↦ B ⊆ K ∧ φ ∉ C B) B := by
  -- The union of a nonempty chain `c` of subsets that do not imply `φ` does not imply `φ`.
  have hchain : ∀ c ⊆ {B | B ⊆ K ∧ φ ∉ C B}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ B ∈ {B | B ⊆ K ∧ φ ∉ C B}, ∀ B' ∈ c, B' ⊆ B := by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun B hB ↦ (hc hB).1, fun hmem ↦ ?_⟩,
      fun B hB ↦ Set.subset_sUnion_of_mem hB⟩
    -- Otherwise a finite subset of the union implies `φ`. It is contained in a member of `c`.
    obtain ⟨Y, hY, hYfin, hYφ⟩ := hC.exists_finite_subset hmem
    obtain ⟨B, hB, hYB⟩ :=
      hchain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne hYfin hY
    exact (hc hB).2 (mem_mono hYφ hYB)
  -- So by Zorn's lemma there is a maximal one above `X`.
  exact zorn_subset_nonempty _ hchain X ⟨hX, hφ⟩

variable [Connectives L]

/-- `K` is a complete theory: it is closed under consequence, does not contain `⊥`, and contains `φ`
or `∼φ` for every formula `φ`. -/
structure IsComplete (K : Set L) : Prop where
  /-- `K` is a theory. -/
  isClosed : C.IsClosed K
  /-- `K` is consistent. -/
  bot_notMem : ⊥ ∉ K
  /-- `K` decides every formula. -/
  mem_or_not_mem : ∀ φ, φ ∈ K ∨ ∼φ ∈ K

/-- The satisfaction system whose models are the complete theories; a complete theory satisfies its
members. -/
def completeTheories : SatisfactionSystem {K : Set L // C.IsComplete K} L where
  Sat K φ := φ ∈ K.val

variable {C} [C.IsClassical]

/-- A complete theory contains `∼φ` iff it does not contain `φ`. -/
theorem IsComplete.not_mem_iff (hK : C.IsComplete K) : ∼φ ∈ K ↔ φ ∉ K := by
  refine ⟨fun hn hφ ↦ hK.bot_notMem ?_, (hK.mem_or_not_mem φ).resolve_left⟩
  -- A theory that contains `φ` and `∼φ` contains `⊥`.
  exact (mem_iff_of_isClosed hK.isClosed).1
    (mem_of_taut₂ (mem_of_mem hφ) (mem_of_mem hn) fun v ↦ by simp)

/-- Complete theories interpret the connectives classically. -/
instance isClassical_completeTheories : C.completeTheories.IsClassical := by
  -- Memberships in a complete theory `K` can be derived by tautological implications.
  have h₁ : ∀ (K : {K : Set L // C.IsComplete K}) {φ ψ : L}, φ ∈ K.val →
      (∀ v : Valuation L, v.Holds φ → v.Holds ψ) → ψ ∈ K.val := fun K _ _ hφ h ↦
    (mem_iff_of_isClosed K.property.isClosed).1 (mem_of_taut₁ (mem_of_mem hφ) h)
  have h₂ : ∀ (K : {K : Set L // C.IsComplete K}) {φ ψ χ : L}, φ ∈ K.val → ψ ∈ K.val →
      (∀ v : Valuation L, v.Holds φ → v.Holds ψ → v.Holds χ) → χ ∈ K.val := fun K _ _ _ hφ hψ h ↦
    (mem_iff_of_isClosed K.property.isClosed).1
      (mem_of_taut₂ (mem_of_mem hφ) (mem_of_mem hψ) h)
  have hnot : ∀ (K : {K : Set L // C.IsComplete K}) (φ : L), ∼φ ∈ K.val ↔ φ ∉ K.val :=
    fun K _ ↦ K.property.not_mem_iff
  refine ⟨fun K ↦ K.property.bot_notMem, fun K ↦ ?_, hnot, fun K φ ψ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
    fun K φ ψ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun K φ ψ ↦ ⟨fun h hφ ↦ ?_, fun h ↦ ?_⟩⟩
  · -- `⊤` is a tautology.
    exact mem_of_mem_empty K.property.isClosed (mem_of_taut₀ fun v ↦ v.holds_top)
  · -- A conjunction implies both conjuncts.
    exact ⟨h₁ K h fun v ↦ by simp; tauto, h₁ K h fun v ↦ by simp⟩
  · -- Both conjuncts imply the conjunction.
    exact h₂ K h.1 h.2 fun v ↦ by simp; tauto
  · -- If neither disjunct is in `K`, then their negations are, and so `K` contains `⊥`.
    by_contra hn
    rw [not_or] at hn
    refine K.property.bot_notMem (h₂ K h (h₂ K ((hnot K φ).2 hn.1) ((hnot K ψ).2 hn.2)
      (χ := ∼(φ ⊔ ψ)) fun v ↦ by simp; tauto) fun v ↦ by simp; tauto)
  · -- Each disjunct implies the disjunction.
    exact h.elim (h₁ K · fun v ↦ by simp; tauto) (h₁ K · fun v ↦ by simp; tauto)
  · -- Modus ponens.
    exact h₂ K h hφ fun v ↦ by simp
  · -- If `φ` is not in `K`, then `∼φ` is, and implies `φ ⟹ ψ`. Otherwise `ψ` is, and implies it.
    by_cases hφ : φ ∈ K.val
    · exact h₁ K (h hφ) fun v ↦ by simp; tauto
    · exact h₁ K ((hnot K φ).2 hφ) fun v ↦ by simp; tauto

/-- Completeness: a classical and compact consequence system is the semantic entailment of its
complete theories. -/
theorem toConsequenceSystem_completeTheories [C.IsCompact] :
    C.completeTheories.toConsequenceSystem = C := by
  ext X φ
  constructor
  · -- "⊆": if `φ` does not follow from `X`, extend `X` to a maximal set `B` that does not imply
    -- `φ`.
    intro h
    by_contra hφ
    obtain ⟨B, hXB, hB⟩ := exists_maximal_superset (Set.subset_univ X) hφ
    have hmax : ∀ {Y}, φ ∉ C Y → B ⊆ Y → Y ⊆ B := fun hY hBY ↦ hB.2 ⟨Set.subset_univ _, hY⟩ hBY
    have hclosed : C.IsClosed B := ClosureOperator.isClosed_iff_closure_le.2
      (hmax (by rw [C.idempotent]; exact hB.prop.2) (C.le_closure B))
    have hφB : φ ∉ B := fun hmem ↦ hB.prop.2 (mem_of_mem hmem)
    -- `B` is a complete theory: if it contains neither `ψ` nor `∼ψ`, then `φ` follows from `B` with
    -- `ψ`, and from `B` with `∼ψ`, hence from `B`.
    have hcomplete : C.IsComplete B := by
      refine ⟨hclosed, fun hbot ↦ hφB ?_, fun ψ ↦ ?_⟩
      · exact (mem_iff_of_isClosed hclosed).1
          (mem_of_taut₁ (mem_of_mem hbot) fun v hv ↦ (v.not_holds_bot hv).elim)
      · by_contra hn
        rw [not_or] at hn
        refine hB.prop.2 (mem_of_insert_of_insert_not (φ := ψ) ?_ ?_)
        · by_contra hψ
          exact hn.1 (hmax hψ (Set.subset_insert _ _) (Set.mem_insert _ _))
        · by_contra hψ
          exact hn.2 (hmax hψ (Set.subset_insert _ _) (Set.mem_insert _ _))
    -- It is a model of `X` that does not satisfy `φ`, a contradiction.
    exact hφB (h ⟨B, hcomplete⟩ hXB)
  · -- "⊇": complete theories are closed under consequence.
    exact fun hφ K hK ↦ C.closure_min hK K.property.isClosed hφ

end Tarskian.ConsequenceSystem

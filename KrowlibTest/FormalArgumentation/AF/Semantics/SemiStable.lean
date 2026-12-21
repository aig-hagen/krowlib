/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel, Jonas Klein
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Stable
public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Semantics.SemiStable

/-!
# Sanity checks for semi-stable extensions

The two examples from Caminada (2006), with the arguments `A, B, C, …` numbered `0, 1, 2, …`, and
an infinite framework.

## Main definitions

* `AF.Examples.caminada1`: Caminada (2006), Example 1, with a semi-stable extension that is not
  stable.
* `AF.Examples.caminada2`: Caminada (2006), Example 2, with a preferred extension that is not
  semi-stable.
* `AF.Examples.noSemiStable`: Caminada, Verheij (2010), Figure 2, an infinite framework without
  semi-stable extensions.

## References

* M. Caminada, *Semi-stable semantics*, COMMA 2006.
* M. Caminada, B. Verheij, *On the existence of semi-stable extensions*, BNAIC 2010.
-/

@[expose] public section

namespace AF.Examples

open Set

/-! ### Example 1: semi-stable but not stable -/

/-- `A = 0, B = 1, C = 2, D = 3` with attacks `A → A`, `A → C`, `B → C`, `C → D`.
Caminada (2006), Example 1. -/
abbrev caminada1 : AF (Fin 4) := .ofList 4 [(0, 0), (0, 2), (1, 2), (2, 3)]

/-- `{B, D}` is complete: `B` is unattacked and defends `D` against `C`. -/
theorem caminada1_isComplete_one_three : caminada1.IsComplete {1, 3} := by
  -- Check the definition on the finite framework.
  decide

/-- `{B, D}` is semi-stable: its range is `{B, C, D}`, and the self-attacking `A` is in the range of
no conflict-free set, since only `A` attacks `A`. Caminada (2006), Example 1. -/
theorem caminada1_isSemiStable_one_three : caminada1.IsSemiStable {1, 3} := by
  -- Compare with the range of every set of arguments.
  decide

/-- `{B, D}` is not stable: it does not attack `A`. Caminada (2006), Example 1. -/
theorem caminada1_not_isStable_one_three : ¬caminada1.IsStable {1, 3} := by
  -- Check the definition on the finite framework.
  decide

/-! ### Example 2: preferred but not semi-stable -/

/-- `A = 0, B = 1, C = 2, D = 3, E = 4` with attacks `A ⇄ B`, `B → C` and the odd cycle
`C → D → E → C`. Caminada (2006), Example 2. -/
abbrev caminada2 : AF (Fin 5) := .ofList 5 [(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 2)]

/-- `{B, D}` is stable: `B` attacks `A` and `C`, and `D` attacks `E`. -/
theorem caminada2_isStable_one_three : caminada2.IsStable {1, 3} := by
  -- Check the definition on the finite framework.
  decide

/-- `{B, D}` is the only semi-stable extension. Caminada (2006), Example 2. -/
theorem caminada2_isSemiStable_iff {E : Set (Fin 5)} : caminada2.IsSemiStable E ↔ E = {1, 3} := by
  -- `E` is a finite set, and there are only finitely many of them.
  lift E to Finset (Fin 5) using E.toFinite
  norm_cast
  -- Check every finite set.
  revert E
  decide

/-- `{A}` is preferred: `B` is attacked by `A`, and without `B` no argument of the odd cycle can be
defended without a conflict. Caminada (2006), Example 2. -/
theorem caminada2_isPreferred_zero : caminada2.IsPreferred {0} := by
  -- Compare with every set of arguments.
  decide

/-- `{A}` is not semi-stable: its range `{A, B}` is strictly contained in the range of `{B, D}`,
which is all arguments. Caminada (2006), Example 2. -/
theorem caminada2_not_isSemiStable_zero : ¬caminada2.IsSemiStable {0} := by
  -- Compare with the range of every set of arguments.
  decide

/-- Not every preferred extension is semi-stable, so the converse of Caminada (2006), Theorem 2,
does not hold. Caminada (2006), Example 2. -/
theorem caminada2_isPreferred_zero_not_isSemiStable :
    caminada2.IsPreferred {0} ∧ ¬caminada2.IsSemiStable {0} :=
  ⟨caminada2_isPreferred_zero, caminada2_not_isSemiStable_zero⟩

/-- Not every semi-stable extension is stable, so the converse of Caminada (2006), Theorem 1,
does not hold. Caminada (2006), Example 1. -/
theorem caminada1_isSemiStable_one_three_not_isStable :
    caminada1.IsSemiStable {1, 3} ∧ ¬caminada1.IsStable {1, 3} :=
  ⟨caminada1_isSemiStable_one_three, caminada1_not_isStable_one_three⟩

/-! ### An infinite framework without semi-stable extensions -/

/-- The arguments `Aᵢ`, `Bᵢ` and `Cᵢ` of `noSemiStable`, with `i` starting at `0`. -/
inductive NoSemiStableArg
  /-- The self-attacking argument `Aᵢ`. -/
  | A (i : ℕ)
  /-- The argument `Bᵢ`, which attacks `A₀, …, Aᵢ` and all `Bₖ` with `k < i`. -/
  | B (i : ℕ)
  /-- The argument `Cᵢ`, in a mutual attack with `Bᵢ`. -/
  | C (i : ℕ)

open NoSemiStableArg in
/-- Each `Aᵢ` attacks itself, each `Bᵢ` attacks every `Aⱼ` with `j ≤ i` and every `Bₖ` with `k < i`,
and `Bᵢ` and `Cᵢ` attack each other. Caminada, Verheij (2010), Figure 2, where the indices start at
`1`. -/
def noSemiStable : AF NoSemiStableArg where
  args := univ
  att := {p | (∃ i, p = (A i, A i)) ∨ (∃ i, ∃ j ≤ i, p = (B i, A j)) ∨
    (∃ i, ∃ k < i, p = (B i, B k)) ∨ (∃ i, p = (B i, C i)) ∨ (∃ i, p = (C i, B i))}
  att_subset := by simp

open NoSemiStableArg in
/-- The set `{Bₙ} ∪ {Cⱼ | j ≠ n}` of arguments of `noSemiStable`. This is used for
`noSemiStable_not_isSemiStable`. -/
def noSemiStableSet (n : ℕ) : Set NoSemiStableArg := {x | x = B n ∨ ∃ j ≠ n, x = C j}

open NoSemiStableArg in
/-- `{Bₙ} ∪ {Cⱼ | j ≠ n}` is admissible. This is used for `noSemiStable_not_isSemiStable`. -/
theorem noSemiStableSet_isAdmissible (n : ℕ) :
    noSemiStable.IsAdmissible (noSemiStableSet n) := by
  refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
  · -- Conflict-free: `Bₙ` does not attack itself, and attacks no `Cⱼ` with `j ≠ n`.
    rintro x (rfl | ⟨i, hi, rfl⟩) y (rfl | ⟨j, hj, rfl⟩) <;>
      simp_all [noSemiStable, attacks_iff, eq_comm]
  · rintro x (rfl | ⟨i, hi, rfl⟩) y hy
    · -- `Bₙ` is attacked by `Cₙ`, which it attacks itself, and by `Bₘ` with `m > n`, which `Cₘ`
      -- attacks.
      rcases y with m | m | m
      · simp [noSemiStable, attacks_iff] at hy
      · have hm : n < m := by simpa [noSemiStable, attacks_iff] using hy
        exact ⟨C m, Or.inr ⟨m, hm.ne', rfl⟩, by simp [noSemiStable, attacks_iff]⟩
      · obtain rfl : n = m := by simpa [noSemiStable, attacks_iff] using hy
        exact ⟨B n, Or.inl rfl, by simp [noSemiStable, attacks_iff]⟩
    · -- `Cᵢ` is attacked only by `Bᵢ`, which it attacks itself.
      obtain rfl : y = B i := by simpa [noSemiStable, attacks_iff, eq_comm] using hy
      exact ⟨C i, Or.inr ⟨i, hi, rfl⟩, by simp [noSemiStable, attacks_iff]⟩

open NoSemiStableArg in
/-- The range of `{Bₙ} ∪ {Cⱼ | j ≠ n}` contains every argument except the `Aₘ` with `m > n`.
This is used for `noSemiStable_not_isSemiStable`. -/
theorem mem_range_noSemiStableSet {n : ℕ} {x : NoSemiStableArg} (hx : ∀ m > n, x ≠ A m) :
    x ∈ (noSemiStableSet n)⊕_noSemiStable := by
  rcases x with m | m | m
  · -- `Aₘ` with `m ≤ n` is attacked by `Bₙ`.
    have hm : m ≤ n := not_lt.1 fun h ↦ hx m h rfl
    exact Or.inr ⟨B n, Or.inl rfl, by simp [noSemiStable, attacks_iff, hm]⟩
  · -- `Bₙ` is in the set, and every other `Bₘ` is attacked by `Cₘ`.
    by_cases hm : m = n
    · exact Or.inl (Or.inl (by rw [hm]))
    · exact Or.inr ⟨C m, Or.inr ⟨m, hm, rfl⟩, by simp [noSemiStable, attacks_iff]⟩
  · -- `Cₙ` is attacked by `Bₙ`, and every other `Cₘ` is in the set.
    by_cases hm : m = n
    · exact Or.inr ⟨B n, Or.inl rfl, by simp [noSemiStable, attacks_iff, hm]⟩
    · exact Or.inl (Or.inr ⟨m, hm, rfl⟩)

open NoSemiStableArg in
/-- The range of a conflict-free set of `noSemiStable` contains no `Aₘ` from some index `n` on.
This is used for `noSemiStable_not_isSemiStable`. -/
theorem noSemiStable_exists_notMem_range {S : Set NoSemiStableArg}
    (hcf : noSemiStable.IsConflictFree S) : ∃ n, ∀ m ≥ n, A m ∉ S⊕_noSemiStable := by
  -- If `Aₘ` is in the range, then it is attacked by some `Bₖ ∈ S` with `k ≥ m`, since `Aₘ` attacks
  -- itself and is not in `S`.
  have hB : ∀ m, A m ∈ S⊕_noSemiStable → ∃ k ≥ m, B k ∈ S := by
    have hA : ∀ m, A m ∉ S := fun m hm ↦
      hcf.not_attacks _ hm _ hm (by simp [noSemiStable, attacks_iff])
    rintro m (hm | ⟨b, hb, hbm⟩)
    · exact absurd hm (hA m)
    · rcases b with k | k | k
      · exact absurd hb (hA k)
      · exact ⟨k, by simpa [noSemiStable, attacks_iff] using hbm, hb⟩
      · simp [noSemiStable, attacks_iff] at hbm
  by_cases h : ∃ i, B i ∈ S
  · -- If `Bᵢ ∈ S`, take `n = i + 1`: `Bₖ ∈ S` with `k > i` would attack `Bᵢ`.
    obtain ⟨i, hi⟩ := h
    refine ⟨i + 1, fun m hm hmem ↦ ?_⟩
    obtain ⟨k, hk, hkS⟩ := hB m hmem
    have hik : i < k := by omega
    exact hcf.not_attacks _ hkS _ hi (by simp [noSemiStable, attacks_iff, hik])
  · -- If `S` contains no `Bᵢ`, no `Aₘ` is in the range.
    refine ⟨0, fun m _ hmem ↦ ?_⟩
    obtain ⟨k, -, hkS⟩ := hB m hmem
    exact h ⟨k, hkS⟩

open NoSemiStableArg in
/-- `noSemiStable` has no semi-stable extension. Caminada, Verheij (2010), Figure 2. -/
theorem noSemiStable_not_isSemiStable (E : Set NoSemiStableArg) :
    ¬noSemiStable.IsSemiStable E := by
  intro hss
  -- The range of `E` contains no `Aₘ` with `m ≥ n`.
  obtain ⟨n, hn⟩ := noSemiStable_exists_notMem_range hss.isComplete.isAdmissible.isConflictFree
  -- So it is contained in the range of `{Bₙ} ∪ {Cⱼ | j ≠ n}`.
  have hsub : E⊕_noSemiStable ⊆ (noSemiStableSet n)⊕_noSemiStable :=
    fun x hx ↦ mem_range_noSemiStableSet fun m hm hxm ↦ hn m hm.le (hxm ▸ hx)
  -- By maximality the ranges are equal, but `Aₙ` is only in the second one.
  exact hn n le_rfl ((isSemiStable_iff_maximalFor_isAdmissible.1 hss).2
    (noSemiStableSet_isAdmissible n) hsub (mem_range_noSemiStableSet fun m hm h ↦ by
      -- `Aₙ = Aₘ` is impossible for `m > n`.
      cases h
      exact lt_irrefl _ hm))

end AF.Examples

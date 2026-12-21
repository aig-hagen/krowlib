/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Grounded
public import Krowlib.FormalArgumentation.AF.Semantics.StronglyAdmissible

/-!
# Sanity checks for strongly admissible sets

On the chain `0 → 1 → 2` the strongly admissible sets are `∅`, `{0}` and `{0, 2}`; on the mutual
attack `0 ⇄ 1` the set `{0}` is admissible but not strongly admissible. Two infinite frameworks from
Caminada (2025) check that the definition also works for infinite frameworks.

## Main definitions

* `AF.Examples.infiniteChain`: Caminada (2025), Figure 1, where only `∅` is strongly admissible,
  although there are other admissible sets.
* `AF.Examples.nonFinitary`: Caminada (2025), Figure 2, where the grounded extension is strongly
  admissible, but one of its arguments is in no finite iterate `Γⁿ(∅)`.

## References

* M. Caminada, *Strong Admissibility for Infinite Argumentation Frameworks*, ArgU 2025.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The strongly admissible sets of `0 → 1 → 2` are `∅`, `{0}` and `{0, 2}`: the unattacked `0`
needs no defenders, and `2` needs `0`. -/
theorem chain_isStronglyAdmissible_iff {S : Set (Fin 3)} :
    chain.IsStronglyAdmissible S ↔ S = ∅ ∨ S = {0} ∨ S = {0, 2} := by
  -- `S` is a finite set, and there are only finitely many of them.
  lift S to Finset (Fin 3) using S.toFinite
  norm_cast
  -- Check every finite set.
  revert S
  decide

/-- In `0 ⇄ 1`, `{0}` is admissible but not strongly admissible: only `0` itself defends `0` against
`1`. -/
theorem twoCycle_not_isStronglyAdmissible_zero :
    twoCycle.IsAdmissible {0} ∧ ¬twoCycle.IsStronglyAdmissible {0} := by
  -- Check both definitions on the finite framework.
  decide

/-! ### An infinite chain -/

/-- Each argument `i + 1` attacks `i`. Caminada (2025), Figure 1, where the indices start at `1`. -/
def infiniteChain : AF ℕ where
  args := univ
  att := {p | p.1 = p.2 + 1}
  att_subset := by simp

/-- The even arguments of `infiniteChain` form an admissible set. Caminada (2025), Figure 1. -/
theorem infiniteChain_isAdmissible_even : infiniteChain.IsAdmissible {n | n % 2 = 0} := by
  refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
  · -- Conflict-free: an attack is between neighbours, and only one of them is even.
    rintro a (ha : a % 2 = 0) b (hb : b % 2 = 0) (hab : a = b + 1)
    omega
  · -- The only attacker `a + 1` of an even `a` is attacked by `a + 2`, which is even.
    rintro a (ha : a % 2 = 0) b (hba : b = a + 1)
    exact ⟨a + 2, show (a + 2) % 2 = 0 by omega, show a + 2 = b + 1 by omega⟩

/-- In `infiniteChain` only `∅` is strongly admissible. Caminada (2025), Figure 1. -/
theorem infiniteChain_isStronglyAdmissible_iff {S : Set ℕ} :
    infiniteChain.IsStronglyAdmissible S ↔ S = ∅ := by
  -- No set strongly defends any argument `a`: by induction, the defenders of the attacker `a + 1`
  -- would be strongly defended themselves.
  have h : ∀ S a, ¬infiniteChain.StronglyDefends S a := by
    intro S a hsd
    induction hsd with
    | @intro S a T _ hdef _ ih =>
      obtain ⟨c, hc, -⟩ := hdef (a + 1) rfl
      exact ih c hc
  constructor
  · -- A strongly admissible set has no members.
    exact fun hS ↦ eq_empty_of_forall_notMem fun a ha ↦ h S a (hS.stronglyDefends a ha)
  · -- `∅` is strongly admissible.
    rintro rfl
    exact ⟨empty_subset _, fun _ ha ↦ ha.elim⟩

/-! ### A framework that is not finitary -/

/-- The arguments `Aᵢ` and `B` of `nonFinitary`, with `i` starting at `0`. -/
inductive NonFinitaryArg
  /-- The argument `Aᵢ`, which attacks `Aᵢ₊₁`, and `B` if `i` is odd. -/
  | A (i : ℕ)
  /-- The argument `B`, attacked by every `Aᵢ` with `i` odd. -/
  | B

open NonFinitaryArg in
/-- Each `Aᵢ` attacks `Aᵢ₊₁`, and each `Aᵢ` with `i` odd attacks `B`. Caminada (2025), Figure 2,
where the indices start at `1`. -/
def nonFinitary : AF NonFinitaryArg where
  args := univ
  att := {p | (∃ i, p = (A i, A (i + 1))) ∨ ∃ j, p = (A (2 * j + 1), B)}
  att_subset := by simp

open NonFinitaryArg in
/-- The set `{Aᵢ | i even} ∪ {B}`, the grounded extension of `nonFinitary`. -/
def nonFinitaryGrounded : Set NonFinitaryArg := insert B (Set.range fun j ↦ A (2 * j))

open NonFinitaryArg in
/-- `{Aᵢ | i even} ∪ {B}` is strongly admissible. Caminada (2025), Figure 2. -/
theorem nonFinitaryGrounded_isStronglyAdmissible :
    nonFinitary.IsStronglyAdmissible nonFinitaryGrounded := by
  -- A set that contains `A₀, A₂, …, A₂ₙ` strongly defends `A₂ₙ`, by induction on `n`.
  have hA : ∀ n (S : Set NonFinitaryArg), (∀ j ≤ n, A (2 * j) ∈ S) →
      nonFinitary.StronglyDefends S (A (2 * n)) := by
    intro n
    induction n with
    | zero =>
      -- `A₀` is not attacked.
      intro S _
      refine ⟨∅, empty_subset _, fun b hb ↦ ?_, fun _ hc ↦ hc.elim⟩
      simp [nonFinitary, attacks_iff] at hb
    | succ n ih =>
      -- The only attacker `A₂ₙ₊₁` of `A₂ₙ₊₂` is attacked by `A₂ₙ`.
      intro S hS
      refine ⟨{A (2 * n)}, singleton_subset_iff.2 ⟨hS n (by omega), by simp; omega⟩,
        fun b hb ↦ ?_, fun c hc ↦ ?_⟩
      · obtain ⟨i, rfl⟩ : ∃ i, b = A i := by
          cases b <;> simp_all [nonFinitary, attacks_iff]
        have hi : i = 2 * n + 1 := by simp [nonFinitary, attacks_iff] at hb; omega
        exact ⟨A (2 * n), rfl, by simp [nonFinitary, attacks_iff, hi]⟩
      · -- `A₂ₙ` is strongly defended without `A₂ₙ₊₂`, by the induction hypothesis.
        rw [mem_singleton_iff.1 hc]
        exact ih _ fun j hj ↦ ⟨hS j (by omega), by simp; omega⟩
  refine ⟨subset_univ _, ?_⟩
  rintro x (rfl | ⟨n, rfl⟩)
  · -- The attackers `A₂ⱼ₊₁` of `B` are attacked by the `A₂ⱼ`, which are strongly defended without
    -- `B`.
    refine ⟨Set.range fun j ↦ A (2 * j), fun _ ⟨j, hj⟩ ↦ ⟨Or.inr ⟨j, hj⟩, by simp [← hj]⟩,
      fun b hb ↦ ?_, fun c ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, b = A (2 * j + 1) := by
        simpa [nonFinitary, attacks_iff, eq_comm] using hb
      exact ⟨A (2 * j), ⟨j, rfl⟩, by simp [nonFinitary, attacks_iff]⟩
    · rw [← hn]
      exact hA n _ fun j _ ↦ ⟨Or.inr ⟨j, rfl⟩, by simp⟩
  · -- Each `A₂ₙ` is strongly defended, as shown above.
    exact hA n _ fun j _ ↦ Or.inr ⟨j, rfl⟩

open NonFinitaryArg in
/-- `{Aᵢ | i even} ∪ {B}` is the grounded extension of `nonFinitary`. Caminada (2025), Figure 2. -/
theorem nonFinitaryGrounded_isGrounded : nonFinitary.IsGrounded nonFinitaryGrounded := by
  obtain ⟨G, hG⟩ := exists_isGrounded nonFinitary
  -- The grounded extension `G` contains the strongly admissible `{Aᵢ | i even} ∪ {B}`.
  have hsub := nonFinitaryGrounded_isStronglyAdmissible.subset_of_isGrounded hG
  -- It contains no `A₂ⱼ₊₁`, because `A₂ⱼ ∈ G` attacks it and `G` is conflict-free.
  suffices G ⊆ nonFinitaryGrounded from hsub.antisymm this ▸ hG
  intro x hx
  rcases x with i | _
  · obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
    · exact Or.inr ⟨j, rfl⟩
    · have hcf := hG.isComplete.isAdmissible.isConflictFree
      exact absurd (hcf.not_attacks _ (hsub (Or.inr ⟨j, rfl⟩)) _ hx)
        (by simp [nonFinitary, attacks_iff])
  · exact Or.inl rfl

open NonFinitaryArg in
/-- No finite iterate `Γⁿ(∅)` of `nonFinitary` contains `B`: `Γⁿ(∅)` contains only arguments `A₂ⱼ`
with `j < n`, but `B` needs all of them. Caminada (2025), Figure 2. -/
theorem nonFinitary_B_notMem_iterate (n : ℕ) : B ∉ (Γ_{nonFinitary})^[n] ∅ := by
  -- `Γⁿ(∅) ⊆ {A₂ⱼ | j < n}`, by induction on `n`.
  suffices h : ∀ n, (Γ_{nonFinitary})^[n] ∅ ⊆ {x | ∃ j < n, x = A (2 * j)} from
    fun hB ↦ by simpa using h n hB
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rintro x ⟨-, hx⟩
    rcases x with i | _
    · obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
      · -- `A₂ⱼ` with `j > 0` needs `A₂ⱼ₋₂` to attack its attacker `A₂ⱼ₋₁`.
        rcases j with _ | j
        · exact ⟨0, by omega, rfl⟩
        obtain ⟨c, hc, hca⟩ := hx (A (2 * j + 1)) (by simp [nonFinitary, attacks_iff]; omega)
        obtain ⟨k, hk, rfl⟩ := ih hc
        have : k = j := by simp [nonFinitary, attacks_iff] at hca; omega
        exact ⟨j + 1, by omega, rfl⟩
      · -- `A₂ⱼ₊₁` needs an attacker of `A₂ⱼ`, but those are odd.
        obtain ⟨c, hc, hca⟩ := hx (A (2 * j)) (by simp [nonFinitary, attacks_iff])
        obtain ⟨k, -, rfl⟩ := ih hc
        simp [nonFinitary, attacks_iff] at hca
        omega
    · -- `B` needs `A₂ₙ` to attack its attacker `A₂ₙ₊₁`, but `A₂ₙ ∉ Γⁿ(∅)`.
      obtain ⟨c, hc, hca⟩ := hx (A (2 * n + 1)) (by simp [nonFinitary, attacks_iff])
      obtain ⟨k, hk, rfl⟩ := ih hc
      simp [nonFinitary, attacks_iff] at hca
      omega

end AF.Examples

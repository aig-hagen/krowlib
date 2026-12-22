/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Classes.Cycles

/-!
# Bipartite argumentation frameworks

## Main definitions

* `AF.IsBipartite F`: the arguments of `F` split into two parts with no attack inside a part.
  Dunne (2007), Definition 5.

## Main results

* `AF.IsBipartite.isOddCycleFree`: a bipartite AF has no cycle of odd length.

## Implementation notes

* Dunne (2007) defines k-partite AFs for every `k` and calls the case `k = 2` bipartite. Only the
  bipartite case is formalised; the results for larger `k` are about complexity. The partition is
  given by one part `S`; the other part consists of the remaining arguments.
* No part contains an attack, so a bipartite AF has no self-attacking argument.

## References

* P. E. Dunne, *Computational properties of argument systems satisfying graph-theoretic
  constraints*, Artificial Intelligence 171 (2007).
-/

@[expose] public section

namespace AF

variable {U : Type*} (F : AF U)

/-- `F` is bipartite: there is a partition of its arguments into two sets such that no argument
attacks an argument in its own set. Dunne (2007), Definition 5, for `k = 2`. -/
def IsBipartite : Prop := ∃ S : Set U, ∀ a b, F.Attacks a b → (a ∈ S ↔ b ∉ S)

variable {F}

/-- A bipartite AF has no cycle of odd length. -/
theorem IsBipartite.isOddCycleFree (hbip : F.IsBipartite) : F.IsOddCycleFree := by
  -- Let `f 0, …, f n` be a cycle of odd length `n + 1 = 2m + 1`, and `S` one part of the
  -- partition. Write `c a = 0` for `a ∈ S` and `c a = 1` otherwise.
  rintro ⟨n, f, hc, m, hm⟩
  obtain ⟨S, hS⟩ := hbip
  classical
  let c : U → ℕ := fun a ↦ if a ∈ S then 0 else 1
  have hcol : ∀ a, c a < 2 := fun a ↦ by simp only [c]; split_ifs <;> omega
  -- An attack goes from one part to the other, so it changes `c`.
  have hne : ∀ a b, F.Attacks a b → c a ≠ c b := fun a b hab ↦ by
    have := hS a b hab
    simp only [c]
    split_ifs <;> simp_all
  -- Along the cycle the parts alternate, so `f i` has `c (f i) = c (f 0) + i` modulo `2`.
  have halt : ∀ i : Fin (n + 1), c (f i) = (c (f 0) + i) % 2 := by
    intro i
    induction i using Fin.induction with
    | zero =>
      -- `c (f 0)` is `0` or `1`.
      have := hcol (f 0)
      simp only [Fin.val_zero, Nat.add_zero]
      omega
    | succ i ih =>
      -- `f (i + 1)` attacks `f i`, so they are in different parts.
      have h := hne _ _ (hc.attacks i.castSucc)
      rw [Fin.coeSucc_eq_succ] at h
      rw [Fin.val_castSucc] at ih
      have := hcol (f i.succ)
      have := hcol (f i.castSucc)
      rw [Fin.val_succ]
      omega
  -- But `f 0` attacks `f n`, which is in the same part as `f 0`, since `n = 2m` is even.
  have h := hne _ _ (hc.attacks (Fin.last n))
  rw [Fin.last_add_one, halt (Fin.last n), Fin.val_last] at h
  have := hcol (f 0)
  omega

end AF

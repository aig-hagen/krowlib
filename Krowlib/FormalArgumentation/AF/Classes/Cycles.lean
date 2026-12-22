/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Classes.Controversial
public import Krowlib.FormalArgumentation.AF.Classes.Finite
public import Krowlib.FormalArgumentation.AF.Classes.WellFounded
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Preorder.Finite

/-!
# Cycles: acyclic and odd-cycle-free argumentation frameworks

## Main definitions

* `AF.IsCycle F f`: the arguments `f 0, …, f n` form a (simple, directed) cycle of length `n + 1`.
* `AF.IsAcyclic F`: `F` has no cycle.
* `AF.IsOddCycleFree F`: `F` has no cycle of odd length.

## Main results

* `AF.IsWellFounded.isAcyclic`: a well-founded AF has no cycle.
* `AF.IsAcyclic.isWellFounded`: a finite acyclic AF is well-founded.
  Coste-Marquis, Devred, Marquis (2005), Proposition 2.
* `AF.IsOddCycleFree.isLimitedControversial`, `AF.IsLimitedControversial.isOddCycleFree`: a
  finite AF is odd-cycle-free if and only if it is limited controversial.
* `AF.IsOddCycleFree.isCoherent`: a finite AF without odd cycles is coherent.
  Dunne, Bench-Capon (2002), Fact 19.

## Implementation notes

* A cycle of length `n + 1` is an injective `f : Fin (n + 1) → U`; indices wrap around, since
  addition in `Fin (n + 1)` is modulo `n + 1`. Each member is attacked by the next one, as in the
  sequences of Dung (1995). A self-attacking argument is a cycle of length `1`.
* The results from the papers are about finite AFs. In the infinite AF on `ℕ` in which every `m`
  attacks every `n < m` there is no cycle, but also no stable extension.
* Dunne and Bench-Capon state Fact 19 without proof. We derive it from Dung (1995), Theorem 33(1):
  an infinite sequence of controversial arguments in a finite AF closes up to an attack path of odd
  length from an argument to itself, and such a path contains a cycle of odd length.

## References

* S. Coste-Marquis, C. Devred, P. Marquis, *Symmetric argumentation frameworks*, ECSQARU 2005.
* P. E. Dunne, T. J. M. Bench-Capon, *Coherence in finite argument systems*, Artificial
  Intelligence 141 (2002).
* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U)

/-! ### Definitions -/

/-- The distinct arguments `f 0, f 1, …, f n` form a (simple, directed) cycle of length `n + 1`:
each `f i` is attacked by `f (i + 1)`, and `f n` by `f 0`. -/
structure IsCycle {n : ℕ} (f : Fin (n + 1) → U) : Prop where
  /-- The members of the cycle are distinct. -/
  injective : Function.Injective f
  /-- Each member is attacked by the next one, where `n + 1 = 0` in `Fin (n + 1)`. -/
  attacks : ∀ i, F.Attacks (f (i + 1)) (f i)

/-- `F` is acyclic: there is no cycle in `F`. -/
def IsAcyclic : Prop := ¬∃ n, ∃ f : Fin (n + 1) → U, F.IsCycle f

/-- `F` is odd-cycle-free: it contains no (simple, directed) cycle of odd length. -/
def IsOddCycleFree : Prop := ¬∃ n, ∃ f : Fin (n + 1) → U, F.IsCycle f ∧ Odd (n + 1)

variable {F}

/-! ### Closed attack paths contain cycles -/

/-- An attack path `g 0, …, g L` of positive length `L` from an argument back to itself, in which
each `g (i + 1)` attacks `g i`, contains a cycle, and one of odd length if `L` is odd. Used for
`AF.IsAcyclic.isWellFounded` and `AF.IsOddCycleFree.isLimitedControversial`. -/
theorem exists_isCycle_of_closed {L : ℕ} {g : ℕ → U} (hL : 0 < L) (hclosed : g L = g 0)
    (hg : ∀ i < L, F.Attacks (g (i + 1)) (g i)) :
    ∃ n, ∃ f : Fin (n + 1) → U, F.IsCycle f ∧ (Odd L → Odd (n + 1)) := by
  induction L using Nat.strong_induction_on generalizing g with
  | _ L ih =>
  by_cases hinj : ∀ p < L, ∀ q < L, g p = g q → p = q
  · -- Case `g 0, …, g (L - 1)` distinct: they form a cycle of length `L`.
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    refine ⟨n, fun i ↦ g i, ⟨fun i j h ↦ Fin.ext (hinj i i.isLt j j.isLt h), fun i ↦ ?_⟩, id⟩
    show F.Attacks (g ↑(i + 1)) (g ↑i)
    rw [Fin.val_add_one]
    split_ifs with hi
    · -- The last member `g n` is attacked by `g (n + 1) = g 0`.
      rw [← hclosed, hi, Fin.val_last]
      exact hg n (by omega)
    · -- Any other member `g i` is attacked by `g (i + 1)`.
      exact hg i i.isLt
  · -- Case `g p = g q` for some `p < q < L`: split the path into the closed paths
    -- `g p, …, g q` and `g 0, …, g p, g (q + 1), …, g L`, both shorter.
    push Not at hinj
    obtain ⟨p, hp, q, hq, hpq, hne⟩ := hinj
    wlog hlt : p < q generalizing p q
    · exact this q hq p hp hpq.symm (Ne.symm hne) (by omega)
    -- The closed path `g p, …, g q` of length `q - p`.
    have h₁ := ih (q - p) (by omega) (g := fun t ↦ g (p + t)) (by omega)
      (by
        show g (p + (q - p)) = g (p + 0)
        rw [show p + (q - p) = q by omega, add_zero, hpq])
      (fun i hi ↦ by
        show F.Attacks (g (p + (i + 1))) (g (p + i))
        rw [← add_assoc]
        exact hg _ (by omega))
    -- The closed path `g 0, …, g p, g (q + 1), …, g L` of length `L - (q - p)`.
    have h₂ := ih (L - (q - p)) (by omega)
      (g := fun t ↦ if t ≤ p then g t else g (t + (q - p))) (by omega)
      (by
        simp only [show ¬L - (q - p) ≤ p by omega, Nat.zero_le, ↓reduceIte]
        rw [show L - (q - p) + (q - p) = L by omega, hclosed])
      (fun t ht ↦ by
        rcases lt_trichotomy t p with htp | htp | htp
        · -- Inside `g 0, …, g p`.
          simp only [show t + 1 ≤ p by omega, show t ≤ p by omega, ↓reduceIte]
          exact hg t (by omega)
        · -- The junction: `g (q + 1)` attacks `g q = g p`.
          simp only [show ¬t + 1 ≤ p by omega, show t ≤ p by omega, ↓reduceIte]
          rw [show t + 1 + (q - p) = q + 1 by omega, htp, hpq]
          exact hg q hq
        · -- Inside `g (q + 1), …, g L`.
          simp only [show ¬t + 1 ≤ p by omega, show ¬t ≤ p by omega, ↓reduceIte]
          rw [show t + 1 + (q - p) = t + (q - p) + 1 by omega]
          exact hg _ (by omega))
    -- If `L` is odd, one of the two lengths is odd; take that part.
    rcases Nat.even_or_odd (q - p) with hev | hodd
    · obtain ⟨n, f, hc, hpar⟩ := h₂
      refine ⟨n, f, hc, fun hL ↦ hpar ?_⟩
      rw [Nat.odd_iff] at hL ⊢
      rw [Nat.even_iff] at hev
      omega
    · obtain ⟨n, f, hc, hpar⟩ := h₁
      exact ⟨n, f, hc, fun _ ↦ hpar hodd⟩

/-- Going around a cycle `f` of length `n + 1` forever: the member at position `k` modulo `n + 1`
is attacked by the one at position `k + 1`. Used for `AF.IsWellFounded.isAcyclic` and
`AF.IsLimitedControversial.isOddCycleFree`. -/
theorem IsCycle.attacks_mod {n : ℕ} {f : Fin (n + 1) → U} (hc : F.IsCycle f) (k : ℕ) :
    F.Attacks (f ⟨(k + 1) % (n + 1), Nat.mod_lt _ n.succ_pos⟩)
      (f ⟨k % (n + 1), Nat.mod_lt _ n.succ_pos⟩) := by
  -- Position `k + 1` modulo `n + 1` is the successor of position `k` in `Fin (n + 1)`.
  have h : (⟨(k + 1) % (n + 1), Nat.mod_lt _ n.succ_pos⟩ : Fin (n + 1)) =
      ⟨k % (n + 1), Nat.mod_lt _ n.succ_pos⟩ + 1 := by
    ext
    simp [Fin.val_add, Nat.add_mod]
  rw [h]
  exact hc.attacks _

/-! ### Acyclic frameworks -/

/-- A well-founded AF has no cycle. -/
theorem IsWellFounded.isAcyclic (hwf : F.IsWellFounded) : F.IsAcyclic :=
  -- Going around a cycle `f` forever gives an infinite sequence `f 0, f 1, …, f n, f 0, …`.
  fun ⟨n, f, hc⟩ ↦ hwf ⟨fun k ↦ f ⟨k % (n + 1), Nat.mod_lt _ n.succ_pos⟩, hc.attacks_mod⟩

/-- Let `F` be a finite argumentation framework. `F` is well-founded if there is no cycle in `F`.
Coste-Marquis, Devred, Marquis (2005), Proposition 2. -/
theorem IsAcyclic.isWellFounded (hac : F.IsAcyclic) (hfin : F.IsFinite) : F.IsWellFounded := by
  -- Let `f 0, f 1, …` be an infinite sequence in which each `f (i + 1)` attacks `f i`.
  rintro ⟨f, hf⟩
  -- Its members are attacked, so they are arguments; as there are finitely many, `f i = f j` for
  -- some `i < j`.
  have hmem : ∀ i, f i ∈ F.args := fun i ↦ (F.att_subset (hf i)).2
  obtain ⟨i, j, hij, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  -- Then `f i, …, f j` is a closed attack path, which contains a cycle.
  obtain ⟨n, c, hc, -⟩ := exists_isCycle_of_closed (L := j - i) (g := fun t ↦ f (i + t))
    (by omega)
    (by
      show f (i + (j - i)) = f (i + 0)
      rw [show i + (j - i) = j by omega, add_zero, heq])
    (fun t _ ↦ by
      rw [← add_assoc]
      exact hf _)
  exact hac ⟨n, c, hc⟩

/-! ### Odd-cycle-free frameworks -/

/-- A finite AF without odd cycles is limited controversial. Used for
`AF.IsOddCycleFree.isCoherent`. -/
theorem IsOddCycleFree.isLimitedControversial (hodd : F.IsOddCycleFree) (hfin : F.IsFinite) :
    F.IsLimitedControversial := by
  -- Let `f 0, f 1, …` be a sequence in which `f (i + 1)` is controversial with respect to `f i`.
  rintro ⟨f, hf⟩
  -- Its members are attacked, so they are arguments; as there are finitely many, `f i = f j` for
  -- some `i < j`.
  have hmem : ∀ i, f i ∈ F.args := fun i ↦ by
    obtain ⟨n, g, hg0, -, hg⟩ := (hf i).1
    exact hg0 ▸ (F.att_subset (hg 0 (Nat.zero_le _))).2
  obtain ⟨i, j, hij, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  -- For each `k` there is an attack path of odd length from `f i` to `f (i + k + 1)`: an odd path
  -- to `f (i + 1)`, followed by even paths from each `f m` to `f (m + 1)`.
  have hwalk : ∀ k, ∃ L, Odd L ∧ ∃ g : ℕ → U, g 0 = f i ∧ g L = f (i + k + 1) ∧
      ∀ t < L, F.Attacks (g (t + 1)) (g t) := by
    intro k
    induction k with
    | zero =>
      -- Case `k = 0`: `f (i + 1)` indirectly attacks `f i`.
      obtain ⟨n, g, h0, hL, hg⟩ := (hf i).1
      exact ⟨2 * n + 1, ⟨n, rfl⟩, g, h0, hL, fun t ht ↦ hg t (by omega)⟩
    | succ k ih =>
      -- Case `k + 1`: append the even path from `f (i + k + 1)` to `f (i + k + 2)`, which
      -- indirectly defends it.
      obtain ⟨L, hLodd, g, h0, hL, hg⟩ := ih
      obtain ⟨n, g', h0', hL', hg'⟩ := (hf (i + k + 1)).2
      refine ⟨L + 2 * n, hLodd.add_even (even_two_mul n),
        fun t ↦ if t ≤ L then g t else g' (t - L), by simp [h0], ?_, fun t ht ↦ ?_⟩
      · -- The path ends in `g' (2n) = f (i + k + 2)`.
        rw [show i + (k + 1) + 1 = i + k + 1 + 1 by omega, ← hL']
        dsimp only
        split_ifs with hn
        · -- Case `n = 0`: the path is `g` itself, which ends in `g L = g' 0`.
          rw [show 2 * n = 0 by omega, Nat.add_zero, hL, h0']
        · -- Otherwise the end lies in `g'`.
          rw [Nat.add_sub_cancel_left]
      · by_cases htL : t < L
        · -- Inside `g`.
          simp only [show t + 1 ≤ L by omega, show t ≤ L by omega, ↓reduceIte]
          exact hg t htL
        · -- Inside `g'`; at `t = L` the two paths meet in `g L = g' 0`.
          simp only [show ¬t + 1 ≤ L by omega, ↓reduceIte]
          have hval : (if t ≤ L then g t else g' (t - L)) = g' (t - L) := by
            split_ifs with h
            · rw [show t = L by omega, Nat.sub_self, hL, h0']
            · rfl
          rw [hval, show t + 1 - L = t - L + 1 by omega]
          exact hg' _ (by omega)
  -- For `k = j - i - 1` this is an odd attack path from `f i` to `f j = f i`, so there is an odd
  -- cycle.
  obtain ⟨L, hLodd, g, h0, hL, hg⟩ := hwalk (j - i - 1)
  rw [show i + (j - i - 1) + 1 = j by omega, ← heq, ← h0] at hL
  -- An odd length is positive.
  have hLpos : 0 < L := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hLodd
  obtain ⟨n, c, hc, hpar⟩ := exists_isCycle_of_closed hLpos hL hg
  exact hodd ⟨n, c, hc, hpar hLodd⟩

/-- Every limited controversial AF is odd-cycle-free. Unlike the converse
`AF.IsOddCycleFree.isLimitedControversial`, this holds for infinite AFs too. -/
theorem IsLimitedControversial.isOddCycleFree (hlc : F.IsLimitedControversial) :
    F.IsOddCycleFree := by
  -- Let `f` be a cycle of odd length `n + 1 = 2m + 1`, and `g` go around it forever.
  rintro ⟨n, f, hc, m, hm⟩
  let g : ℕ → U := fun k ↦ f ⟨k % (n + 1), Nat.mod_lt _ n.succ_pos⟩
  have hg : ∀ k, F.Attacks (g (k + 1)) (g k) := hc.attacks_mod
  -- Each `g (i + 1)` is controversial with respect to `g i`: it attacks `g i` directly, and going
  -- once around the cycle from `g i` to `g (i + 1)` takes `n + 2 = 2(m + 1)` steps.
  refine hlc ⟨g, fun i ↦ ⟨⟨0, fun t ↦ g (i + t), rfl, rfl, fun t _ ↦ hg (i + t)⟩,
    ⟨m + 1, fun t ↦ g (i + t), rfl, ?_, fun t _ ↦ hg (i + t)⟩⟩⟩
  -- `g` repeats after `n + 1` steps.
  change g (i + 2 * (m + 1)) = g (i + 1)
  rw [show i + 2 * (m + 1) = i + 1 + (n + 1) by omega]
  simp only [g, Nat.add_mod_right]

/-- If `F` is finite and not coherent, then it contains a (simple) directed cycle of odd length.
Dunne, Bench-Capon (2002), Fact 19. -/
theorem IsOddCycleFree.isCoherent (hodd : F.IsOddCycleFree) (hfin : F.IsFinite) :
    F.IsCoherent :=
  -- A finite AF without odd cycles is limited controversial.
  (hodd.isLimitedControversial hfin).isCoherent

end AF

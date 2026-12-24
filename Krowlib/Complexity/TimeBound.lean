/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Mathlib.Data.Nat.Log

/-!
# Time bounds

Functions that bound the running time of a machine in the length of its input, independent of the
machine model.

## Main definitions

* `TimeBound.quasiLinear k n`: the time bound `n · (⌊log₂ n⌋ + 1)^k`.

## Main results

* `TimeBound.mul_add_le`: a bound `c * t m + c` with `t = O(t')` is a bound of this form for `t'`.
* `TimeBound.quasiLinear_le_pow`: quasi-linear bounds are polynomial.

## Conventions

* Time bounds `t`, `t' : ℕ → ℕ`; the length `m` or `n` of the input; constants `a`, `c`.
* `t = O(t')` is expressed by `∀ m, t m ≤ a * t' m + a` for some `a`. The additive constant matters
  only where `t' m = 0`.

## Implementation notes

* The quasi-linear bound uses `⌊log₂ n⌋ + 1`, the number of binary digits of `n ≥ 1`, so that no
  factor is 0 for `n = 1`.

## References

* C. P. Schnorr, *Satisfiability is quasilinear complete in NQL*, Journal of the ACM 25 (1978),
  136–145.
-/

@[expose] public section

namespace TimeBound

/-- If `t = O(t')` with the constant `a`, then `c * t m + c` is at most `c' * t' m + c'` for
`c' = c * a + c`. -/
theorem mul_add_le {t t' : ℕ → ℕ} {a : ℕ} (h : ∀ m, t m ≤ a * t' m + a) (c m : ℕ) :
    c * t m + c ≤ (c * a + c) * t' m + (c * a + c) :=
  calc c * t m + c
      -- Insert the bound for `t`.
      ≤ c * (a * t' m + a) + c := Nat.add_le_add_right (Nat.mul_le_mul_left c (h m)) c
      -- Expand the products, and add `c * t' m`.
    _ ≤ (c * a + c) * t' m + (c * a + c) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      omega

/-- The quasi-linear time bound `n · (⌊log₂ n⌋ + 1)^k`. Schnorr (1978), Section 2.

Deviation: Schnorr's bound is `n (log n)^k + k`. The additive constant is part of the complexity
classes here, and for `n ≥ 2` the factor `⌊log₂ n⌋ + 1` lies between `log₂ n` and `2 log₂ n`. -/
def quasiLinear (k n : ℕ) : ℕ := n * (Nat.log 2 n + 1) ^ k

/-- A quasi-linear bound is at least linear. -/
theorem le_quasiLinear (k n : ℕ) : n ≤ quasiLinear k n :=
  -- The second factor is positive.
  Nat.le_mul_of_pos_right n (Nat.pow_pos (Nat.succ_pos _))

/-- The bounds grow with the exponent. -/
theorem quasiLinear_mono_left {k k' : ℕ} (h : k ≤ k') (n : ℕ) :
    quasiLinear k n ≤ quasiLinear k' n :=
  -- The base of the power is at least 1.
  Nat.mul_le_mul_left n (Nat.pow_le_pow_right (Nat.succ_pos _) h)

/-- The bounds are monotone in the length of the input. -/
theorem quasiLinear_mono_right (k : ℕ) : Monotone (quasiLinear k) :=
  -- Both factors are monotone.
  fun _ _ h ↦ Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) k)

/-- Quasi-linear bounds are polynomial: `n · (⌊log₂ n⌋ + 1)^k ≤ n^(k + 1)`. -/
theorem quasiLinear_le_pow (k n : ℕ) : quasiLinear k n ≤ n ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- For `n = 0` both sides are 0.
    simp [quasiLinear]
  · -- For `n ≥ 1` the number of binary digits of `n` is at most `n`.
    rw [quasiLinear, Nat.pow_succ']
    exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.log_lt_self 2 hn.ne') k)

end TimeBound

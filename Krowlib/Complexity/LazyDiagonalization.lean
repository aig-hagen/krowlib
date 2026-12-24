/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Order.Lattice.Nat

/-!
# Lazy diagonalization

The combinatorial core of the nondeterministic time hierarchy theorem, with no machine in it.

A nondeterministic machine cannot simply negate the answer of another nondeterministic machine
within the same time. Lazy (or delayed) diagonalization avoids this: on most inputs the diagonal
language copies the answer of the simulated machine *on the next input*, and only at the end of a
long interval of inputs it negates the answer at the start of the interval. If the simulated
machine decided the diagonal language itself, its answers would be constant along the interval,
in contradiction to the negation at the end. This is the argument in the proof of the
nondeterministic time hierarchy theorem in Arora and Barak (2009), Theorem 3.2; it is due to
Žák (1983).

## Main results

* `LazyDiagonalization.ne_of_chain`: the argument on one interval.
* `LazyDiagonalization.notMem_of_simulates`: a language that copies and negates every language of
  a class in this way is not in the class.

## References

* S. Žák, *A Turing machine time hierarchy*, Theoretical Computer Science 26 (1983), 327–333.
* S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Theorem 3.2.
-/

@[expose] public section

namespace LazyDiagonalization

variable {α : Type*}

/-- **Lazy diagonalization on one interval.** If `D` copies `L` from the next input along the chain
`x s, x (s + 1), …, x E`, and at the end of the chain negates `L` at its start, then `D ≠ L`.
Arora and Barak (2009), proof of Theorem 3.2, last part. -/
theorem ne_of_chain {D L : Set α} (x : ℕ → α) {s E : ℕ} (hsE : s ≤ E)
    (hcopy : ∀ n, s ≤ n → n < E → (x n ∈ D ↔ x (n + 1) ∈ L)) (hneg : x E ∈ D ↔ x s ∉ L) :
    D ≠ L := by
  -- Suppose that `D` and `L` are equal.
  rintro rfl
  -- Then membership in `D` is constant along the chain.
  have hconst : ∀ n, s ≤ n → n ≤ E → (x s ∈ D ↔ x n ∈ D) := by
    intro n hn
    -- Induct on `n`, starting at `s`.
    induction n, hn using Nat.le_induction with
    | base => exact fun _ ↦ Iff.rfl
    -- The next input has the same answer, since `D` copies it.
    | succ n hn ih => exact fun hle ↦ (ih (by omega)).trans (hcopy n hn (by omega))
  -- But the answer at the end is the negation of the answer at the start.
  exact iff_not_self ((hconst E hsE le_rfl).trans hneg)

/-- **Lazy diagonalization.** Let `x p n` be the `n`-th input that carries the code `p`, and let
`e 0 < e 1 < …` be the ends of the intervals. Suppose that every language `L` of the class `C` has
a code `p` such that, from some `n₀` on, `D` copies `L` from the next input inside the intervals,
and at the end of each interval negates `L` at the start of the interval. Then `D` is not
in `C`.

In the hierarchy theorem, `C` is the smaller time class and `p` the code of a machine for `L`.
Arora and Barak (2009), proof of Theorem 3.2.

Deviation: there the inputs are the words `1ⁿ`, and the `i`-th interval is used for the `i`-th
machine. Here an input carries the code `p`, so that every interval is used for every machine. -/
theorem notMem_of_simulates {C : Set (Set α)} {D : Set α} (x : ℕ → ℕ → α) (e : ℕ → ℕ)
    (he : StrictMono e)
    (hsim : ∀ L ∈ C, ∃ p n₀,
      (∀ n, n₀ ≤ n → (∀ i, n ≠ e i) → (x p n ∈ D ↔ x p (n + 1) ∈ L)) ∧
      (∀ i, n₀ ≤ e i → (x p (e (i + 1)) ∈ D ↔ x p (e i + 1) ∉ L))) :
    D ∉ C := by
  intro hD
  -- Take the code `p` and the threshold `n₀` for `D` itself.
  obtain ⟨p, n₀, hcopy, hneg⟩ := hsim D hD
  -- The interval between `e n₀` and `e (n₀ + 1)` lies behind the threshold.
  have hn₀ : n₀ ≤ e n₀ := he.le_apply
  have hlt : e n₀ < e (n₀ + 1) := he (Nat.lt_succ_self n₀)
  -- Apply the argument to this interval.
  refine ne_of_chain (D := D) (L := D) (x p) (s := e n₀ + 1) (E := e (n₀ + 1)) hlt
    (fun n hn hnE ↦ hcopy n (by omega) fun i hi ↦ ?_) (hneg n₀ hn₀) rfl
  -- No input strictly between two consecutive ends is an end.
  have h₁ : n₀ < i := he.lt_iff_lt.1 (by omega)
  have h₂ : i < n₀ + 1 := he.lt_iff_lt.1 (by omega)
  omega

end LazyDiagonalization

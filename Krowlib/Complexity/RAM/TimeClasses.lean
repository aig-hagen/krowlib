/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Complexity.RAM.Basic
public import Krowlib.Complexity.TimeBound
public import Mathlib.Computability.Language

/-!
# Nondeterministic time on random access machines

The languages over the alphabet `Bool` that a nondeterministic RAM accepts within a time bound.

## Main definitions

* `RAM.Config.ofWord R w`: the initial configuration for a word `w` of bits.
* `RAM.valueBound t c m`: the bound on the values of a machine with time bound `c * t m + c`.
* `RAM.AcceptsInTime P A T B`: the program accepts the language `A` within the bounds `T`, `B`.
* `RAM.NTIME t`: the languages accepted by a RAM in time `O(t)` with values `O(t(m) + m)`.

## Main results

* `RAM.bounded_of_steps_ofWord`: in the runs that `NTIME` considers, all values and addresses stay
  below the value bound.
* `RAM.NTIME_mono`: the class depends only on the order of growth of the time bound.

## Implementation notes

* **Values.** Under uniform cost, a step on large numbers costs as much as a step on small ones.
  So the class restricts all values to `O(t(m) + m)`, which is enough to address the input and all
  cells that can be used in time `t`. Grandjean and Olive (2004), Section 1.2, condition (ii),
  restrict the values to `O(t)`.
* **Which runs are bounded.** The bounds are on one accepting run of each accepted word, as in
  `TM.NTIMEAccepting`. A word that is not accepted must not have an accepting run beyond the bounds
  either. If such runs were only cut off, a larger bound could change the accepted language, and
  `NTIME_mono` would not be evident.

## References

* E. Grandjean, F. Olive, *Graph properties checkable in linear time in the number of vertices*,
  Journal of Computer and System Sciences 68 (2004), 546–597.
-/

@[expose] public section

namespace RAM

variable {R : ℕ} {P : Program R} {t t' : ℕ → ℕ}

/-- The initial configuration for a word `w` of bits: register 0 holds the length of `w`, and cell
`a` holds 1 if bit `a` of `w` is `true`, and 0 otherwise. -/
def Config.ofWord (R : ℕ) (w : List Bool) : Config R := Config.init R (w.map Bool.toNat)

/-- The bound on the values for inputs of length `m` and time bound `c * t m + c`. It is above the
time bound, above `m`, and above the bits 0 and 1. -/
def valueBound (t : ℕ → ℕ) (c m : ℕ) : ℕ := c * t m + c + m + 2

/-- The program accepts `A` in time `T` with values below `B`: every word `w` of `A` has an
accepting run of at most `T |w|` steps with values below `B |w|`, and no other word has an accepting
run, whatever its length and its values are. -/
def AcceptsInTime (P : Program R) (A : Language Bool) (T B : ℕ → ℕ) : Prop :=
  ∀ w : List Bool, (w ∈ A → Accepts P (Config.ofWord R w) (T w.length) (B w.length)) ∧
    ∀ T' B', Accepts P (Config.ofWord R w) T' B' → w ∈ A

/-- The languages accepted by a nondeterministic RAM in time `O(t)` with values `O(t(m) + m)`, where
`m` is the length of the word. Compare the classes `NTIME(T(n))` in Grandjean and Olive (2004),
Section 1.2.

Deviation: there the inputs are structures with `n` elements, the machine has no addition, and the
bounds hold for every computation. Here the inputs are words, and the bounds hold for one accepting
run of each accepted word. -/
def NTIME (t : ℕ → ℕ) : Set (Language Bool) :=
  {A | ∃ (R : ℕ) (P : Program R) (c : ℕ),
    AcceptsInTime P A (fun m ↦ c * t m + c) (valueBound t c)}

/-- The bounds can be increased. -/
theorem AcceptsInTime.mono {A : Language Bool} {T T' B B' : ℕ → ℕ} (h : AcceptsInTime P A T B)
    (hT : ∀ m, T m ≤ T' m) (hB : ∀ m, B m ≤ B' m) : AcceptsInTime P A T' B' :=
  -- The same runs accept; the second condition does not mention the bounds.
  fun w ↦ ⟨fun hw ↦ ((h w).1 hw).mono (hT _) (hB _), (h w).2⟩

/-- `NTIME(t) ⊆ NTIME(t')` if `t` is `O(t')`. -/
theorem NTIME_mono {a : ℕ} (h : ∀ m, t m ≤ a * t' m + a) : NTIME t ⊆ NTIME t' :=
  -- The same program, with a larger constant for both bounds.
  fun _ ⟨R, P, c, hc⟩ ↦ ⟨R, P, c * a + c, hc.mono (TimeBound.mul_add_le h c) fun m ↦
    Nat.add_le_add_right (Nat.add_le_add_right (TimeBound.mul_add_le h c m) m) 2⟩

/-- The initial configuration is below the value bound. -/
theorem Config.bounded_ofWord (t : ℕ → ℕ) (c : ℕ) (w : List Bool) :
    (Config.ofWord R w).Bounded (valueBound t c w.length) := by
  refine Config.bounded_init ?_ fun x hx ↦ ?_
  · -- The length of the word is below the bound.
    simp only [List.length_map, valueBound]
    omega
  · -- A bit is 0 or 1, and the bound is at least 2.
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    have := Bool.toNat_le b
    simp only [valueBound]
    omega

/-- In the runs that `NTIME` considers, all registers and cells stay below the value bound. -/
theorem bounded_of_steps_ofWord {T c : ℕ} {w : List Bool} {d : Config R}
    (h : Steps P (valueBound t c w.length) T (Config.ofWord R w) d) :
    d.Bounded (valueBound t c w.length) :=
  -- The initial configuration is bounded, and runs preserve this.
  h.bounded (Config.bounded_ofWord t c w)

end RAM

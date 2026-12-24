/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Krowlib.Complexity.TimeBound
public import Krowlib.Complexity.TM.Basic
public import Mathlib.Computability.Language

/-!
# Time complexity classes

Deterministic and nondeterministic time on multitape Turing machines, and the classes P and NP.
Arora and Barak (2009), Sections 1.6 and 2.1.

## Main definitions

* `TM.DecidesInTime ntm bit A T`: the machine decides the language `A`, and all its computation
  paths halt within `T m` steps on words of length `m`.
* `TM.DTIME t`, `TM.NTIME t`: the languages decided in time `O(t)` by a deterministic and by a
  nondeterministic machine.
* `TM.P`, `TM.NP`: polynomial time.
* `TM.AcceptsInTime`, `TM.NTIMEAccepting t`: the variant of `NTIME` that bounds only a shortest
  accepting path, and only on accepted words.

## Main results

* `TM.DTIME_mono`, `TM.NTIME_mono`: the classes depend only on the order of growth of the bound.
* `TM.DTIME_subset_NTIME`, `TM.P_subset_NP`.
* `TM.NTIME_subset_NTIMEAccepting`.
* `TM.mem_DTIME_of_decidable`: languages that are decidable in the sense of CSLib within time
  `O(t)`, by a machine with binary alphabet, are in `DTIME t`.

## Conventions

* Languages `A` over the alphabet `Bool`; words `w`; time bounds `t`, `T : ℕ → ℕ` in the length `m`
  of the word.

## Implementation notes

* **Finiteness.** CSLib's machines may have infinitely many symbols and states, and such machines
  decide every language. So the classes require both to be finite.
* **Alphabet.** A machine may use any finite alphabet. The bits of the word are embedded by an
  injection `bit`, and `bit true` is the accepting output. This is the usual convention that the
  input alphabet is a part of the tape alphabet.
* **`O(t)`.** The bound is `c * t m + c` for some `c`. The additive constant matters only where
  `t m = 0`.
* **Which paths are bounded.** `NTIME` bounds all computation paths, as in Arora and Barak (2009),
  Section 2.1.2. Schnorr (1978), Section 2, bounds only a shortest accepting path on accepted words
  (`NTIMEAccepting`). For time-constructible `t` both give the same class, since a machine can count
  its steps; this is not formalized here.

## References

* S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Sections 1.6 and 2.1.
* C. P. Schnorr, *Satisfiability is quasilinear complete in NQL*, Journal of the ACM 25 (1978),
  136–145.
-/

@[expose] public section

open Turing

namespace TM

variable {k : ℕ} {Symbol State : Type*} {ntm : MultiTapeNTM k Symbol State} {bit : Bool ↪ Symbol}
  {A : Language Bool} {T T' t t' : ℕ → ℕ}

/-! ### Deciding a language within a time bound -/

/-- The machine decides `A` in time `T`: on every word `w`, all computation paths halt within
`T |w|` steps, and some path accepts iff `w ∈ A`. The bits of `w` are embedded into the alphabet of
the machine by `bit`. Arora and Barak (2009), Section 2.1.2. -/
def DecidesInTime (ntm : MultiTapeNTM k Symbol State) (bit : Bool ↪ Symbol) (A : Language Bool)
    (T : ℕ → ℕ) : Prop :=
  ∀ w : List Bool, ntm.RunsInTime (w.map bit) (T w.length) ∧
    (w ∈ A ↔ Accepts ntm (w.map bit) (bit true))

/-- The machine accepts `A` in time `T`: it accepts exactly the words `w` of `A`, and these by some
computation path of at most `T |w|` steps. Schnorr (1978), Section 2.

Deviation: Schnorr's machines accept by halting, see `Krowlib/Complexity/TM/Halting.lean`. -/
def AcceptsInTime (ntm : MultiTapeNTM k Symbol State) (bit : Bool ↪ Symbol) (A : Language Bool)
    (T : ℕ → ℕ) : Prop :=
  ∀ w : List Bool, (w ∈ A ↔ Accepts ntm (w.map bit) (bit true)) ∧
    (w ∈ A → AcceptsWithin ntm (w.map bit) (bit true) (T w.length))

/-- The time bound can be increased. -/
theorem DecidesInTime.mono (h : DecidesInTime ntm bit A T) (hT : ∀ m, T m ≤ T' m) :
    DecidesInTime ntm bit A T' :=
  -- The machine is the same, and its time bound gets weaker.
  fun w ↦ ⟨(h w).1.mono (hT _), (h w).2⟩

/-- The time bound can be increased. -/
theorem AcceptsInTime.mono (h : AcceptsInTime ntm bit A T) (hT : ∀ m, T m ≤ T' m) :
    AcceptsInTime ntm bit A T' :=
  -- The machine is the same, and its time bound gets weaker.
  fun w ↦ ⟨(h w).1, fun hw ↦ ((h w).2 hw).mono (hT _)⟩

/-- If all paths halt in time, then in particular an accepting one does. -/
theorem DecidesInTime.acceptsInTime (h : DecidesInTime ntm bit A T) :
    AcceptsInTime ntm bit A T :=
  -- Clocked acceptance gives an accepting path of exactly `T |w|` steps.
  fun w ↦ ⟨(h w).2, fun hw ↦
    acceptsWithin_iff_acceptsIn.2 ((accepts_iff_acceptsIn (h w).1).1 ((h w).2.1 hw))⟩

/-! ### The classes -/

/-- `DTIME(t)`: the languages decided by a deterministic multitape Turing machine in time `O(t)`.
Arora and Barak (2009), Definition 1.12.

Deviation: the bound is `c * t m + c` instead of `c * t m`. -/
def DTIME (t : ℕ → ℕ) : Set (Language Bool) :=
  {A | ∃ (k : ℕ) (Symbol State : Type) (_ : Finite Symbol) (_ : Finite State)
    (tm : MultiTapeTM k Symbol State) (bit : Bool ↪ Symbol) (c : ℕ),
    DecidesInTime tm.toMultiTapeNTM bit A fun m ↦ c * t m + c}

/-- `NTIME(t)`: the languages decided by a nondeterministic multitape Turing machine in time
`O(t)`. Arora and Barak (2009), Definition 2.5.

Deviation: the bound is `c * t m + c` instead of `c * t m`, and the machine has a transition
relation instead of two transition functions. -/
def NTIME (t : ℕ → ℕ) : Set (Language Bool) :=
  {A | ∃ (k : ℕ) (Symbol State : Type) (_ : Finite Symbol) (_ : Finite State)
    (ntm : MultiTapeNTM k Symbol State) (bit : Bool ↪ Symbol) (c : ℕ),
    DecidesInTime ntm bit A fun m ↦ c * t m + c}

/-- The variant of `NTIME(t)` with a time bound on a shortest accepting path only. Schnorr (1978),
Section 2.

Deviation: Schnorr has this condition only for quasi-linear bounds, in the definition of NQL. -/
def NTIMEAccepting (t : ℕ → ℕ) : Set (Language Bool) :=
  {A | ∃ (k : ℕ) (Symbol State : Type) (_ : Finite Symbol) (_ : Finite State)
    (ntm : MultiTapeNTM k Symbol State) (bit : Bool ↪ Symbol) (c : ℕ),
    AcceptsInTime ntm bit A fun m ↦ c * t m + c}

/-- P: deterministic polynomial time. Arora and Barak (2009), Definition 1.13.

Deviation: the exponent 0 is allowed; it adds no languages, since constant time is linear time. -/
def P : Set (Language Bool) := ⋃ k : ℕ, DTIME fun m ↦ m ^ k

/-- NP: nondeterministic polynomial time. Arora and Barak (2009), Theorem 2.6.

Deviation: Arora and Barak define NP by certificates (Definition 2.1), and prove in Theorem 2.6 that
it is this class. As for `P`, the exponent 0 is allowed. -/
def NP : Set (Language Bool) := ⋃ k : ℕ, NTIME fun m ↦ m ^ k

/-! ### Inclusions -/

/-- `DTIME(t) ⊆ DTIME(t')` if `t` is `O(t')`. -/
theorem DTIME_mono {a : ℕ} (h : ∀ m, t m ≤ a * t' m + a) : DTIME t ⊆ DTIME t' :=
  -- The same machine, with a larger constant.
  fun _ ⟨k, Symbol, State, hSym, hSt, tm, bit, c, hc⟩ ↦
    ⟨k, Symbol, State, hSym, hSt, tm, bit, c * a + c, hc.mono (TimeBound.mul_add_le h c)⟩

/-- `NTIME(t) ⊆ NTIME(t')` if `t` is `O(t')`. -/
theorem NTIME_mono {a : ℕ} (h : ∀ m, t m ≤ a * t' m + a) : NTIME t ⊆ NTIME t' :=
  -- The same machine, with a larger constant.
  fun _ ⟨k, Symbol, State, hSym, hSt, ntm, bit, c, hc⟩ ↦
    ⟨k, Symbol, State, hSym, hSt, ntm, bit, c * a + c, hc.mono (TimeBound.mul_add_le h c)⟩

/-- `NTIMEAccepting(t) ⊆ NTIMEAccepting(t')` if `t` is `O(t')`. -/
theorem NTIMEAccepting_mono {a : ℕ} (h : ∀ m, t m ≤ a * t' m + a) :
    NTIMEAccepting t ⊆ NTIMEAccepting t' :=
  -- The same machine, with a larger constant.
  fun _ ⟨k, Symbol, State, hSym, hSt, ntm, bit, c, hc⟩ ↦
    ⟨k, Symbol, State, hSym, hSt, ntm, bit, c * a + c, hc.mono (TimeBound.mul_add_le h c)⟩

/-- Deterministic machines are nondeterministic machines, so `DTIME(t) ⊆ NTIME(t)`. -/
theorem DTIME_subset_NTIME (t : ℕ → ℕ) : DTIME t ⊆ NTIME t :=
  -- The same machine, without the information that it is deterministic.
  fun _ ⟨k, Symbol, State, hSym, hSt, tm, bit, c, hc⟩ ↦
    ⟨k, Symbol, State, hSym, hSt, tm.toMultiTapeNTM, bit, c, hc⟩

/-- A bound on all computation paths is a bound on a shortest accepting one. -/
theorem NTIME_subset_NTIMEAccepting (t : ℕ → ℕ) : NTIME t ⊆ NTIMEAccepting t :=
  -- The same machine with the same constant.
  fun _ ⟨k, Symbol, State, hSym, hSt, ntm, bit, c, hc⟩ ↦
    ⟨k, Symbol, State, hSym, hSt, ntm, bit, c, hc.acceptsInTime⟩

/-- **P ⊆ NP.** Arora and Barak (2009), Section 2.1.1. -/
theorem P_subset_NP : P ⊆ NP :=
  -- This holds for each exponent.
  Set.iUnion_mono fun k ↦ DTIME_subset_NTIME fun m ↦ m ^ k

/-- A deterministic time class with a polynomial bound is contained in P. -/
theorem DTIME_subset_P {a k : ℕ} (h : ∀ m, t m ≤ a * m ^ k + a) : DTIME t ⊆ P :=
  -- It is contained in the class for the exponent `k`.
  (DTIME_mono h).trans (Set.subset_iUnion (fun k : ℕ ↦ DTIME fun m ↦ m ^ k) k)

/-- A nondeterministic time class with a polynomial bound is contained in NP. -/
theorem NTIME_subset_NP {a k : ℕ} (h : ∀ m, t m ≤ a * m ^ k + a) : NTIME t ⊆ NP :=
  -- It is contained in the class for the exponent `k`.
  (NTIME_mono h).trans (Set.subset_iUnion (fun k : ℕ ↦ NTIME fun m ↦ m ^ k) k)

/-! ### Decidability in the sense of CSLib -/

/-- A deterministic machine that computes some output accepts iff the output is `yes`. -/
theorem accepts_iff_of_computes {tm : MultiTapeTM k Symbol State} {input output : List Symbol}
    {yes : Symbol} (h : tm.Computes input output) :
    Accepts tm.toMultiTapeNTM input yes ↔ output = [yes] := by
  -- The machine halts after `u` steps with the output.
  obtain ⟨u, hhalt, hout⟩ := h
  constructor
  · -- An accepting path ends in the same configuration, because the machine is deterministic.
    rintro ⟨p, hp, hyes⟩
    rw [MultiTapeTM.computationPath_last_eq_runFrom] at hp hyes
    rw [← hout, ← hyes]
    -- Compare both configurations with the one after the larger number of steps.
    rcases le_total u p.time with hle | hle
    · rw [tm.runFrom_eq_of_halt _ hle hhalt]
    · rw [tm.runFrom_eq_of_halt _ hle hp]
  · -- The path of the first `u` steps accepts.
    rintro rfl
    exact ⟨MultiTapeNTM.ComputationPath.ofDeterministic tm input u, hhalt, hout⟩

/-- A language that is decidable in the sense of CSLib, by a machine with binary alphabet and
within time `O(t)`, is in `DTIME(t)`. The space bound `s` does not matter. -/
theorem mem_DTIME_of_decidable {c : ℕ} {s : List Bool → ℕ}
    (h : MultiTapeTM.DecidableInTimeAndSpace (A : Set (List Bool)) (Function.Embedding.refl _)
      (fun w ↦ c * t w.length + c) s) : A ∈ DTIME t := by
  classical
  -- CSLib's machine computes the indicator function of `A`; it uses the bits as its alphabet.
  obtain ⟨k, State, hSt, tm, htm⟩ := h
  refine ⟨k, Bool, State, inferInstance, hSt, tm, Function.Embedding.refl _, c, fun w ↦ ?_⟩
  obtain ⟨hcomp, htime, -⟩ := htm w
  -- The embedding of the bits is the identity.
  have hw : w.map (Function.Embedding.refl Bool) = w := List.map_id w
  rw [hw]
  refine ⟨htime, ?_⟩
  -- The machine accepts iff the indicator function has the value `true`.
  refine ((accepts_iff_of_computes (yes := true) hcomp).trans ?_).symm
  change [MultiTapeTM.indicator (A : Set (List Bool)) w] = [true] ↔ w ∈ (A : Set (List Bool))
  simp only [MultiTapeTM.indicator]
  split_ifs with hA
  -- For a word of `A`, both sides are true.
  · exact iff_of_true rfl hA
  -- For any other word, both sides are false.
  · exact iff_of_false (by simp) hA

end TM

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic

/-!
# Acceptance by Turing machines

krowlib uses CSLib's nondeterministic multitape Turing machines (`Turing.MultiTapeNTM`) and does
not define its own. CSLib has a single halting state and tells the ways to halt apart by the
output. This file defines acceptance on top of it: an input is accepted iff some computation path
halts with a given output `yes`. Arora and Barak (2009), Section 2.1.2.

## CSLib's definitions used in krowlib

* `Turing.MultiTapeNTM k Symbol State`: a machine with a read-only input tape, `k` work tapes and
  a write-only output tape, given by an initial state and a transition relation.
* `Turing.MultiTapeTM k Symbol State`: a deterministic machine, i.e. exactly one transition is
  possible in every situation. It coerces to `MultiTapeNTM`.
* `ntm.ComputationPath input`: the finite computation paths from the initial configuration.
* `ntm.RunsInTime input t`: every computation path of at least `t` steps ends halted.

## Main definitions

* `TM.Accepts`, `TM.AcceptsIn`, `TM.AcceptsWithin`: acceptance, by a path of any length, of exactly
  `t` steps, and of at most `t` steps.

## Main results

* `TM.acceptsWithin_iff_acceptsIn`: an accepting path can be prolonged to any larger length.
* `TM.accepts_iff_acceptsIn`: if all paths halt within `t` steps, acceptance is acceptance by a
  path of exactly `t` steps.

## Conventions

* Machines `ntm` (nondeterministic) and `tm` (deterministic); numbers of work tapes `k`; inputs
  `input`; the accepting output `yes`; numbers of steps `t`; computation paths `p`, `q`.

## References

* S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Section 2.1.2.
-/

@[expose] public section

open Turing

namespace TM

variable {k : ℕ} {Symbol State : Type*} {ntm : MultiTapeNTM k Symbol State}
  {input : List Symbol} {yes : Symbol} {t t' : ℕ}

/-! ### Definitions -/

/-- The machine accepts `input`: some computation path ends halted with the output `yes`.
Arora and Barak (2009), Section 2.1.2.

Deviation: Arora and Barak have an accepting state instead of the output `yes`. -/
def Accepts (ntm : MultiTapeNTM k Symbol State) (input : List Symbol) (yes : Symbol) : Prop :=
  ∃ p : ntm.ComputationPath input, p.last.Halted ∧ p.last.output = [yes]

/-- The machine accepts `input` by a computation path of exactly `t` steps. -/
def AcceptsIn (ntm : MultiTapeNTM k Symbol State) (input : List Symbol) (yes : Symbol) (t : ℕ) :
    Prop :=
  ∃ p : ntm.ComputationPath input, p.length = t ∧ p.last.Halted ∧ p.last.output = [yes]

/-- The machine accepts `input` by a computation path of at most `t` steps. -/
def AcceptsWithin (ntm : MultiTapeNTM k Symbol State) (input : List Symbol) (yes : Symbol)
    (t : ℕ) : Prop :=
  ∃ p : ntm.ComputationPath input, p.length ≤ t ∧ p.last.Halted ∧ p.last.output = [yes]

/-! ### Relations between the notions -/

/-- Acceptance is acceptance by a path of some length. -/
theorem accepts_iff : Accepts ntm input yes ↔ ∃ t, AcceptsIn ntm input yes t :=
  -- Take the length of the path.
  ⟨fun ⟨p, h⟩ ↦ ⟨p.length, p, rfl, h⟩, fun ⟨_, p, _, h⟩ ↦ ⟨p, h⟩⟩

/-- Acceptance within `t` steps is acceptance by a path of some length up to `t`. -/
theorem acceptsWithin_iff_exists :
    AcceptsWithin ntm input yes t ↔ ∃ n ≤ t, AcceptsIn ntm input yes n :=
  -- Take the length of the path.
  ⟨fun ⟨p, hl, h⟩ ↦ ⟨p.length, hl, p, rfl, h⟩, fun ⟨_, hn, p, hl, h⟩ ↦ ⟨p, hl ▸ hn, h⟩⟩

/-- Acceptance within a time bound is acceptance. -/
theorem AcceptsWithin.accepts (h : AcceptsWithin ntm input yes t) : Accepts ntm input yes :=
  -- The same path accepts.
  let ⟨p, _, hp⟩ := h
  ⟨p, hp⟩

/-- The time bound can be increased. -/
theorem AcceptsWithin.mono (h : AcceptsWithin ntm input yes t) (ht : t ≤ t') :
    AcceptsWithin ntm input yes t' :=
  -- The same path accepts.
  let ⟨p, hl, hp⟩ := h
  ⟨p, hl.trans ht, hp⟩

/-- A path that ends halted can be prolonged by any number `m` of steps without changing its first
and last configuration, because a halted configuration steps to itself. -/
theorem exists_runPath_length_add (p : ntm.RunPath input) (h : p.last.Halted) (m : ℕ) :
    ∃ q : ntm.RunPath input, q.length = p.length + m ∧ q.head = p.head ∧ q.last = p.last := by
  -- Induct on the number of additional steps.
  induction m with
  | zero => exact ⟨p, rfl, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨q, hlen, hhead, hlast⟩ := ih
    -- Add one step from the last configuration to itself.
    have hstep : ntm.Step q.last q.last := (MultiTapeNTM.step_of_halt (hlast ▸ h)).mpr rfl
    refine ⟨q.snoc q.last hstep, ?_, ?_, ?_⟩
    -- The length grows by one.
    · simp [hlen, Nat.add_assoc]
    -- The first configuration is unchanged.
    · simpa using hhead
    -- So is the last one.
    · simpa using hlast

/-- **Acceptance within `t` steps is acceptance by a path of exactly `t` steps.** -/
theorem acceptsWithin_iff_acceptsIn :
    AcceptsWithin ntm input yes t ↔ AcceptsIn ntm input yes t := by
  constructor
  · -- Prolong the path to length `t`.
    rintro ⟨p, hle, hhalt, hout⟩
    obtain ⟨q, hlen, hhead, hlast⟩ :=
      exists_runPath_length_add p.toRunPath hhalt (t - p.length)
    refine ⟨⟨q, hhead.trans p.head_eq⟩, ?_, ?_, ?_⟩
    -- Its length is `t`.
    · rw [hlen]
      omega
    -- It ends in the same configuration, so it is accepting.
    · exact hlast ▸ hhalt
    · exact hlast ▸ hout
  · -- A path of exactly `t` steps is one of at most `t` steps.
    rintro ⟨p, hlen, hp⟩
    exact ⟨p, hlen.le, hp⟩

/-- **Clocked acceptance.** If all computation paths halt within `t` steps, the machine accepts iff
it accepts by a path of exactly `t` steps. -/
theorem accepts_iff_acceptsIn (h : ntm.RunsInTime input t) :
    Accepts ntm input yes ↔ AcceptsIn ntm input yes t := by
  -- One direction is clear; for the other one, take an accepting path `p`.
  refine ⟨?_, fun h ↦ (acceptsWithin_iff_acceptsIn.2 h).accepts⟩
  rintro ⟨p, hhalt, hout⟩
  by_cases hle : p.length ≤ t
  · -- A path of at most `t` steps can be prolonged.
    exact acceptsWithin_iff_acceptsIn.1 ⟨p, hle, hhalt, hout⟩
  · -- A longer path is cut after `t` steps.
    have ht : t < p.length + 1 := by omega
    let q : ntm.ComputationPath input :=
      ⟨p.toRunPath.take ⟨t, ht⟩, by rw [RelSeries.head_take]; exact p.head_eq⟩
    have hq : q.last = p.toRunPath ⟨t, ht⟩ := RelSeries.last_take _ _
    -- By the time bound it has halted there.
    have hqhalt : q.last.Halted := h q (le_of_eq rfl)
    -- So the configuration does not change any more, and is the last one of `p`.
    have hlast : p.last = p.toRunPath ⟨t, ht⟩ :=
      MultiTapeNTM.RunPath.last_eq_of_halted p.toRunPath ⟨t, ht⟩ (hq ▸ hqhalt)
    refine ⟨q, rfl, hqhalt, ?_⟩
    rw [hq, ← hlast]
    exact hout

end TM

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Complexity.TM.Halting
public import Krowlib.Complexity.TM.QuasiLinear

/-! # Tests for time classes on Turing machines

* A deterministic machine that decides whether a word starts with `true`, in one step. So this
  language is in all classes, and they are not trivial.
* A nondeterministic machine with an accepting and a rejecting path: one accepting path suffices.
-/

@[expose] public section

open Turing

namespace TM.Examples

/-! ## A deterministic machine -/

/-- The machine without work tapes that writes `true` if the first symbol is `true`, and `false`
otherwise, and halts. -/
def headMachine : MultiTapeTM 0 Bool Unit :=
  .ofTr () fun _ i _ ↦ ⟨0, fun j ↦ j.elim0, some (i == some true), none⟩

/-- The words that start with `true`. -/
def headTrue : Language Bool := {w | w.head? = some true}

/-- At the start, the input head reads the first symbol. -/
theorem inputSymbol_init (w : List Bool) :
    (Cfg.init (k := 0) () w).inputSymbol = w.head? := by
  -- The empty word has no first symbol; otherwise the head is on position 1.
  rcases w with _ | ⟨b, w⟩ <;> simp [Cfg.inputSymbol]

/-- After one step the machine has halted with the answer as output. -/
theorem headMachine_runFrom (w : List Bool) :
    (headMachine.runFrom (headMachine.initCfg w) 1).Halted ∧
      (headMachine.runFrom (headMachine.initCfg w) 1).output = [w.head? == some true] := by
  -- Unfold the single step.
  have h : headMachine.runFrom (headMachine.initCfg w) 1 =
      (headMachine.tr () (headMachine.initCfg w).inputSymbol
        (headMachine.initCfg w).workTapeSymbols).apply (headMachine.initCfg w) :=
    MultiTapeTM.step_of_state rfl
  -- The action halts and writes the answer.
  have hsym : (headMachine.initCfg w).inputSymbol = w.head? := inputSymbol_init w
  rw [h, hsym]
  constructor
  · simp [headMachine, Cfg.Halted]
  · simp [headMachine]

/-- The language is decided in constant time. -/
theorem headTrue_mem_DTIME : headTrue ∈ DTIME fun _ ↦ 0 := by
  refine ⟨0, Bool, Unit, inferInstance, inferInstance, headMachine, .refl _, 1, fun w ↦ ?_⟩
  -- The embedding of the bits is the identity.
  have hw : w.map (Function.Embedding.refl Bool) = w := List.map_id w
  rw [hw]
  obtain ⟨hhalt, hout⟩ := headMachine_runFrom w
  -- The machine halts after one step, and it accepts iff its output is `true`.
  refine ⟨MultiTapeTM.runsInTime_of_halted hhalt, ?_⟩
  refine ((accepts_iff_of_computes (yes := true) ⟨1, hhalt, hout⟩).trans ?_).symm
  change _ ↔ w.head? = some true
  simp

/-- So it is in P … -/
example : headTrue ∈ P :=
  -- Constant time is polynomial time with exponent 0.
  DTIME_subset_P (a := 0) (k := 0) (fun _ ↦ Nat.zero_le _) headTrue_mem_DTIME

/-- … in QL, and so in NQL and NP. -/
example : headTrue ∈ QL ∧ headTrue ∈ NQL ∧ headTrue ∈ NP := by
  -- Constant time is linear time, which is the quasi-linear bound with exponent 0.
  have h : headTrue ∈ QL :=
    Set.mem_iUnion.2 ⟨0, DTIME_mono (a := 0) (fun _ ↦ Nat.zero_le _) headTrue_mem_DTIME⟩
  exact ⟨h, QL_subset_NQL h, NQL_subset_NP (QL_subset_NQL h)⟩

/-- Acceptance by halting gives a class with this language as well. -/
example : headTrue ∈ NTIMEHalting fun _ ↦ 0 := by
  -- The classes with the two conventions for acceptance are equal.
  rw [NTIMEHalting_eq]
  exact NTIME_subset_NTIMEAccepting _ (DTIME_subset_NTIME _ headTrue_mem_DTIME)

/-! ## A nondeterministic machine -/

/-- The machine that halts in one step and writes any symbol. -/
def coinMachine : MultiTapeNTM 0 Bool Unit where
  q₀ := ()
  Tr _ _ _ a := ∃ b, a = ⟨0, fun j ↦ j.elim0, some b, none⟩

/-- Every output is possible. -/
theorem coinMachine_acceptsWithin (w : List Bool) (b : Bool) :
    AcceptsWithin coinMachine w b 1 := by
  -- Write `b` in the first step.
  let c : Cfg 0 Bool Unit w :=
    (⟨0, fun j ↦ j.elim0, some b, none⟩ : Action 0 Bool Unit).apply (coinMachine.initCfg w)
  have hstep : coinMachine.Step (coinMachine.initCfg w) c :=
    (step_iff_of_state rfl).2 ⟨_, ⟨b, rfl⟩, rfl⟩
  -- This is a computation path of length 1.
  refine ⟨⟨(RelSeries.singleton _ (coinMachine.initCfg w)).snoc c hstep, by simp⟩, ?_, ?_, ?_⟩
  -- Its length is 1.
  · simp
  -- It ends halted.
  · simp [c, Cfg.Halted]
  -- Its output is `b`.
  · simp [c]

/-- So the machine accepts every word with the accepting output `true`, although it has a path with
the output `false`. -/
example (w : List Bool) : Accepts coinMachine w true ∧ Accepts coinMachine w false :=
  -- Acceptance requires only one path.
  ⟨(coinMachine_acceptsWithin w true).accepts, (coinMachine_acceptsWithin w false).accepts⟩

end TM.Examples

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Complexity.TM.TimeClasses
public import Mathlib.Basic.Finite.Prod

/-!
# Acceptance by halting

In Schnorr (1978), Section 2, a nondeterministic Turing machine accepts by halting: an input is
accepted iff some computation path halts. In `Krowlib/Complexity/TM/Basic.lean` it accepts
by halting with a given output. This file shows that the two conventions define the same classes,
for every time bound, when the bound is on a shortest accepting path.

## Main definitions

* `TM.Halts`, `TM.HaltsIn`, `TM.HaltsWithin`: some computation path halts, after any number, exactly
  `t`, and at most `t` steps.
* `TM.haltToOutput ntm yes`: the machine that behaves like `ntm`, but writes only `yes`, and this
  when it halts.
* `TM.outputToHalt ntm yes`: the machine that behaves like `ntm`, but does not halt with an output
  other than `yes`.
* `TM.NTIMEHalting t`: the class `NTIMEAccepting t` with acceptance by halting.

## Main results

* `TM.haltToOutput_acceptsIn_iff`, `TM.outputToHalt_haltsIn_iff`: the two machines are correct, and
  need the same number of steps.
* `TM.NTIMEHalting_eq`: `NTIMEHalting t = NTIMEAccepting t`.

## Implementation notes

* `outputToHalt` keeps in its state whether the output so far is empty, is `yes`, or is another
  word (`OutputFlag`). A transition that would halt with a wrong output is removed; the
  configuration is then stuck and never halts. So the construction works for a bound on a shortest
  accepting path, and not for `NTIME`, where all paths have to halt.

## References

* C. P. Schnorr, *Satisfiability is quasilinear complete in NQL*, Journal of the ACM 25 (1978),
  136–145.
-/

@[expose] public section

open Turing

namespace TM

variable {k : ℕ} {Symbol State State' : Type*} {input : List Symbol}
  {ntm : MultiTapeNTM k Symbol State} {yes : Symbol} {t : ℕ}

/-! ### Halting -/

/-- Some computation path halts. -/
def Halts (ntm : MultiTapeNTM k Symbol State) (input : List Symbol) : Prop :=
  ∃ p : ntm.ComputationPath input, p.last.Halted

/-- Some computation path of exactly `t` steps ends halted. -/
def HaltsIn (ntm : MultiTapeNTM k Symbol State) (input : List Symbol) (t : ℕ) : Prop :=
  ∃ p : ntm.ComputationPath input, p.length = t ∧ p.last.Halted

/-- Some computation path of at most `t` steps ends halted. -/
def HaltsWithin (ntm : MultiTapeNTM k Symbol State) (input : List Symbol) (t : ℕ) : Prop :=
  ∃ p : ntm.ComputationPath input, p.length ≤ t ∧ p.last.Halted

/-- Halting is halting after some number of steps. -/
theorem halts_iff : Halts ntm input ↔ ∃ t, HaltsIn ntm input t :=
  -- Take the length of the path.
  ⟨fun ⟨p, h⟩ ↦ ⟨p.length, p, rfl, h⟩, fun ⟨_, p, _, h⟩ ↦ ⟨p, h⟩⟩

/-- Halting within `t` steps is halting after some number of steps up to `t`. -/
theorem haltsWithin_iff_exists : HaltsWithin ntm input t ↔ ∃ n ≤ t, HaltsIn ntm input n :=
  -- Take the length of the path.
  ⟨fun ⟨p, hl, h⟩ ↦ ⟨p.length, hl, p, rfl, h⟩, fun ⟨_, hn, p, hl, h⟩ ↦ ⟨p, hl ▸ hn, h⟩⟩

/-! ### Reachability in a given number of steps -/

/-- `ReachesIn ntm c n c'`: the machine leads from `c` to `c'` in exactly `n` steps. Unlike a
computation path this is a relation, so it is suited for simulations. -/
inductive ReachesIn (ntm : MultiTapeNTM k Symbol State) (c : Cfg k Symbol State input) :
    ℕ → Cfg k Symbol State input → Prop
  /-- No step. -/
  | refl : ReachesIn ntm c 0 c
  /-- One more step at the end. -/
  | tail {n : ℕ} {c' c'' : Cfg k Symbol State input} :
    ReachesIn ntm c n c' → ntm.Step c' c'' → ReachesIn ntm c (n + 1) c''

/-- A run path leads from its first to its last configuration. -/
theorem reachesIn_of_runPath (p : ntm.RunPath input) : ReachesIn ntm p.head p.length p.last := by
  -- Induct on the path, adding steps at the end.
  induction p using RelSeries.inductionOn' with
  | singleton c => exact .refl
  | snoc p c hc ih =>
    rw [RelSeries.head_snoc, RelSeries.last_snoc]
    exact ih.tail hc

/-- If the machine leads from `c` to `c'`, there is a run path between them. -/
theorem ReachesIn.exists_runPath {n : ℕ} {c c' : Cfg k Symbol State input}
    (h : ReachesIn ntm c n c') :
    ∃ p : ntm.RunPath input, p.length = n ∧ p.head = c ∧ p.last = c' := by
  -- Induct on the number of steps.
  induction h with
  | refl => exact ⟨RelSeries.singleton _ c, rfl, rfl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨p, hl, hh, hla⟩ := ih
    -- Add the step to the path.
    refine ⟨p.snoc _ (by rw [hla]; exact hs), ?_, ?_, ?_⟩
    -- The length grows by one.
    · simp [hl]
    -- The first configuration is unchanged.
    · simpa using hh
    -- The last one is the new one.
    · simp

/-- Computation paths of length `n` with a property `Q` of the last configuration, in terms of
reachability. -/
theorem exists_computationPath_iff (Q : Cfg k Symbol State input → Prop) (n : ℕ) :
    (∃ p : ntm.ComputationPath input, p.length = n ∧ Q p.last) ↔
      ∃ c, ReachesIn ntm (ntm.initCfg input) n c ∧ Q c := by
  constructor
  · -- A computation path starts at the initial configuration.
    rintro ⟨p, rfl, hQ⟩
    exact ⟨p.last, p.head_eq ▸ reachesIn_of_runPath p.toRunPath, hQ⟩
  · -- A run path from the initial configuration is a computation path.
    rintro ⟨c, hc, hQ⟩
    obtain ⟨q, hl, hh, hla⟩ := hc.exists_runPath
    exact ⟨⟨q, hh⟩, hl, hla ▸ hQ⟩

/-- **A simulation relation transports reachability.** Let `S` relate configurations of two
machines such that every step of the first machine to a configuration with the property `Q` is
simulated by a step of the second one. Let `Q` be inherited backwards along steps. Then the second
machine simulates every run of the first one that ends with `Q`. -/
theorem ReachesIn.simulate {ntm' : MultiTapeNTM k Symbol State'}
    (S : Cfg k Symbol State input → Cfg k Symbol State' input → Prop)
    (Q : Cfg k Symbol State input → Prop) (hQ : ∀ c c', ntm.Step c c' → Q c' → Q c)
    (hstep : ∀ c c' d, S c d → ntm.Step c c' → Q c' → ∃ d', ntm'.Step d d' ∧ S c' d')
    {n : ℕ} {c₀ c : Cfg k Symbol State input} {d₀ : Cfg k Symbol State' input}
    (h : ReachesIn ntm c₀ n c) (h₀ : S c₀ d₀) (hc : Q c) :
    ∃ d, ReachesIn ntm' d₀ n d ∧ S c d := by
  -- Induct on the number of steps.
  induction h with
  | refl => exact ⟨d₀, .refl, h₀⟩
  | tail _ hs ih =>
    -- The configuration before the last step has the property as well, so it is simulated.
    obtain ⟨d, hd, hS⟩ := ih (hQ _ _ hs hc)
    -- Simulate the last step.
    obtain ⟨d', hs', hS'⟩ := hstep _ _ d hS hs hc
    exact ⟨d', hd.tail hs', hS'⟩

/-- A step from a configuration that has not halted is given by a transition. -/
theorem step_iff_of_state {q : State} {c c' : Cfg k Symbol State input} (h : c.state = some q) :
    ntm.Step c c' ↔ ∃ a, ntm.Tr q c.inputSymbol c.workTapeSymbols a ∧ c' = a.apply c := by
  -- This is the second case in the definition of a step.
  simp only [MultiTapeNTM.Step, h]

/-! ### Configurations with the same tapes -/

/-- Two configurations, possibly with different sets of states, agree on the head positions and on
the work tapes. -/
def SameTapes (c : Cfg k Symbol State input) (d : Cfg k Symbol State' input) : Prop :=
  d.inputPos = c.inputPos ∧ d.workTapes = c.workTapes ∧ d.workTapePos = c.workTapePos

namespace SameTapes

variable {c : Cfg k Symbol State input} {d : Cfg k Symbol State' input}

/-- Both read the same input symbol. -/
theorem inputSymbol (h : SameTapes c d) : d.inputSymbol = c.inputSymbol := by
  -- The input symbol depends only on the position of the input head.
  simp only [Cfg.inputSymbol, h.1]

/-- Both read the same symbols on the work tapes. -/
theorem workTapeSymbols (h : SameTapes c d) : d.workTapeSymbols = c.workTapeSymbols := by
  -- These symbols depend only on the work tapes and the head positions.
  funext i
  simp only [Cfg.workTapeSymbols, h.2.1, h.2.2]

/-- Actions with the same moves and the same symbols to write keep the tapes equal. -/
theorem apply (h : SameTapes c d) (a : Action k Symbol State) (a' : Action k Symbol State')
    (hi : a'.inputTape = a.inputTape) (hw : a'.workTapes = a.workTapes) :
    SameTapes (a.apply c) (a'.apply d) := by
  refine ⟨?_, ?_, ?_⟩
  -- The input heads make the same move.
  · simp only [Action.apply, h.1, hi]
  -- The same symbols are written at the same positions.
  · simp only [Action.apply, h.2.1, h.2.2, hw]
  -- The work heads make the same moves.
  · simp only [Action.apply, h.2.2, hw]

end SameTapes

/-! ### From halting to output -/

/-- The action `a` without its output, but writing `yes` if it halts. -/
def haltToOutputAction (yes : Symbol) (a : Action k Symbol State) : Action k Symbol State where
  inputTape := a.inputTape
  workTapes := a.workTapes
  output := if a.state.isNone then some yes else none
  state := a.state

/-- The machine that behaves like `ntm`, but writes only `yes`, and this when it halts. -/
def haltToOutput (ntm : MultiTapeNTM k Symbol State) (yes : Symbol) :
    MultiTapeNTM k Symbol State where
  q₀ := ntm.q₀
  Tr q i w a' := ∃ a, ntm.Tr q i w a ∧ a' = haltToOutputAction yes a

/-- The output of `haltToOutput` is `yes` after halting, and empty before. -/
def haltOutput (yes : Symbol) (q : Option State) : List Symbol := if q.isNone then [yes] else []

/-- `haltToOutput` simulates a step of the machine. -/
theorem haltToOutput_step {c c' d : Cfg k Symbol State input}
    (hS : d.state = c.state ∧ SameTapes c d ∧ d.output = haltOutput yes c.state)
    (hs : ntm.Step c c') :
    ∃ d', (haltToOutput ntm yes).Step d d' ∧
      (d'.state = c'.state ∧ SameTapes c' d' ∧ d'.output = haltOutput yes c'.state) := by
  obtain ⟨hst, ht, ho⟩ := hS
  rcases hq : c.state with _ | q
  · -- After halting nothing changes.
    obtain rfl := (MultiTapeNTM.step_of_halt hq).mp hs
    exact ⟨d, (MultiTapeNTM.step_of_halt (hst.trans hq)).mpr rfl, hst, ht, ho⟩
  · -- Before halting the step is given by an action `a`, and the output is empty.
    obtain ⟨a, hTr, rfl⟩ := (step_iff_of_state hq).1 hs
    have ho' : d.output = [] := by simp [ho, hq, haltOutput]
    -- Perform the modified action.
    refine ⟨(haltToOutputAction yes a).apply d,
      (step_iff_of_state (hst.trans hq)).2 ⟨_, ⟨a, ?_, rfl⟩, rfl⟩, rfl,
      ht.apply a (haltToOutputAction yes a) rfl rfl, ?_⟩
    -- It is allowed, since both machines read the same symbols.
    · rw [ht.inputSymbol, ht.workTapeSymbols]
      exact hTr
    -- It writes `yes` iff it halts.
    · rw [Action.apply_output, Action.apply_state, ho']
      rcases h : a.state with _ | s <;> simp [haltToOutputAction, haltOutput, h]

/-- The machine simulates a step of `haltToOutput`. -/
theorem step_of_haltToOutput {c c' d : Cfg k Symbol State input}
    (hS : d.state = c.state ∧ SameTapes c d) (hs : (haltToOutput ntm yes).Step c c') :
    ∃ d', ntm.Step d d' ∧ (d'.state = c'.state ∧ SameTapes c' d') := by
  obtain ⟨hst, ht⟩ := hS
  rcases hq : c.state with _ | q
  · -- After halting nothing changes.
    obtain rfl := (MultiTapeNTM.step_of_halt hq).mp hs
    exact ⟨d, (MultiTapeNTM.step_of_halt (hst.trans hq)).mpr rfl, hst, ht⟩
  · -- Before halting perform the original action `a`.
    obtain ⟨a', ⟨a, hTr, rfl⟩, rfl⟩ := (step_iff_of_state hq).1 hs
    refine ⟨a.apply d, (step_iff_of_state (hst.trans hq)).2 ⟨a, ?_, rfl⟩, rfl,
      ht.apply (haltToOutputAction yes a) a rfl rfl⟩
    -- It is allowed, since both machines read the same symbols.
    rw [ht.inputSymbol, ht.workTapeSymbols]
    exact hTr

/-- **`haltToOutput` accepts by output iff the machine halts**, in the same number of steps. -/
theorem haltToOutput_acceptsIn_iff (ntm : MultiTapeNTM k Symbol State) (input : List Symbol)
    (yes : Symbol) (t : ℕ) :
    AcceptsIn (haltToOutput ntm yes) input yes t ↔ HaltsIn ntm input t := by
  -- Express both sides by reachability.
  unfold AcceptsIn HaltsIn
  rw [exists_computationPath_iff (fun c ↦ c.Halted ∧ c.output = [yes]),
    exists_computationPath_iff (fun c ↦ c.Halted)]
  constructor
  · -- The machine follows `haltToOutput`.
    rintro ⟨c, hc, hh, -⟩
    obtain ⟨d, hd, hst, -⟩ := hc.simulate (ntm' := ntm)
      (fun c d ↦ d.state = c.state ∧ SameTapes c d) (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
      (fun _ _ _ hS hs _ ↦ step_of_haltToOutput hS hs) ⟨rfl, rfl, rfl, rfl⟩ trivial
    exact ⟨d, hd, hst.trans hh⟩
  · -- `haltToOutput` follows the machine.
    rintro ⟨c, hc, hh⟩
    obtain ⟨d, hd, hst, -, ho⟩ := hc.simulate (ntm' := haltToOutput ntm yes)
      (fun c d ↦ d.state = c.state ∧ SameTapes c d ∧ d.output = haltOutput yes c.state)
      (fun _ ↦ True) (fun _ _ _ _ ↦ trivial) (fun _ _ _ hS hs _ ↦ haltToOutput_step hS hs)
      ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ trivial
    -- It has halted, so its output is `yes`.
    refine ⟨d, hd, hst.trans hh, ?_⟩
    rw [ho, show c.state = none from hh]
    rfl

/-! ### From output to halting -/

/-- What `outputToHalt` remembers of the output. -/
inductive OutputFlag : Type
  /-- The output is empty. -/
  | empty
  /-- The output is the single symbol `yes`. -/
  | accepting
  /-- The output is another word. -/
  | other
  deriving DecidableEq, Fintype

open Classical in
/-- The flag of an output. -/
noncomputable def OutputFlag.of (yes : Symbol) (out : List Symbol) : OutputFlag :=
  if out = [] then .empty else if out = [yes] then .accepting else .other

open Classical in
/-- The flag after an action that writes the symbol `o`, or nothing if `o = none`. -/
noncomputable def OutputFlag.update (yes : Symbol) : OutputFlag → Option Symbol → OutputFlag
  -- Nothing is written.
  | fl, none => fl
  -- The first symbol is written: is it `yes`?
  | .empty, some s => if s = yes then .accepting else .other
  -- A further symbol is written.
  | _, some _ => .other

/-- The flag follows the output. -/
theorem OutputFlag.of_append (yes : Symbol) (out : List Symbol) (o : Option Symbol) :
    OutputFlag.of yes (out ++ o.toList) = (OutputFlag.of yes out).update yes o := by
  rcases o with _ | s
  -- Nothing is written.
  · simp [OutputFlag.update]
  · rcases out with _ | ⟨s₁, out⟩
    -- The first symbol is written.
    · by_cases h : s = yes <;> simp [OutputFlag.of, OutputFlag.update, h]
    -- A further symbol is written, so the output has at least two symbols.
    · by_cases h : s₁ :: out = [yes] <;> simp [OutputFlag.of, OutputFlag.update, h]

/-- The flag is `accepting` iff the output is `yes`. -/
theorem OutputFlag.of_eq_accepting {out : List Symbol} :
    OutputFlag.of yes out = .accepting ↔ out = [yes] := by
  -- Go through the cases of the definition.
  unfold OutputFlag.of
  split_ifs with h₁ h₂ <;> simp_all

/-- The action `a` of the machine as an action of `outputToHalt` in a state with the flag `fl`. -/
noncomputable def outputToHaltAction (yes : Symbol) (fl : OutputFlag)
    (a : Action k Symbol State) : Action k Symbol (State × OutputFlag) where
  inputTape := a.inputTape
  workTapes := a.workTapes
  output := a.output
  state := a.state.map fun q ↦ (q, fl.update yes a.output)

/-- The machine that behaves like `ntm`, but does not halt with an output other than `yes`: a
transition that would do so is removed. -/
noncomputable def outputToHalt (ntm : MultiTapeNTM k Symbol State) (yes : Symbol) :
    MultiTapeNTM k Symbol (State × OutputFlag) where
  q₀ := (ntm.q₀, .empty)
  Tr q i w a' := ∃ a, ntm.Tr q.1 i w a ∧
    (a.state = none → q.2.update yes a.output = .accepting) ∧ a' = outputToHaltAction yes q.2 a

/-- `OutputSim yes c d`: the configuration `d` of `outputToHalt` simulates the configuration `c` of
the machine. They have the same tapes and the same output, `d` has the flag of the output in its
state, and `c` has not halted with a wrong output. -/
def OutputSim (yes : Symbol) (c : Cfg k Symbol State input)
    (d : Cfg k Symbol (State × OutputFlag) input) : Prop :=
  SameTapes c d ∧ d.output = c.output ∧
    d.state = c.state.map (fun q ↦ (q, OutputFlag.of yes c.output)) ∧
    (c.state = none → c.output = [yes])

/-- `outputToHalt` simulates a step of the machine, unless the machine halts with a wrong
output. -/
theorem outputToHalt_step {c c' : Cfg k Symbol State input}
    {d : Cfg k Symbol (State × OutputFlag) input} (hS : OutputSim yes c d) (hs : ntm.Step c c')
    (hc' : c'.state = none → c'.output = [yes]) :
    ∃ d', (outputToHalt ntm yes).Step d d' ∧ OutputSim yes c' d' := by
  obtain ⟨ht, ho, hst, hgood⟩ := hS
  rcases hq : c.state with _ | q
  · -- After halting nothing changes.
    obtain rfl := (MultiTapeNTM.step_of_halt hq).mp hs
    have hd : d.state = none := by rw [hst, hq]; rfl
    exact ⟨d, (MultiTapeNTM.step_of_halt hd).mpr rfl, ht, ho, hst, hgood⟩
  · -- Before halting the step is given by an action `a`.
    obtain ⟨a, hTr, rfl⟩ := (step_iff_of_state hq).1 hs
    have hd : d.state = some (q, OutputFlag.of yes c.output) := by rw [hst, hq]; rfl
    -- Perform the corresponding action of `outputToHalt`.
    refine ⟨(outputToHaltAction yes (OutputFlag.of yes c.output) a).apply d,
      (step_iff_of_state hd).2 ⟨_, ⟨a, ?_, fun ha ↦ ?_, rfl⟩, rfl⟩, ht.apply a _ rfl rfl, ?_, ?_,
      hc'⟩
    -- The transition exists, since both machines read the same symbols.
    · rw [ht.inputSymbol, ht.workTapeSymbols]
      exact hTr
    -- It has not been removed: if it halts, the output is `yes`.
    · rw [← OutputFlag.of_append]
      exact OutputFlag.of_eq_accepting.2 (hc' ha)
    -- The outputs agree.
    · rw [Action.apply_output, Action.apply_output, ho]
      rfl
    -- The new state contains the flag of the new output.
    · rw [Action.apply_state, Action.apply_state, Action.apply_output, OutputFlag.of_append]
      rfl

/-- The machine simulates a step of `outputToHalt`. -/
theorem step_of_outputToHalt {c : Cfg k Symbol State input}
    {d d' : Cfg k Symbol (State × OutputFlag) input} (hS : OutputSim yes c d)
    (hs : (outputToHalt ntm yes).Step d d') : ∃ c', ntm.Step c c' ∧ OutputSim yes c' d' := by
  obtain ⟨ht, ho, hst, hgood⟩ := hS
  rcases hq : c.state with _ | q
  · -- After halting nothing changes.
    have hd : d.state = none := by rw [hst, hq]; rfl
    obtain rfl := (MultiTapeNTM.step_of_halt hd).mp hs
    exact ⟨c, (MultiTapeNTM.step_of_halt hq).mpr rfl, ht, ho, hst, hgood⟩
  · -- Before halting the step comes from an action `a` of the machine.
    have hd : d.state = some (q, OutputFlag.of yes c.output) := by rw [hst, hq]; rfl
    obtain ⟨a', ⟨a, hTr, hacc, rfl⟩, rfl⟩ := (step_iff_of_state hd).1 hs
    refine ⟨a.apply c, (step_iff_of_state hq).2 ⟨a, ?_, rfl⟩, ht.apply a _ rfl rfl, ?_, ?_,
      fun ha ↦ ?_⟩
    -- The transition exists, since both machines read the same symbols.
    · rw [← ht.inputSymbol, ← ht.workTapeSymbols]
      exact hTr
    -- The outputs agree.
    · rw [Action.apply_output, Action.apply_output, ho]
      rfl
    -- The new state contains the flag of the new output.
    · rw [Action.apply_state, Action.apply_state, Action.apply_output, OutputFlag.of_append]
      rfl
    -- A halting transition is allowed only with the output `yes`.
    · have h := hacc ha
      rw [← OutputFlag.of_append] at h
      exact OutputFlag.of_eq_accepting.1 h

/-- **`outputToHalt` halts iff the machine accepts by output**, in the same number of steps. -/
theorem outputToHalt_haltsIn_iff (ntm : MultiTapeNTM k Symbol State) (input : List Symbol)
    (yes : Symbol) (t : ℕ) :
    HaltsIn (outputToHalt ntm yes) input t ↔ AcceptsIn ntm input yes t := by
  -- Express both sides by reachability.
  unfold AcceptsIn HaltsIn
  rw [exists_computationPath_iff (fun c ↦ c.Halted ∧ c.output = [yes]),
    exists_computationPath_iff (fun c ↦ c.Halted)]
  -- The initial configurations correspond to each other: nothing has been written.
  have h₀ : OutputSim yes (ntm.initCfg input) ((outputToHalt ntm yes).initCfg input) :=
    ⟨⟨rfl, rfl, rfl⟩, rfl, by simp [outputToHalt, OutputFlag.of], fun h ↦ absurd h (by simp)⟩
  constructor
  · -- The machine follows `outputToHalt`.
    rintro ⟨d, hd, hh⟩
    obtain ⟨c, hc, -, -, hst, hgood⟩ := hd.simulate (ntm' := ntm) (fun d c ↦ OutputSim yes c d)
      (fun _ ↦ True) (fun _ _ _ _ ↦ trivial) (fun _ _ _ hS hs _ ↦ step_of_outputToHalt hS hs)
      h₀ trivial
    -- It has halted, because `outputToHalt` has.
    have hch : c.state = none := Option.map_eq_none_iff.1 (hst.symm.trans hh)
    exact ⟨c, hc, hch, hgood hch⟩
  · -- `outputToHalt` follows the machine, because the path ends with the output `yes`.
    rintro ⟨c, hc, hh, hout⟩
    obtain ⟨d, hd, -, -, hst, -⟩ := hc.simulate (ntm' := outputToHalt ntm yes) (OutputSim yes)
      (fun c ↦ c.state = none → c.output = [yes])
      (fun c c' hs hQ hn ↦ by
        -- A configuration that has halted does not change, so it has the output `yes` as well.
        obtain rfl := (MultiTapeNTM.step_of_halt hn).mp hs
        exact hQ hn)
      (fun _ _ _ hS hs hQ ↦ outputToHalt_step hS hs hQ) h₀ (fun _ ↦ hout)
    -- It has halted, because the machine has.
    exact ⟨d, hd, hst.trans (by rw [show c.state = none from hh]; rfl)⟩

/-! ### The classes -/

/-- The variant of `NTIMEAccepting(t)` with acceptance by halting: the machine halts on some
computation path exactly on the words of the language, and on these within `O(t)` steps. Schnorr
(1978), Section 2.

Deviation: Schnorr has this condition only for quasi-linear bounds, in the definition of NQL. -/
def NTIMEHalting (t : ℕ → ℕ) : Set (Language Bool) :=
  {A | ∃ (k : ℕ) (Symbol State : Type) (_ : Finite Symbol) (_ : Finite State)
    (ntm : MultiTapeNTM k Symbol State) (bit : Bool ↪ Symbol) (c : ℕ), ∀ w : List Bool,
    (w ∈ A ↔ Halts ntm (w.map bit)) ∧
      (w ∈ A → HaltsWithin ntm (w.map bit) (c * t w.length + c))}

/-- **Acceptance by halting and acceptance by output define the same classes.** -/
theorem NTIMEHalting_eq (t : ℕ → ℕ) : NTIMEHalting t = NTIMEAccepting t := by
  ext A
  constructor
  · -- Write `yes` when halting.
    rintro ⟨k, Symbol, State, hSym, hSt, ntm, bit, c, hc⟩
    refine ⟨k, Symbol, State, hSym, hSt, haltToOutput ntm (bit true), bit, c, fun w ↦ ?_⟩
    -- Both conditions translate, because the number of steps is the same.
    simp only [accepts_iff, acceptsWithin_iff_exists, haltToOutput_acceptsIn_iff, ← halts_iff,
      ← haltsWithin_iff_exists]
    exact hc w
  · -- Halt only with the output `yes`.
    rintro ⟨k, Symbol, State, hSym, hSt, ntm, bit, c, hc⟩
    -- The set of states stays finite, since there are only three flags.
    have := hSt
    refine ⟨k, Symbol, State × OutputFlag, hSym, inferInstance, outputToHalt ntm (bit true), bit, c,
      fun w ↦ ?_⟩
    -- Both conditions translate, because the number of steps is the same.
    simp only [halts_iff, haltsWithin_iff_exists, outputToHalt_haltsIn_iff, ← accepts_iff,
      ← acceptsWithin_iff_exists]
    exact hc w

end TM

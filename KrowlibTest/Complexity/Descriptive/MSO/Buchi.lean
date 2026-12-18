/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Complexity.Descriptive.MSO.Buchi
public import Krowlib.Complexity.Descriptive.MSO.BuchiElgotTrakhtenbrot
-- The tests evaluate the decision procedures at compile time, which needs `meta` imports.
public meta import Krowlib.Complexity.Descriptive.MSO.Buchi
public meta import Krowlib.Complexity.Descriptive.MSO.BuchiElgotTrakhtenbrot

/-! # Tests for monadic second-order logic and its decision procedures

The tests run the executable translations between formulas and automata, which validates the
semantics and the translations on concrete formulas.
-/

set_option linter.hashCommand false

@[expose] public section

namespace MSO.Examples

open Cslib Cslib.Automata Cslib.Logic MSO MSO.Formula

/-! ## From sentences to automata on finite words -/

/-- `∃x Q_true(x)`: some letter is `true`. -/
def someTrue : Sentence Bool := .ex₁ (.label true 0)

-- The automaton of `someTrue` accepts exactly the words containing `true`.
#guard decide ([false, true] ∈ someTrue.toDFA.language)
#guard !decide ([false, false] ∈ someTrue.toDFA.language)
#guard !decide ([] ∈ someTrue.toDFA.language)

/-- `∀x Q_true(x)`: all letters are `true`. In particular, this holds for the empty word. -/
def allTrue : Sentence Bool := all₁ (.label true 0)

-- The automaton of `allTrue` accepts `[true, true]` and the empty word, but not `[true, false]`.
#guard decide ([true, true] ∈ allTrue.toDFA.language)
#guard !decide ([true, false] ∈ allTrue.toDFA.language)
#guard decide ([] ∈ allTrue.toDFA.language)

/-- `∃x ∃y (S(x, y) ∧ Q_true(x) ∧ Q_false(y))`: `true` is directly followed by `false`. -/
def trueThenFalse : Sentence Bool :=
  .ex₁ (.ex₁ (.not (.or (.not (.succ 0 1)) (.not (.not (.or (.not (.label true 0))
    (.not (.label false 1))))))))

-- Only the first word has a `true` directly followed by a `false`.
#guard decide ([false, true, false] ∈ trueThenFalse.toDFA.language)
#guard !decide ([false, false, true] ∈ trueThenFalse.toDFA.language)
#guard !decide ([true, true, false, false].reverse ∈ trueThenFalse.toDFA.language)

/-- `∃x ∃y (x < y ∧ Q_true(x) ∧ Q_false(y))`, where the order is eliminated by a set quantifier. -/
def trueBeforeFalse : Sentence Bool :=
  .ex₁ (.ex₁ (.not (.or (.not (.lt 0 1)) (.not (.not (.or (.not (.label true 0))
    (.not (.label false 1))))))))

-- The order matters: `true` must come before `false`.
#guard decide ([true, false] ∈ trueBeforeFalse.toDFA.language)
#guard !decide ([false, true] ∈ trueBeforeFalse.toDFA.language)

/-! ## From automata to sentences on finite words -/

/-- A nondeterministic automaton accepting the words whose last letter is `true`. -/
def lastTrue : EffectiveNA Bool where
  State := Bool
  toNA := { Tr := fun s x t ↦ s = false ∧ (t = true → x = true), start := {false} }
  accept := {true}
  decTr s x t := inferInstanceAs (Decidable (s = false ∧ (t = true → x = true)))
  decStart s := inferInstanceAs (Decidable (s = false))
  decAccept s := inferInstanceAs (Decidable (s = true))

/-- Translating this automaton into a sentence and back preserves its behaviour. -/
def lastTrueRoundTrip : EffectiveDFA Bool := (EffectiveNA.toSentence lastTrue).toDFA

-- The round trip accepts the words whose last letter is `true`, as `lastTrue` does.
#guard decide ([false, true] ∈ lastTrueRoundTrip.language)
#guard !decide ([true, false] ∈ lastTrueRoundTrip.language)
#guard !decide ([] ∈ lastTrueRoundTrip.language)

/-! ## Büchi automata -/

/-- A Büchi automaton accepting exactly the ω-word that is constantly `true`. -/
def onlyTrue : EffectiveNA Bool where
  State := Unit
  toNA := { Tr := fun _ x _ ↦ x = true, start := Set.univ }
  accept := Set.univ
  decTr _ x _ := inferInstanceAs (Decidable (x = true))
  decStart _ := isTrue trivial
  decAccept _ := isTrue trivial

/-- A Büchi automaton accepting all ω-words. -/
def everything : EffectiveNA Bool where
  State := Unit
  toNA := { Tr := fun _ _ _ ↦ True, start := Set.univ }
  accept := Set.univ
  decTr _ _ _ := isTrue trivial
  decStart _ := isTrue trivial
  decAccept _ := isTrue trivial

-- Emptiness of Büchi automata and of their complements: `onlyTrue` and its complement both
-- accept some ω-word, while the complement of `everything` accepts none.
#guard onlyTrue.isNonempty
#guard onlyTrue.compl.isNonempty
#guard everything.isNonempty
#guard !everything.compl.isNonempty

/-! ## The theory S1S -/

/-- A true sentence of S1S: `∃x x = x`. -/
def nonemptyDomain : Sentence Unit := .ex₁ (.eq 0 0)

/-- A false sentence of S1S: `∃x S(x, x)`. -/
def selfSuccessor : Sentence Unit := .ex₁ (.succ 0 0)

/-- A true sentence of S1S: `∃X ∃x X(x)`. -/
def nonemptySet : Sentence Unit := .ex₂ (.ex₁ (.mem 0 0))

/-- A true sentence of S1S: `∃x ∃y S(x, y)`. -/
def someSuccessor : Sentence Unit := .ex₁ (.ex₁ (.succ 0 1))

-- The decision procedure for S1S agrees with the truth values stated in the docstrings.
#guard S1S.decide nonemptyDomain
#guard !S1S.decide selfSuccessor
#guard S1S.decide nonemptySet
#guard S1S.decide someSuccessor

-- The instance of `DecidablePred S1S.Holds` is executable.
#guard decide (S1S.Holds nonemptyDomain)
#guard !decide (S1S.Holds selfSuccessor)

-- The satisfiability of a sentence with letter predicates is decidable as well.
#guard decide someTrue.IsSatisfiable

/-! ## The main theorems -/

/-- Büchi–Elgot–Trakhtenbrot: a language of finite words is regular iff it is MSO-definable. -/
example {A : Type} [Finite A] {L : Language A} : L.IsRegular ↔ IsDefinable L :=
  -- This is the main theorem of `BuchiElgotTrakhtenbrot.lean`.
  isRegular_iff_isDefinable

/-- Büchi: an ω-language is ω-regular iff it is MSO-definable. -/
example {A : Type} [Finite A] {p : Cslib.ωLanguage A} : p.IsRegular ↔ IsωDefinable p :=
  -- This is the main theorem of `Buchi.lean`.
  isRegular_iff_isωDefinable

/-- Every MSO formula is equivalent on finite words to an EMSO formula without `<`. -/
example {A : Type} [Finite A] (φ : Formula A 1 2) :
    ∃ ψ : Formula A 1 2, ψ.IsEMSO ∧ ψ.LtFree ∧ ∀ (w : List A) (v : Fin 1 → ℕ) (W : Fin 2 → Set ℕ),
      (∀ x, v x ∈ (WordModel.ofList w).dom) → (∀ X, W X ⊆ (WordModel.ofList w).dom) →
        (Satisfies (WordModel.ofList w) v W ψ ↔ Satisfies (WordModel.ofList w) v W φ) :=
  -- This is the EMSO normal form of `BuchiElgotTrakhtenbrot.lean`.
  exists_isEMSO_equiv φ

/-- The theory S1S is decidable. -/
example : DecidablePred S1S.Holds :=
  -- The instance is provided by `Buchi.lean`, via the emptiness test for Büchi automata.
  inferInstance

end MSO.Examples

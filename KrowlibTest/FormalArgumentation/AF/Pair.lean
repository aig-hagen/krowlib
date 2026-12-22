/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable
public import Mathlib.Tactic.DeriveFintype

/-!
# Examples for the notation `AF(A, R)`

Concrete frameworks written as pairs of a set of arguments and a set of attacks, as in papers.
-/

-- This file only contains examples, which are private by design.
set_option linter.privateModule false

@[expose] public section

namespace AF.Examples.Pair

/-! ### A framework with named arguments -/

/-- The arguments used in the examples. -/
inductive Arg | a | b | c | d
  deriving DecidableEq, Fintype

open Arg

/-- `a` and `b` attack each other, both attack `c`, and `c` attacks `d`. -/
abbrev F : AF Arg := AF({a, b, c, d}, {(a, b), (b, a), (a, c), (b, c), (c, d)})

/-- The grounded extension of `F` is empty, since every argument is attacked. -/
example : F.IsGrounded ∅ := by decide

/-- `{d}` is not admissible: nothing in it attacks `c`. -/
example : ¬F.IsAdmissible {d} := by decide

/-- The preferred extensions of `F` are `{a, d}` and `{b, d}`. -/
example (E : Set Arg) : F.IsPreferred E ↔ E = {a, d} ∨ E = {b, d} := by
  -- Check all sets of arguments.
  decide +revert

/-! ### Other universes -/

/-- The arguments can be numbers. In the cycle `0 → 1 → 2 → 0`, no set is stable. -/
example : ¬∃ E, (AF({0, 1, 2}, {(0, 1), (1, 2), (2, 0)}) : AF (Fin 3)).IsStable E := by decide

/-- The arguments can be variables, e.g. to add an attack to an arbitrary framework. -/
example {U : Type*} (G : AF U) (x y : U) : (G ⊔ AF({x, y}, {(x, y)})).Attacks x y :=
  -- The attack comes from the added framework.
  Or.inr rfl

/-! ### Checks -/

/-- The notation stands for the framework with these arguments and attacks. -/
example : F.args = {a, b, c, d} ∧ F.att = {(a, b), (b, a), (a, c), (b, c), (c, d)} := ⟨rfl, rfl⟩

/-- error: AF(A, R): could not prove R ⊆ A × A. Does every attack in R only use arguments in A? -/
#guard_msgs (substring := true) in
/-- An attack on `c`, which is not an argument, is rejected. -/
example : AF Arg := AF({a, b}, {(a, c)})

end AF.Examples.Pair

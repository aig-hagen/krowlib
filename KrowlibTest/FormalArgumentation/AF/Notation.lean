/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Reduct
public import Krowlib.FormalArgumentation.AF.Semantics.Admissible
public import Mathlib.Tactic.DeriveFintype

/-!
# Checks for the notation

Each notation expands to the intended term (checked by `rfl` against the explicit form), and
combinations parse the way a paper reader would read them. These guard against a notation silently
changing the meaning of statements.

The first part shows how to write concrete frameworks as `AF(A, R)`.
-/

-- This file only contains checks (`example`s), which are private by design.
set_option linter.privateModule false

@[expose] public section

namespace AF.Examples

open Set

namespace Concrete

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

/-- The attacks can be given by a rule: here `c` attacks every member of `B`. -/
example {U : Type*} (B : Set U) (c x : U) (hx : x ∈ B) :
    (AF(B ∪ {c}, {(c, y) | y ∈ B})).Attacks c x := by
  -- Unfold the attacks and use `x ∈ B`.
  simpa using hx

/-! ### Expansion and errors -/

/-- The notation stands for the framework with these arguments and attacks. -/
example : F.args = {a, b, c, d} ∧ F.att = {(a, b), (b, a), (a, c), (b, c), (c, d)} := ⟨rfl, rfl⟩

/-- error: AF(A, R): could not prove R ⊆ A × A. Does every attack in R only use arguments in A? -/
#guard_msgs (substring := true) in
/-- An attack on `c`, which is not an argument, is rejected. -/
example : AF Arg := AF({a, b}, {(a, c)})

/-- error: AF(A, R): could not prove R ⊆ A × A. Does every attack in R only use arguments in A? -/
#guard_msgs (substring := true) in
/-- A rule is rejected if `A` does not contain the attackers. -/
example {U : Type*} (B : Set U) (c : U) : AF U := AF(B, {(c, x) | x ∈ B})

end Concrete

variable {U : Type*} (F G : AF U) (S T : Set U)

/-! ### Expansions -/

/-- `S⁺_F` is the set of arguments attacked by `S`. -/
example : S⁺_F = F.attacked S := rfl
/-- `S⁻_F` is the set of arguments attacking `S`. -/
example : S⁻_F = F.attackers S := rfl
/-- `S⊕_F` is the range of `S`. -/
example : S⊕_F = F.range S := rfl
/-- `F ↓ S` is the restriction of `F` to `S`. -/
example : F ↓ S = F.restrict S := rfl
/-- `F ^ S` is the `S`-reduct of `F`. -/
example : F ^ S = F.reduct S := rfl
/-- `Γ_{F} S` is the characteristic function applied to `S`. -/
example : Γ_{F} S = F.defended S := rfl

/-! ### Parsing of combinations -/

/-- The framework in the index can be a reduct. -/
example : S⁺_(F ^ T) = (F.reduct T).attacked S := rfl
/-- The set can be a union in parentheses. -/
example : (S ∪ T)⁺_F = F.attacked (S ∪ T) := rfl
/-- `↓` binds more loosely than `\`. -/
example : F ↓ S \ T = F.restrict (S \ T) := rfl
/-- `↓` binds more loosely than `⊔`, so the union is restricted as a whole. -/
example : F ⊔ G ↓ S = (F ⊔ G).restrict S := rfl
/-- Repeated restrictions are read from left to right. -/
example : F ↓ S ↓ T = (F.restrict S).restrict T := rfl
/-- `^` binds more tightly than `↓`, so the reduct is restricted. -/
example : F ^ S ↓ T = (F.reduct S).restrict T := rfl
/-- An iterated reduct is written with parentheses. -/
example : (F ^ S) ^ T = (F.reduct S).reduct T := rfl
/-- The set can be a singleton. -/
example (a : U) : F ^ {a} = F.reduct {a} := rfl

end AF.Examples

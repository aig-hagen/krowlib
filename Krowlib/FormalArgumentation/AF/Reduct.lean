/-
Copyright (c) 2026 The Krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel, Jonas Klein
-/
module

public import Krowlib.FormalArgumentation.AF.Basic

/-!
# The reduct of an argumentation framework

The `S`-reduct of `F` is what remains of `F` if the arguments in `S` are accepted: the members of
`S` and the arguments attacked by `S` are removed.

## Main definitions

* `AF.reduct F S` (`F ^ S`): the `S`-reduct, i.e. `F` restricted to the arguments outside the
  range of `S`. Baumann, Brewka, Ulbricht (2022), Definition 3.1.
* Scoped notation, available inside `namespace AF` or after `open AF`: `F ^ S`.

## References

* R. Baumann, G. Brewka, M. Ulbricht, *Shedding new light on the foundations of abstract
  argumentation: Modularization and weak admissibility*, Artificial Intelligence 310 (2022).
* R. Baumann, G. Brewka, M. Ulbricht, *Comparing weak admissibility semantics to their
  Dung-style counterparts – reduct, modularization, and strong equivalence in abstract
  argumentation*, KR 2020.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {S T : Set U} {a b : U}

/-- The `S`-reduct `F ^ S`: the restriction of `F` to the arguments outside the range of `S`.
Baumann, Brewka, Ulbricht (2022), Definition 3.1; Baumann, Brewka, Ulbricht (2020),
Definition 2.3.

Deviation: the papers require `S ⊆ F.args`; here `S` is arbitrary. For `S ⊆ F.args` the two
agree, and elements of `S` outside `F.args` change nothing: they are not arguments of `F` and
attack nothing. The papers also assume `F` to be finite; here it is arbitrary. -/
def reduct (S : Set U) : AF U := F ↓ (S⊕_F)ᶜ

/-- `F ^ S`: the `S`-reduct of `F`. Notation for `AF.reduct F S`; ordinary powers are unaffected,
since Lean picks the reading by the types involved. -/
scoped notation:75 F:76 " ^ " S:75 => AF.reduct F S

variable {F}

@[simp] theorem reduct_args : (F ^ S).args = F.args \ S⊕_F := rfl

@[simp] theorem reduct_attacks :
    (F ^ S).Attacks a b ↔ F.Attacks a b ∧ a ∉ S⊕_F ∧ b ∉ S⊕_F := Iff.rfl

/-- The reduct by the empty set is the framework itself. -/
@[simp] theorem reduct_empty : F ^ ∅ = F := by
  ext p <;> simp [reduct]

theorem reduct_le (S : Set U) : F ^ S ≤ F := restrict_le _

end AF

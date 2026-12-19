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
  range of `S`. Baumann, Brewka, Ulbricht (2020), Definition 2.3.
* Scoped notation, available inside `namespace AF` or after `open AF`: `F ^ S`.

## Main results

* `AF.attackers_reduct_subset`: unattacked sets remain unattacked in the reduct.
  Baumann, Brewka, Ulbricht (2022), Proposition 3.3(1).
* `AF.reduct_union_le`: the reduct by `S ∪ T` is contained in the iterated reduct by `S` and `T`.
  Baumann, Brewka, Ulbricht (2022), Proposition 3.3(4), first part.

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
Baumann, Brewka, Ulbricht (2020), Definition 2.3.

Deviation: the paper requires `S ⊆ F.args`; here `S` is arbitrary. For `S ⊆ F.args` the two
agree, and elements of `S` outside `F.args` change nothing: they are not arguments of `F` and
attack nothing. -/
def reduct (S : Set U) : AF U := F ↓ (S⊕_F)ᶜ

/-- `F ^ S`: the `S`-reduct of `F`. Notation for `AF.reduct F S`; ordinary powers are unaffected,
since Lean picks the reading by the types involved. -/
scoped notation:75 F:76 " ^ " S:75 => AF.reduct F S

variable {F}

/-- The arguments of `F ^ S` are the arguments of `F` outside the range of `S`. -/
@[simp] theorem reduct_args : (F ^ S).args = F.args \ S⊕_F := rfl

/-- `a` attacks `b` in `F ^ S` iff `a` attacks `b` in `F` and both are outside the range of `S`. -/
@[simp] theorem reduct_attacks :
    (F ^ S).Attacks a b ↔ F.Attacks a b ∧ a ∉ S⊕_F ∧ b ∉ S⊕_F := Iff.rfl

/-- The reduct by the empty set is the framework itself. -/
@[simp] theorem reduct_empty : F ^ ∅ = F := by
  ext p <;> simp [reduct]

/-- The reduct is a subframework of `F`: it has no new arguments or attacks. -/
theorem reduct_le (S : Set U) : F ^ S ≤ F := restrict_le _

/-- If `T` is unattacked in `F`, i.e. all its attackers belong to `T`, then it remains unattacked in
`F ^ S`. Baumann, Brewka, Ulbricht (2022), Proposition 3.3(1); Baumann, Brewka, Ulbricht (2020),
Proposition 3.1(1). -/
theorem attackers_reduct_subset (hT : T⁻_F ⊆ T) : T⁻_(F ^ S) ⊆ T :=
  fun _ ⟨b, hb, hab⟩ ↦ hT ⟨b, hb, hab.1⟩

/-- The reduct by `S ∪ T` is contained in the iterated reduct by `S` and `T`.
Baumann, Brewka, Ulbricht (2022), Proposition 3.3(4), first part; Baumann, Brewka, Ulbricht (2020),
Proposition 3.1(4), first part. The second part is `AF.IsConflictFree.reduct_reduct`.

Deviation: the papers assume `S` and `T` to be disjoint, which is not needed. -/
theorem reduct_union_le : F ^ (S ∪ T) ≤ (F ^ S) ^ T := by
  -- If `S ∪ T` neither contains nor attacks `a`, then neither do `S` and `T`.
  have key : ∀ a, a ∉ (S ∪ T)⊕_F → a ∉ S⊕_F ∧ a ∉ T⊕_(F ^ S) := fun a ha ↦
    ⟨fun h ↦ ha (h.imp .inl fun ⟨b, hb, hba⟩ ↦ ⟨b, .inl hb, hba⟩),
      fun h ↦ ha (h.imp .inr fun ⟨b, hb, hba⟩ ↦ ⟨b, .inr hb, hba.1⟩)⟩
  refine ⟨fun a ha ↦ ⟨⟨ha.1, (key a ha.2).1⟩, (key a ha.2).2⟩, fun ⟨a, b⟩ hab ↦ ?_⟩
  have ha := key a hab.2.1
  have hb := key b hab.2.2
  exact ⟨⟨hab.1, ha.1, hb.1⟩, ha.2, hb.2⟩

end AF

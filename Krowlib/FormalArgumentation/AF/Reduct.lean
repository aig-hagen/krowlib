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

## Main results

* `AF.attackers_reduct_subset`: unattacked sets remain unattacked in the reduct.
  Baumann, Brewka, Ulbricht (2022), Proposition 3.3(1).
* `AF.reduct_union_le`, `AF.reduct_reduct`: taking the reduct by `S` and then by `T` is the same as
  taking the reduct by `S ∪ T`, if `S` does not attack `T`.
  Baumann, Brewka, Ulbricht (2022), Proposition 3.3(4).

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

/-- If `T` is unattacked in `F`, i.e. all its attackers belong to `T`, then it remains unattacked in
`F ^ S`. Baumann, Brewka, Ulbricht (2022), Proposition 3.3(1); Baumann, Brewka, Ulbricht (2020),
Proposition 3.1(1).

Deviation: the papers assume `F` to be finite; here it is arbitrary. -/
theorem attackers_reduct_subset (hT : T⁻_F ⊆ T) : T⁻_(F ^ S) ⊆ T :=
  fun _ ⟨b, hb, hab⟩ ↦ hT ⟨b, hb, hab.1⟩

/-! ### Iterated reducts -/

/-- An argument outside the range of `S ∪ T` is outside the range of `S`, and outside the range of
`T` in the `S`-reduct. -/
theorem notMem_range_of_notMem_range_union (ha : a ∉ (S ∪ T)⊕_F) :
    a ∉ S⊕_F ∧ a ∉ T⊕_(F ^ S) :=
  ⟨fun h ↦ ha (h.imp .inl fun ⟨b, hb, hba⟩ ↦ ⟨b, .inl hb, hba⟩),
    fun h ↦ ha (h.imp .inr fun ⟨b, hb, hba⟩ ↦ ⟨b, .inr hb, hba.1⟩)⟩

/-- The reduct by `S ∪ T` is contained in the iterated reduct by `S` and `T`.
Baumann, Brewka, Ulbricht (2022), Proposition 3.3(4), first part; Baumann, Brewka, Ulbricht (2020),
Proposition 3.1(4), first part.

Deviation: the papers assume `S` and `T` to be disjoint, which is not needed, and `F` to be finite;
here it is arbitrary. -/
theorem reduct_union_le : F ^ (S ∪ T) ≤ (F ^ S) ^ T := by
  refine ⟨fun a ha ↦ ?_, fun ⟨a, b⟩ hab ↦ ?_⟩
  · have h := notMem_range_of_notMem_range_union ha.2
    exact ⟨⟨ha.1, h.1⟩, h.2⟩
  · have ha := notMem_range_of_notMem_range_union hab.2.1
    have hb := notMem_range_of_notMem_range_union hab.2.2
    exact ⟨⟨hab.1, ha.1, hb.1⟩, ha.2, hb.2⟩

/-- If `S` does not attack `T`, then the iterated reduct by `S` and `T` is the reduct by `S ∪ T`.

This generalizes Baumann, Brewka, Ulbricht (2022), Proposition 3.3(4), second part, which assumes
`S ∪ T` to be conflict-free; see `AF.IsConflictFree.reduct_reduct`. -/
theorem reduct_reduct (hST : ∀ b ∈ T, b ∉ S⁺_F) : (F ^ S) ^ T = F ^ (S ∪ T) := by
  -- Arguments outside both ranges on the left are outside the range of `S ∪ T`.
  have key : ∀ a, a ∉ S⊕_F → a ∉ T⊕_(F ^ S) → a ∉ (S ∪ T)⊕_F := by
    rintro a haS haT ((h | h) | ⟨b, hb | hb, hba⟩)
    · exact haS (.inl h)
    · exact haT (.inl h)
    · exact haS (.inr ⟨b, hb, hba⟩)
    · -- `b ∈ T` attacks `a`, also in the `S`-reduct, since `b` is not in the range of `S`.
      refine haT (.inr ⟨b, hb, hba, ?_, haS⟩)
      rintro (hbS | hbS)
      · exact haS (.inr ⟨b, hbS, hba⟩)
      · exact hST b hb hbS
  have hle : (F ^ S) ^ T ≤ F ^ (S ∪ T) := by
    refine ⟨fun a ha ↦ ⟨ha.1.1, key a ha.1.2 ha.2⟩, fun ⟨a, b⟩ hab ↦ ?_⟩
    exact ⟨hab.1.1, key a hab.1.2.1 hab.2.1, key b hab.1.2.2 hab.2.2⟩
  exact hle.antisymm reduct_union_le

end AF

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Basic

/-!
# Conflict-freeness, defense and admissibility

The basic building blocks of Dung's extension-based semantics.

## Main definitions

* `AF.IsConflictFree F S`: `S` is a set of arguments of `F` with no attacks among its members.
  Dung (1995), Definition 5.
* `AF.Defends F S a`: `S` defends `a`, i.e. attacks every attacker of `a`
  (Dung's "`a` is acceptable with respect to `S`"). Dung (1995), Definition 6(1).
* `AF.IsAdmissible F S`: `S` is conflict-free and defends each of its members.
  Dung (1995), Definition 6(2).
* `AF.defended F S` (`Γ_{F} S`): the characteristic function, the arguments of `F` defended by
  `S`.
* `fix_af F`: fixes `F` for a section, so that `S⁺`, `S⁻` and `Γ S` refer to it.
  Dung (1995), Definition 16.

## Main results

* `AF.IsConflictFree.isAdmissible_iff_subset_defended`: a conflict-free `S` is admissible iff
  `S ⊆ Γ(S)`. Dung (1995), Lemma 18.
* `AF.IsConflictFree.defended`: `Γ` preserves conflict-freeness.
* `AF.defended_mono`: `Γ` is monotone. Dung (1995), Lemma 19.
* `AF.fundamental_lemma`: adding a defended argument to an admissible set keeps it admissible.
  Dung (1995), Lemma 10.

## Implementation notes

`S ⊆ F.args` is part of conflict-freeness, so every semantics built on it only has sets of
arguments as extensions.


## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {S T : Set U} {a b : U}

/-! ### Definitions -/

/-- `S` is conflict-free in `F`: a set of arguments of `F` with no member attacking a member.
Dung (1995), Definition 5. -/
structure IsConflictFree (S : Set U) : Prop where
  /-- `S` is a set of arguments of `F`. -/
  subset_args : S ⊆ F.args
  /-- There are no `a`, `b` in `S` such that `a` attacks `b`. -/
  not_attacks : ∀ a ∈ S, ∀ b ∈ S, ¬F.Attacks a b

/-- `S` defends `a` in `F`: every attacker of `a` is attacked by `S`.
Dung (1995), Definition 6(1) ("`a` is acceptable with respect to `S`"), with "attacked by `S`"
as in Dung (1995), Remark 4.

Deviation: the paper requires `a ∈ F.args` and `S ⊆ F.args`; here `a` and `S` are arbitrary.
For `a ∈ F.args` and `S ⊆ F.args` the two agree. Outside, nothing changes in substance: only
arguments of `F` attack or are attacked, and `defended` adds `a ∈ F.args` back. -/
def Defends (S : Set U) (a : U) : Prop :=
  ∀ b, F.Attacks b a → b ∈ S⁺_F

/-- `S` is admissible in `F`: conflict-free, and it defends each of its members.
Dung (1995), Definition 6(2). -/
structure IsAdmissible (S : Set U) : Prop where
  /-- `S` is conflict-free. -/
  isConflictFree : F.IsConflictFree S
  /-- Each argument in `S` is acceptable with respect to `S`. -/
  defends : ∀ a ∈ S, F.Defends S a

/-- The characteristic function `Γ(S)`: the arguments of `F` defended by `S`.
Dung (1995), Definition 16 (written `F_AF` there).

Deviation: the paper defines `F_AF` on subsets of the arguments only; here `S` is any
`Set U`. For `S ⊆ F.args` the two agree, and the result is always a subset of `F.args`. -/
def defended (S : Set U) : Set U := {a ∈ F.args | F.Defends S a}

/-- `Γ_{F} S`: the characteristic function of `F` applied to `S`. -/
scoped notation:max "Γ_{" F "}" => AF.defended F

/-- `fix_af F` fixes the framework `F`, like "let F be an AF" in a paper: afterwards `S⁺`, `S⁻`
and `Γ S` stand for `S⁺_F`, `S⁻_F` and `Γ_{F} S`, until the end of the enclosing `section` or
`namespace` (or of the file, at top level). Needs `open AF`.

Only for developments about a single framework: `S⁺` always refers to `F`, also where another
framework such as `F ^ T` is meant. Theorem statements should use the explicit `S⁺_F`. Inside the
scope, `Γ` cannot be used as a variable name. -/
scoped macro "fix_af " F:term : command =>
  `(local postfix:max "⁺" => AF.attacked $F
    local postfix:max "⁻" => AF.attackers $F
    local notation "Γ" => AF.defended $F)

variable {F}

/-- Subsets of conflict-free sets are conflict-free. -/
theorem IsConflictFree.mono (hcf : F.IsConflictFree S) (hTS : T ⊆ S) : F.IsConflictFree T :=
  ⟨hTS.trans hcf.subset_args, fun a ha b hb ↦ hcf.not_attacks a (hTS ha) b (hTS hb)⟩

/-! ### Defense and the characteristic function -/

@[simp] theorem mem_defended : a ∈ Γ_{F} S ↔ a ∈ F.args ∧ F.Defends S a := Iff.rfl

/-- A larger set defends more. -/
theorem Defends.mono (hdef : F.Defends S a) (hST : S ⊆ T) : F.Defends T a :=
  fun b hba ↦ attacked_mono hST (hdef b hba)

theorem defended_subset_args (S : Set U) : Γ_{F} S ⊆ F.args := fun _ h ↦ h.1

/-- `Γ` is monotone. Dung (1995), Lemma 19. -/
theorem defended_mono (hST : S ⊆ T) : Γ_{F} S ⊆ Γ_{F} T :=
  fun _ ⟨ha, hdef⟩ ↦ ⟨ha, hdef.mono hST⟩

/-- `Γ` preserves conflict-freeness. -/
theorem IsConflictFree.defended (hcf : F.IsConflictFree S) : F.IsConflictFree (Γ_{F} S) := by
  refine ⟨defended_subset_args S, ?_⟩
  rintro a ⟨-, ha⟩ a' ⟨-, ha'⟩ haa'
  -- `a` attacks `a'`, and `a'` is acceptable, so some `b ∈ S` attacks `a`.
  obtain ⟨b, hbS, hba⟩ := ha' a haa'
  -- `a` is acceptable, so some `b' ∈ S` attacks `b`: a conflict inside `S`.
  obtain ⟨b', hb'S, hb'b⟩ := ha b hba
  exact hcf.not_attacks b' hb'S b hbS hb'b

/-! ### Admissibility -/

/-- The empty set is admissible. -/
theorem isAdmissible_empty : F.IsAdmissible ∅ := ⟨⟨empty_subset _, by simp⟩, by simp⟩

/-- A conflict-free set `S` is admissible iff `S ⊆ Γ(S)`. Dung (1995), Lemma 18.

The paper derives this from `IsConflictFree.defended` without saying how; we prove it directly
from Definition 6 instead. -/
theorem IsConflictFree.isAdmissible_iff_subset_defended (hcf : F.IsConflictFree S) :
    F.IsAdmissible S ↔ S ⊆ Γ_{F} S :=
  ⟨fun hadm _ ha ↦ ⟨hadm.isConflictFree.subset_args ha, hadm.defends _ ha⟩,
    fun h ↦ ⟨hcf, fun _ ha ↦ (h ha).2⟩⟩

/-! ### The Fundamental Lemma -/

/-- Let `S` be admissible and `a`, `a'` acceptable with respect to `S`. Then (1) `S ∪ {a}` is
admissible, and (2) `a'` is acceptable with respect to `S ∪ {a}`.
Dung (1995), Lemma 10 (Fundamental Lemma).

Deviation: the paper also assumes that `a'` is an argument; part (2) does not need it. -/
theorem fundamental_lemma {a' : U} (hadm : F.IsAdmissible S) (ha : a ∈ F.args)
    (hdef : F.Defends S a) (hdef' : F.Defends S a') :
    F.IsAdmissible (S ∪ {a}) ∧ F.Defends (S ∪ {a}) a' := by
  -- No member of `S` attacks `a`: `S` would counterattack it, a conflict inside `S`.
  have hnot : ∀ d ∈ S, ¬F.Attacks d a := fun d hd hda ↦
    let ⟨e, he, hed⟩ := hdef d hda
    hadm.isConflictFree.not_attacks e he d hd hed
  -- (1) `S ∪ {a}` is conflict-free.
  have hcf : F.IsConflictFree (S ∪ {a}) := by
    refine ⟨union_subset hadm.isConflictFree.subset_args (singleton_subset_iff.2 ha), ?_⟩
    rintro b (hb | rfl) c (hc | rfl) hbc
    · exact hadm.isConflictFree.not_attacks b hb c hc hbc
    · exact hnot b hb hbc
    · obtain ⟨d, hd, hdb⟩ := hadm.defends c hc b hbc
      exact hnot d hd hdb
    · obtain ⟨d, hd, hdb⟩ := hdef c hbc
      exact hnot d hd hdb
  -- (1) `S ∪ {a}` defends its members, and (2) it defends `a'`: supersets defend more.
  refine ⟨⟨hcf, ?_⟩, hdef'.mono subset_union_left⟩
  rintro b (hb | rfl)
  · exact (hadm.defends b hb).mono subset_union_left
  · exact hdef.mono subset_union_left

end AF

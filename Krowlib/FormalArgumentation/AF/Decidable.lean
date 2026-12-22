/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Reduct
public import Krowlib.FormalArgumentation.AF.Semantics.Eager
public import Krowlib.FormalArgumentation.AF.Semantics.Stage
public import Krowlib.FormalArgumentation.AF.Semantics.StronglyAdmissible
public import Mathlib.Data.Fintype.Powerset

/-!
# Checking finite argumentation frameworks with `decide`

A notation for concrete finite AFs, and `Decidable` instances for the semantics. With them,
statements such as "`{0}` is a preferred extension of `F`" are proved by `decide`.

## Main definitions

* Scoped notation `AF(A, R)`: the AF with arguments `A` and attacks `R`, as `F = (A, R)` in papers.
* `AF.decidableIsConflictFree`, `AF.decidableIsAdmissible`, `AF.decidableIsComplete`,
  `AF.decidableIsStable`, `AF.decidableIsPreferred`, `AF.decidableIsGrounded`,
  `AF.decidableIsSemiStable`, `AF.decidableIsNaive`, `AF.decidableIsStage`,
  `AF.decidableIsIdeal`, `AF.decidableIsEager`, `AF.decidableIsStronglyAdmissible`: the semantics
  are decidable for finite AFs.
* `AF.decidableForallSet`, `AF.decidableExistsSet`: over a finite universe, statements about all
  sets of arguments and the existence of a set of arguments are decidable.

## Implementation notes

* The definitions of the semantics stay as they are. The instances only say how to compute them.
* Named examples are declared with `abbrev`, not `def`, so that `decide` finds the instances:
  `abbrev F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 2)})`.
* `AF(A, R)` proves `R ⊆ A × A` itself. This works if `A` and `R` list their elements, as in
  `AF({a, b}, {(a, b)})`; otherwise use the constructor `AF.mk` and give the proof.
* The instances for `AF(A, R)` search a list (`IsListed`). With Mathlib's instances for `{a, b, c}`,
  statements about all extensions exceed Lean's size limit for instances.
* A statement about every set `E : Set (Fin n)`, such as "`{1, 3}` is the only semi-stable
  extension", is proved by `decide +revert`, which first generalizes `E`.
* The instances for equality, inclusion and maximality of sets and for quantifiers over sets are
  not specific to AFs. They are `scoped`, so that they do not affect files outside this namespace.
* Restrictions, reducts and unions of decidable frameworks are decidable, so `decide` also works
  for `F ↓ S`, `F ^ S` and `F ⊔ G`.
* The instances for grounded, preferred, semi-stable, naive, stage, ideal, eager and strongly
  admissible sets go through all sets of arguments, so their running time grows exponentially. With
  default options `decide` works for about 6 arguments and `decide +kernel` for about 10.
  `native_decide` is not used, since it also trusts the compiler.
-/

@[expose] public section

open Set

namespace AF

/-! ### Frameworks as pairs `(A, R)` -/

/-- `AF(A, R)`: the framework with arguments `A` and attacks `R`, for example
`AF({a, b, c}, {(a, b), (b, c)})`. That attacks only hold between arguments is proved
automatically. -/
scoped macro "AF(" A:term ", " R:term ")" : term =>
  -- Check for each listed attack that both of its arguments are listed.
  `(AF.mk $A $R (by first
    | (simp [Set.insert_subset_iff]; done)
    | fail "AF(A, R): could not prove R ⊆ A × A. Does every attack in R only use arguments in A?"))

section Pair

/-- `IsListed S l`: the set `S` consists of the elements of the list `l`. Lean finds `l` for a set
written out as `{a, b, c}`. Helper for deciding the arguments and attacks of `AF(A, R)`. -/
class IsListed {α : Type*} (S : Set α) (l : outParam (List α)) : Prop where
  /-- `S` and `l` have the same elements. -/
  mem_iff : ∀ a, a ∈ S ↔ a ∈ l

/-- The empty set is given by the empty list. -/
instance {α : Type*} : IsListed (∅ : Set α) [] := ⟨by simp⟩

/-- `{a}` is given by the list `[a]`. -/
instance {α : Type*} (a : α) : IsListed {a} [a] := ⟨by simp⟩

/-- Adding an element to a set adds it to the list. -/
instance {α : Type*} (a : α) (S : Set α) (l : List α) [h : IsListed S l] :
    IsListed (insert a S) (a :: l) := ⟨by simp [h.mem_iff]⟩

variable {U : Type*} {A : Set U} {R : Set (U × U)} {h : R ⊆ A ×ˢ A}

/-- `a` attacks `b` in `(A, R)` iff the pair `(a, b)` is in `R`. -/
@[simp] theorem mk_attacks {a b : U} : (AF.mk A R h).Attacks a b ↔ (a, b) ∈ R := Iff.rfl

-- Searching a list needs decidable equality.
variable [DecidableEq U]

/-- The arguments of `(A, R)` are decidable by searching the list of elements of `A`. -/
instance {l : List U} [hA : IsListed A l] : DecidablePred (· ∈ (AF.mk A R h).args) :=
  fun a ↦ decidable_of_iff (a ∈ l) (hA.mem_iff a).symm

/-- The attacks of `(A, R)` are decidable by searching the list of elements of `R`. -/
instance {l : List (U × U)} [hR : IsListed R l] : DecidableRel (AF.mk A R h).Attacks :=
  fun a b ↦ decidable_of_iff ((a, b) ∈ l) (hR.mem_iff (a, b)).symm

end Pair

/-! ### Statements about sets

Over a finite universe every set is finite, so all sets can be enumerated. The instances are active
in the namespace `AF` and after `open AF`. -/

section Set

variable {U : Type*} [Fintype U]

/-- Equality of two sets with decidable membership is decidable: compare them on every element. -/
scoped instance decidableSetEq {S T : Set U} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] :
    Decidable (S = T) :=
  -- Two sets are equal iff they have the same elements.
  decidable_of_iff (∀ a, a ∈ S ↔ a ∈ T) Set.ext_iff.symm

/-- Inclusion of two sets with decidable membership is decidable: check every element. -/
scoped instance decidableSetSubset {S T : Set U} [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ T)] : Decidable (S ⊆ T) :=
  -- This is the definition of `S ⊆ T`.
  inferInstanceAs (Decidable (∀ a, a ∈ S → a ∈ T))

-- Enumerating the finite sets needs decidable equality.
variable [DecidableEq U] {P : Set U → Prop} [∀ T : Finset U, Decidable (P T)]

/-- A statement about all sets is decidable: check every finite set. -/
scoped instance decidableForallSet : Decidable (∀ S, P S) :=
  -- Every set over a finite universe is a finite set.
  decidable_of_iff (∀ T : Finset U, P T)
    ⟨fun h S ↦ by lift S to Finset U using S.toFinite; exact h S, fun h T ↦ h T⟩

/-- The existence of a set with a decidable property is decidable: search the finite sets. -/
scoped instance decidableExistsSet : Decidable (∃ S, P S) :=
  -- Every set over a finite universe is a finite set.
  decidable_of_iff (∃ T : Finset U, P T)
    ⟨fun ⟨T, h⟩ ↦ ⟨T, h⟩, fun ⟨S, h⟩ ↦ by lift S to Finset U using S.toFinite; exact ⟨S, h⟩⟩

/-- Being a maximal set with a decidable property is decidable: compare with every set. -/
scoped instance decidableMaximal {S : Set U} [DecidablePred (· ∈ S)] [Decidable (P S)] :
    Decidable (Maximal P S) :=
  -- This is the definition of `Maximal`.
  inferInstanceAs (Decidable (P S ∧ ∀ T, P T → S ⊆ T → T ⊆ S))

/-- Being a set with a decidable property and maximal image under `f`, such as its range, is
decidable: compare with the image of every set. -/
scoped instance decidableMaximalFor {f : Set U → Set U} {S : Set U} [DecidablePred (· ∈ f S)]
    [∀ T : Finset U, DecidablePred (· ∈ f T)] [Decidable (P S)] : Decidable (MaximalFor P f S) :=
  -- This is the definition of `MaximalFor`.
  inferInstanceAs (Decidable (P S ∧ ∀ T, P T → f S ⊆ f T → f T ⊆ f S))

end Set

/-! ### Restriction, reduct and union

For a finite universe, decidable arguments and attacks, and a set `S` with decidable membership. -/

section Decidable

variable {U : Type*} [Fintype U] (F G : AF U) [DecidablePred (· ∈ F.args)]
  [DecidableRel F.Attacks] [DecidablePred (· ∈ G.args)] [DecidableRel G.Attacks]
  (S : Set U) [DecidablePred (· ∈ S)]

omit [DecidablePred (· ∈ F.args)] in
/-- Being attacked by `S` is decidable: search for an attacker in `S`. -/
instance : DecidablePred (· ∈ S⁺_F) :=
  fun a ↦ inferInstanceAs (Decidable (∃ b, b ∈ S ∧ F.Attacks b a))

omit [DecidablePred (· ∈ F.args)] in
/-- Attacking `S` is decidable: search for an attacked member of `S`. -/
instance : DecidablePred (· ∈ S⁻_F) :=
  fun a ↦ inferInstanceAs (Decidable (∃ b, b ∈ S ∧ F.Attacks a b))

omit [DecidablePred (· ∈ F.args)] in
/-- Being in the range of `S` is decidable. -/
instance : DecidablePred (· ∈ S⊕_F) :=
  fun a ↦ inferInstanceAs (Decidable (a ∈ S ∨ a ∈ S⁺_F))

omit [Fintype U] [DecidableRel F.Attacks] in
/-- Being an argument of the restriction `F ↓ S` is decidable. -/
instance : DecidablePred (· ∈ (F ↓ S).args) :=
  fun a ↦ inferInstanceAs (Decidable (a ∈ F.args ∧ a ∈ S))

omit [Fintype U] [DecidablePred (· ∈ F.args)] in
/-- The attacks of the restriction `F ↓ S` are decidable. -/
instance : DecidableRel (F ↓ S).Attacks :=
  fun a b ↦ inferInstanceAs (Decidable (F.Attacks a b ∧ a ∈ S ∧ b ∈ S))

/-- Being an argument of the reduct `F ^ S` is decidable. -/
instance : DecidablePred (· ∈ (F ^ S).args) :=
  -- The reduct is the restriction to the arguments outside the range of `S`.
  inferInstanceAs (DecidablePred (· ∈ (F ↓ (S⊕_F)ᶜ).args))

omit [DecidablePred (· ∈ F.args)] in
/-- The attacks of the reduct `F ^ S` are decidable. -/
instance : DecidableRel (F ^ S).Attacks :=
  -- The reduct is the restriction to the arguments outside the range of `S`.
  inferInstanceAs (DecidableRel (F ↓ (S⊕_F)ᶜ).Attacks)

omit [Fintype U] [DecidableRel F.Attacks] [DecidableRel G.Attacks] in
/-- Being an argument of the union `F ⊔ G` is decidable. -/
instance : DecidablePred (· ∈ (F ⊔ G).args) :=
  fun a ↦ inferInstanceAs (Decidable (a ∈ F.args ∨ a ∈ G.args))

omit [Fintype U] [DecidablePred (· ∈ F.args)] [DecidablePred (· ∈ G.args)] in
/-- The attacks of the union `F ⊔ G` are decidable. -/
instance : DecidableRel (F ⊔ G).Attacks :=
  fun a b ↦ inferInstanceAs (Decidable (F.Attacks a b ∨ G.Attacks a b))

/-! ### Semantics -/

omit [DecidablePred (· ∈ F.args)] in
/-- Defense of an argument is decidable: check every attacker. -/
instance decidableDefends (a : U) : Decidable (F.Defends S a) :=
  inferInstanceAs (Decidable (∀ b, F.Attacks b a → b ∈ S⁺_F))

/-- Being defended by `S` is decidable. -/
instance : DecidablePred (· ∈ Γ_{F} S) :=
  fun a ↦ inferInstanceAs (Decidable (a ∈ F.args ∧ F.Defends S a))

/-- Conflict-freeness is decidable. -/
instance decidableIsConflictFree : Decidable (F.IsConflictFree S) :=
  decidable_of_iff ((∀ a ∈ S, a ∈ F.args) ∧ ∀ a ∈ S, ∀ b ∈ S, ¬F.Attacks a b)
    -- The two parts are the fields of the structure.
    ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Admissibility is decidable. -/
instance decidableIsAdmissible : Decidable (F.IsAdmissible S) :=
  decidable_of_iff (F.IsConflictFree S ∧ ∀ a ∈ S, F.Defends S a)
    -- The two parts are the fields of the structure.
    ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Being a complete extension is decidable. -/
instance decidableIsComplete : Decidable (F.IsComplete S) :=
  decidable_of_iff (F.IsAdmissible S ∧ ∀ a ∈ F.args, F.Defends S a → a ∈ S)
    -- The two parts are the fields of the structure.
    ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Being a stable extension is decidable. -/
instance decidableIsStable : Decidable (F.IsStable S) :=
  decidable_of_iff (F.IsConflictFree S ∧ ∀ a ∈ F.args, a ∉ S → a ∈ S⁺_F)
    -- The two parts are the fields of the structure.
    ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

-- Enumerating the finite sets needs decidable equality.
variable [DecidableEq U]

/-- Being a preferred extension is decidable: compare with every set. -/
instance decidableIsPreferred : Decidable (F.IsPreferred S) :=
  inferInstanceAs (Decidable (Maximal F.IsAdmissible S))

/-- Being the grounded extension is decidable: compare with every fixed point of `Γ`. -/
instance decidableIsGrounded : Decidable (F.IsGrounded S) :=
  inferInstanceAs (Decidable (S = Γ_{F} S ∧ ∀ T, T = Γ_{F} T → S ⊆ T))

/-- Being a semi-stable extension is decidable: compare with the range of every set. -/
instance decidableIsSemiStable : Decidable (F.IsSemiStable S) :=
  inferInstanceAs (Decidable (MaximalFor F.IsComplete F.range S))

/-- Being a naive extension is decidable: compare with every set. -/
instance decidableIsNaive : Decidable (F.IsNaive S) :=
  inferInstanceAs (Decidable (Maximal F.IsConflictFree S))

/-- Being a stage extension is decidable: compare with the range of every set. -/
instance decidableIsStage : Decidable (F.IsStage S) :=
  inferInstanceAs (Decidable (MaximalFor F.IsConflictFree F.range S))

/-- Being the ideal extension is decidable: compare with every set. -/
instance decidableIsIdeal : Decidable (F.IsIdeal S) :=
  inferInstanceAs (Decidable (Maximal (fun T ↦ F.IsAdmissible T ∧
    ∀ P, F.IsPreferred P → T ⊆ P) S))

/-- Being an eager extension is decidable: compare with every set. -/
instance decidableIsEager : Decidable (F.IsEager S) :=
  inferInstanceAs (Decidable (Maximal (fun T ↦ F.IsAdmissible T ∧
    ∀ P, F.IsSemiStable P → T ⊆ P) S))

/-- Strong admissibility is decidable: check whether `S` is the grounded extension of the
restriction of `F` to `S` and the attackers of `S`. -/
instance decidableIsStronglyAdmissible : Decidable (F.IsStronglyAdmissible S) :=
  decidable_of_iff ((F ↓ S ∪ S⁻_F).IsGrounded S) isStronglyAdmissible_iff_isGrounded_restrict.symm

end Decidable

end AF

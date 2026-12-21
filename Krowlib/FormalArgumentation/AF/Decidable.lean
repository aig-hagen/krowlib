/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Eager
public import Krowlib.FormalArgumentation.AF.Semantics.Stage
public import Krowlib.FormalArgumentation.AF.Semantics.StronglyAdmissible
public import Mathlib.Data.Fintype.Powerset

/-!
# Checking finite argumentation frameworks with `decide`

A constructor for concrete finite AFs, and `Decidable` instances for the semantics. With them,
statements such as "`{0}` is a preferred extension of `F`" are proved by `decide`.

## Main definitions

* `AF.ofList n atts`: the AF with arguments `0, …, n - 1` and the attacks in the list `atts`.
* `AF.decidableIsConflictFree`, `AF.decidableIsAdmissible`, `AF.decidableIsComplete`,
  `AF.decidableIsStable`, `AF.decidableIsPreferred`, `AF.decidableIsGrounded`,
  `AF.decidableIsSemiStable`, `AF.decidableIsNaive`, `AF.decidableIsStage`,
  `AF.decidableIsIdeal`, `AF.decidableIsEager`, `AF.decidableIsStronglyAdmissible`: the semantics
  are decidable for finite AFs.

## Main results

* `AF.isPreferred_iff_forall_finset`, `AF.isGrounded_iff_forall_finset`,
  `AF.isSemiStable_iff_forall_finset`, `AF.isNaive_iff_forall_finset`,
  `AF.isStage_iff_forall_finset`, `AF.isIdeal_iff_forall_finset`,
  `AF.isEager_iff_forall_finset`: over a finite universe it is enough to compare with finite sets,
  which can be enumerated.

## Implementation notes

* The definitions of the semantics stay as they are. The instances only say how to compute them.
* Named examples are declared with `abbrev`, not `def`, so that `decide` finds the instances:
  `abbrev F : AF (Fin 3) := .ofList 3 [(0, 1), (1, 2)]`.
* A statement about every set `E : Set (Fin n)`, such as "`{1, 3}` is the only semi-stable
  extension", is first turned into one about finite sets: `lift E to Finset (Fin n) using
  E.toFinite`, then `norm_cast`, `revert E` and `decide`.
* The instances for grounded, preferred, semi-stable, naive, stage, ideal, eager and strongly
  admissible sets go through all sets of arguments, so their running time grows exponentially. With
  default options `decide` works for about 6 arguments; larger examples need a higher
  `maxRecDepth`. `native_decide` is not used, since it also trusts the compiler.
-/

@[expose] public section

open Set

namespace AF

/-! ### Frameworks from a list of attacks -/

/-- The AF with arguments `0, …, n - 1` and the attacks in the list `atts`. -/
def ofList (n : ℕ) (atts : List (Fin n × Fin n)) : AF (Fin n) where
  args := univ
  att := {p | p ∈ atts}
  -- Every element of `Fin n` is an argument.
  att_subset := by simp

section OfList

variable {n : ℕ} {atts : List (Fin n × Fin n)} {a b : Fin n}

/-- Every element of `Fin n` is an argument of `ofList n atts`. -/
@[simp] theorem ofList_args : (ofList n atts).args = univ := rfl

/-- `a` attacks `b` in `ofList n atts` iff the pair `(a, b)` is in the list. -/
@[simp] theorem ofList_attacks : (ofList n atts).Attacks a b ↔ (a, b) ∈ atts := Iff.rfl

/-- Being an argument of `ofList n atts` is decidable: it always holds. -/
instance : DecidablePred (· ∈ (ofList n atts).args) := fun _ ↦ .isTrue trivial

/-- The attacks of `ofList n atts` are decidable by searching the list. -/
instance : DecidableRel (ofList n atts).Attacks :=
  fun a b ↦ inferInstanceAs (Decidable ((a, b) ∈ atts))

end OfList

/-! ### Comparing with finite sets only -/

section Finset

variable {U : Type*} [Finite U] {F : AF U} {E : Set U}

/-- Over a finite universe, `E` is preferred iff it is admissible and contains every admissible
finite set that contains `E`. Used to decide `IsPreferred`. -/
theorem isPreferred_iff_forall_finset :
    F.IsPreferred E ↔
      F.IsAdmissible E ∧ ∀ T : Finset U, F.IsAdmissible T → E ⊆ T → (T : Set U) ⊆ E := by
  constructor
  · -- "⇒": a finite set is in particular a set.
    intro hpr
    exact ⟨hpr.isAdmissible, fun T hT hET ↦ hpr.2 hT hET⟩
  · -- "⇐": every set over a finite universe is a finite set.
    rintro ⟨hadm, hmax⟩
    refine ⟨hadm, fun T hT hET ↦ ?_⟩
    lift T to Finset U using T.toFinite
    exact hmax T hT hET

/-- Over a finite universe, `E` is grounded iff it is complete and contained in every complete
finite set. Used to decide `IsGrounded`. -/
theorem isGrounded_iff_forall_finset :
    F.IsGrounded E ↔ F.IsComplete E ∧ ∀ T : Finset U, F.IsComplete T → E ⊆ T := by
  constructor
  · -- "⇒": the grounded extension is the least complete extension (Dung 1995, Theorem 25(2)).
    intro hgr
    exact ⟨hgr.isComplete, fun T hT ↦ hgr.subset_of_isComplete hT⟩
  · -- "⇐": take the grounded extension `G`, which is a finite set.
    rintro ⟨hco, hmin⟩
    obtain ⟨G, hgr⟩ := F.exists_isGrounded
    lift G to Finset U using G.toFinite
    -- `E` and `G` contain each other, so they are equal.
    have hEG : E = G := (hmin G hgr.isComplete).antisymm (hgr.subset_of_isComplete hco)
    rwa [hEG]

/-- Over a finite universe, `E` is semi-stable iff it is complete and its range contains the range
of every complete finite set whose range contains that of `E`. Used to decide `IsSemiStable`. -/
theorem isSemiStable_iff_forall_finset :
    F.IsSemiStable E ↔
      F.IsComplete E ∧ ∀ T : Finset U, F.IsComplete T → E⊕_F ⊆ (T : Set U)⊕_F →
        (T : Set U)⊕_F ⊆ E⊕_F := by
  constructor
  · -- "⇒": a finite set is in particular a set.
    intro hss
    exact ⟨hss.isComplete, fun T hT hET ↦ hss.2 hT hET⟩
  · -- "⇐": every set over a finite universe is a finite set.
    rintro ⟨hco, hmax⟩
    refine ⟨hco, fun T hT hET ↦ ?_⟩
    lift T to Finset U using T.toFinite
    exact hmax T hT hET

/-- Over a finite universe, `E` is naive iff it is conflict-free and contains every conflict-free
finite set that contains `E`. Used to decide `IsNaive`. -/
theorem isNaive_iff_forall_finset :
    F.IsNaive E ↔
      F.IsConflictFree E ∧ ∀ T : Finset U, F.IsConflictFree T → E ⊆ T → (T : Set U) ⊆ E := by
  constructor
  · -- "⇒": a finite set is in particular a set.
    intro hna
    exact ⟨hna.isConflictFree, fun T hT hET ↦ hna.2 hT hET⟩
  · -- "⇐": every set over a finite universe is a finite set.
    rintro ⟨hcf, hmax⟩
    refine ⟨hcf, fun T hT hET ↦ ?_⟩
    lift T to Finset U using T.toFinite
    exact hmax T hT hET

/-- Over a finite universe, `E` is a stage extension iff it is conflict-free and its range contains
the range of every conflict-free finite set whose range contains that of `E`. Used to decide
`IsStage`. -/
theorem isStage_iff_forall_finset :
    F.IsStage E ↔
      F.IsConflictFree E ∧ ∀ T : Finset U, F.IsConflictFree T → E⊕_F ⊆ (T : Set U)⊕_F →
        (T : Set U)⊕_F ⊆ E⊕_F := by
  constructor
  · -- "⇒": a finite set is in particular a set.
    intro hstg
    exact ⟨hstg.isConflictFree, fun T hT hET ↦ hstg.2 hT hET⟩
  · -- "⇐": every set over a finite universe is a finite set.
    rintro ⟨hcf, hmax⟩
    refine ⟨hcf, fun T hT hET ↦ ?_⟩
    lift T to Finset U using T.toFinite
    exact hmax T hT hET

/-- Over a finite universe, `E` is ideal iff it is admissible, contained in every preferred finite
set, and contains every admissible finite set with this property that contains `E`. Used to decide
`IsIdeal`. -/
theorem isIdeal_iff_forall_finset :
    F.IsIdeal E ↔
      (F.IsAdmissible E ∧ ∀ P : Finset U, F.IsPreferred P → E ⊆ P) ∧
        ∀ T : Finset U, F.IsAdmissible T → E ⊆ T →
          (∀ P : Finset U, F.IsPreferred P → (T : Set U) ⊆ P) → (T : Set U) ⊆ E := by
  -- It is enough to check the preferred finite sets, since every set over a finite universe is
  -- finite.
  have hfin : ∀ S : Set U,
      (∀ P, F.IsPreferred P → S ⊆ P) ↔ ∀ P : Finset U, F.IsPreferred P → S ⊆ P := by
    refine fun S ↦ ⟨fun h P ↦ h P, fun h P hP ↦ ?_⟩
    lift P to Finset U using P.toFinite
    exact h P hP
  constructor
  · -- "⇒": a finite set is in particular a set.
    intro hE
    exact ⟨⟨hE.isAdmissible, (hfin E).1 hE.prop.2⟩,
      fun T hT hET hTP ↦ hE.le_of_ge ⟨hT, (hfin T).2 hTP⟩ hET⟩
  · -- "⇐": every set over a finite universe is a finite set.
    rintro ⟨⟨hadm, hsub⟩, hmax⟩
    refine ⟨⟨hadm, (hfin E).2 hsub⟩, fun T hT hET ↦ ?_⟩
    lift T to Finset U using T.toFinite
    exact hmax T hT.1 hET ((hfin T).1 hT.2)

/-- Over a finite universe, `E` is eager iff it is admissible, contained in every semi-stable finite
set, and contains every admissible finite set with this property that contains `E`. Used to decide
`IsEager`. -/
theorem isEager_iff_forall_finset :
    F.IsEager E ↔
      (F.IsAdmissible E ∧ ∀ P : Finset U, F.IsSemiStable P → E ⊆ P) ∧
        ∀ T : Finset U, F.IsAdmissible T → E ⊆ T →
          (∀ P : Finset U, F.IsSemiStable P → (T : Set U) ⊆ P) → (T : Set U) ⊆ E := by
  -- It is enough to check the semi-stable finite sets, since every set over a finite universe is
  -- finite.
  have hfin : ∀ S : Set U,
      (∀ P, F.IsSemiStable P → S ⊆ P) ↔ ∀ P : Finset U, F.IsSemiStable P → S ⊆ P := by
    refine fun S ↦ ⟨fun h P ↦ h P, fun h P hP ↦ ?_⟩
    lift P to Finset U using P.toFinite
    exact h P hP
  constructor
  · -- "⇒": a finite set is in particular a set.
    intro hE
    exact ⟨⟨hE.isAdmissible, (hfin E).1 hE.prop.2⟩,
      fun T hT hET hTP ↦ hE.le_of_ge ⟨hT, (hfin T).2 hTP⟩ hET⟩
  · -- "⇐": every set over a finite universe is a finite set.
    rintro ⟨⟨hadm, hsub⟩, hmax⟩
    refine ⟨⟨hadm, (hfin E).2 hsub⟩, fun T hT hET ↦ ?_⟩
    lift T to Finset U using T.toFinite
    exact hmax T hT.1 hET ((hfin T).1 hT.2)

end Finset

/-! ### Decidable instances

For a finite universe, decidable arguments and attacks, and a set `S` with decidable membership. -/

section Decidable

variable {U : Type*} [Fintype U] (F : AF U) [DecidablePred (· ∈ F.args)] [DecidableRel F.Attacks]
  (S : Set U) [DecidablePred (· ∈ S)]

omit [DecidablePred (· ∈ F.args)] in
/-- Being attacked by `S` is decidable: search for an attacker in `S`. -/
instance : DecidablePred (· ∈ S⁺_F) :=
  fun a ↦ inferInstanceAs (Decidable (∃ b, b ∈ S ∧ F.Attacks b a))

omit [DecidablePred (· ∈ F.args)] in
/-- Being in the range of `S` is decidable. -/
instance : DecidablePred (· ∈ S⊕_F) :=
  fun a ↦ inferInstanceAs (Decidable (a ∈ S ∨ a ∈ S⁺_F))

omit [DecidablePred (· ∈ F.args)] in
/-- Defense of an argument is decidable: check every attacker. -/
instance decidableDefends (a : U) : Decidable (F.Defends S a) :=
  inferInstanceAs (Decidable (∀ b, F.Attacks b a → b ∈ S⁺_F))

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

-- Membership in a finite set needs decidable equality.
variable [DecidableEq U]

/-- Being a preferred extension is decidable: compare with every finite set. -/
instance decidableIsPreferred : Decidable (F.IsPreferred S) :=
  decidable_of_iff (F.IsAdmissible S ∧ ∀ T : Finset U, F.IsAdmissible T →
    (∀ a ∈ S, a ∈ (T : Set U)) → ∀ a ∈ (T : Set U), a ∈ S) isPreferred_iff_forall_finset.symm

/-- Being the grounded extension is decidable: compare with every finite set. -/
instance decidableIsGrounded : Decidable (F.IsGrounded S) :=
  decidable_of_iff (F.IsComplete S ∧ ∀ T : Finset U, F.IsComplete T → ∀ a ∈ S, a ∈ (T : Set U))
    isGrounded_iff_forall_finset.symm

/-- Being a semi-stable extension is decidable: compare with the range of every finite set. -/
instance decidableIsSemiStable : Decidable (F.IsSemiStable S) :=
  decidable_of_iff (F.IsComplete S ∧ ∀ T : Finset U, F.IsComplete T →
    (∀ a ∈ S⊕_F, a ∈ (T : Set U)⊕_F) → ∀ a ∈ (T : Set U)⊕_F, a ∈ S⊕_F)
    isSemiStable_iff_forall_finset.symm

/-- Being a naive extension is decidable: compare with every finite set. -/
instance decidableIsNaive : Decidable (F.IsNaive S) :=
  decidable_of_iff (F.IsConflictFree S ∧ ∀ T : Finset U, F.IsConflictFree T →
    (∀ a ∈ S, a ∈ (T : Set U)) → ∀ a ∈ (T : Set U), a ∈ S) isNaive_iff_forall_finset.symm

/-- Being a stage extension is decidable: compare with the range of every finite set. -/
instance decidableIsStage : Decidable (F.IsStage S) :=
  decidable_of_iff (F.IsConflictFree S ∧ ∀ T : Finset U, F.IsConflictFree T →
    (∀ a ∈ S⊕_F, a ∈ (T : Set U)⊕_F) → ∀ a ∈ (T : Set U)⊕_F, a ∈ S⊕_F)
    isStage_iff_forall_finset.symm

/-- Being contained in every preferred finite set is decidable. Used to decide `IsIdeal`. -/
instance : Decidable (∀ P : Finset U, F.IsPreferred P → ∀ a ∈ S, a ∈ (P : Set U)) := inferInstance

/-- Being the ideal extension is decidable: compare with every finite set. -/
instance decidableIsIdeal : Decidable (F.IsIdeal S) :=
  decidable_of_iff ((F.IsAdmissible S ∧
      ∀ P : Finset U, F.IsPreferred P → ∀ a ∈ S, a ∈ (P : Set U)) ∧
    ∀ T : Finset U, F.IsAdmissible T → (∀ a ∈ S, a ∈ (T : Set U)) →
      (∀ P : Finset U, F.IsPreferred P → ∀ a ∈ (T : Set U), a ∈ (P : Set U)) →
        ∀ a ∈ (T : Set U), a ∈ S)
    isIdeal_iff_forall_finset.symm

/-- Being contained in every semi-stable finite set is decidable. Used to decide `IsEager`. -/
instance : Decidable (∀ P : Finset U, F.IsSemiStable P → ∀ a ∈ S, a ∈ (P : Set U)) := inferInstance

/-- Being an eager extension is decidable: compare with every finite set. -/
instance decidableIsEager : Decidable (F.IsEager S) :=
  decidable_of_iff ((F.IsAdmissible S ∧
      ∀ P : Finset U, F.IsSemiStable P → ∀ a ∈ S, a ∈ (P : Set U)) ∧
    ∀ T : Finset U, F.IsAdmissible T → (∀ a ∈ S, a ∈ (T : Set U)) →
      (∀ P : Finset U, F.IsSemiStable P → ∀ a ∈ (T : Set U), a ∈ (P : Set U)) →
        ∀ a ∈ (T : Set U), a ∈ S)
    isEager_iff_forall_finset.symm

/-- Strong admissibility is decidable: check whether `S` is the grounded extension of the
restriction of `F` to `S` and the attackers of `S`. -/
instance decidableIsStronglyAdmissible : Decidable (F.IsStronglyAdmissible S) :=
  -- An argument of the restriction is an argument of `F` that is in `S` or attacks some member.
  letI : DecidablePred (· ∈ (F ↓ S ∪ S⁻_F).args) := fun a ↦
    inferInstanceAs (Decidable (a ∈ F.args ∧ (a ∈ S ∨ ∃ b, b ∈ S ∧ F.Attacks a b)))
  -- An attack of the restriction is an attack of `F` between such arguments.
  letI : DecidableRel (F ↓ S ∪ S⁻_F).Attacks := fun a b ↦
    inferInstanceAs (Decidable (F.Attacks a b ∧ (a ∈ S ∨ ∃ c, c ∈ S ∧ F.Attacks a c) ∧
      (b ∈ S ∨ ∃ c, c ∈ S ∧ F.Attacks b c)))
  decidable_of_iff ((F ↓ S ∪ S⁻_F).IsGrounded S) isStronglyAdmissible_iff_isGrounded_restrict.symm

end Decidable

end AF

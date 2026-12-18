/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.ALC.Types
public import Mathlib.Data.Finset.Union

/-!
# Decidability of ALC

Satisfiability of ALC concepts with respect to finite TBoxes is decidable, by type elimination:
start with all types over the subconcepts, and repeatedly remove the types that require a successor
for which no type is left. The concept is satisfiable iff a type containing it survives.
Baader, Horrocks, Lutz, Sattler (2017), Chapter 5.

## Main definitions

* `ALC.Concept.subconceptFinset C`, `ALC.closure T C`: the subconcepts as computable finite sets.
* `ALC.types T S`: all types over `S` for the TBox `T`.
* `ALC.eliminate S 𝒯`: the types that survive the elimination, starting from `𝒯`.

## Main results

* `ALC.satisfiableWrt_iff_exists_eliminate`: type elimination is correct.
* `ALC.decidableSatisfiableWrt`: satisfiability with respect to a finite TBox is decidable.
* `ALC.decidableEntailsGCI`: subsumption with respect to a finite TBox is decidable.
* `ALC.decidableConsistent`: consistency of a finite TBox is decidable.

## Implementation notes

* The instances are executable: no definition here is `noncomputable`. The axiom
  `Classical.choice` appears in `#print axioms` only through the correctness proofs, which the
  compiler erases.
* Type elimination runs in exponential time, since there are at most `2 ^ n` types for `n`
  subconcepts and each round removes at least one. This is argued informally only. All subsets of
  the subconcepts are enumerated, so the procedure is usable for very small inputs only.
* `eliminate` is defined by well-founded recursion and does not reduce in the kernel; evaluate the
  instances with `#eval` or `#guard`, not with `decide`.

## References

* F. Baader, I. Horrocks, C. Lutz, U. Sattler, *An Introduction to Description Logic*, Cambridge
  University Press (2017), Chapter 5.
-/

@[expose] public section

namespace ALC

open DL

universe u₁ u₂ u₃ v

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {R : Type v}

/-! ### The subconcepts as a finite set -/

section Subconcepts

variable [DecidableEq NC] [DecidableEq R] [DecidableEq NI]

/-- The subconcepts of a concept as a computable finite set. -/
def Concept.subconceptFinset : Concept NC R NI → Finset (Concept NC R NI)
  | .atom A => {.atom A}
  | .top => {⊤}
  | .bot => {⊥}
  | .not C => insert (∼C) C.subconceptFinset
  | .inf C D => insert (C ⊓ D) (C.subconceptFinset ∪ D.subconceptFinset)
  | .sup C D => insert (C ⊔ D) (C.subconceptFinset ∪ D.subconceptFinset)
  | .ex r C => insert (∃[r] C) C.subconceptFinset
  | .all r C => insert (∀[r] C) C.subconceptFinset

/-- `subconceptFinset` computes the set of subconcepts. -/
@[simp] theorem Concept.coe_subconceptFinset (C : Concept NC R NI) :
    (C.subconceptFinset : Set (Concept NC R NI)) = C.subconcepts := by
  -- Induction on `C`: the two definitions agree case by case.
  induction C using Concept.rec with
  | atom | top | bot => exact Finset.coe_singleton _
  | not C ih | ex r C ih | all r C ih =>
    rw [subconceptFinset, Finset.coe_insert, ih, subconcepts]
  | inf C D ihC ihD | sup C D ihC ihD =>
    rw [subconceptFinset, Finset.coe_insert, Finset.coe_union, ihC, ihD, subconcepts]

/-- The subconcepts of the concept `C` and the finite TBox `T` as a computable finite set. -/
def closure (T : Finset (GCI (Concept NC R NI))) (C : Concept NC R NI) :
    Finset (Concept NC R NI) :=
  C.subconceptFinset ∪ T.biUnion fun g ↦ g.lhs.subconceptFinset ∪ g.rhs.subconceptFinset

/-- `closure` computes the set of subconcepts of `C` and `T`. -/
theorem coe_closure (T : Finset (GCI (Concept NC R NI))) (C : Concept NC R NI) :
    (closure T C : Set (Concept NC R NI)) =
      C.subconcepts ∪ subconcepts (T : TBox (Concept NC R NI)) := by
  -- Finite unions are computed as unions of sets.
  simp [closure, subconcepts]

end Subconcepts

/-! ### The conditions on types are decidable -/

section Decidable

variable [DecidableEq NC] [DecidableEq R] [DecidableEq NI]

/-- Whether a set respects the outermost constructor of a concept is decidable. -/
instance (t : Finset (Concept NC R NI)) (D : Concept NC R NI) : Decidable (D.IsRespectedBy t) :=
  -- In each case, the condition is a Boolean combination of memberships in `t`.
  match D with
  | .top => inferInstanceAs (Decidable (⊤ ∈ t))
  | .bot => inferInstanceAs (Decidable (⊥ ∉ t))
  | .not C => inferInstanceAs (Decidable (∼C ∈ t ↔ C ∉ t))
  | .inf C D => inferInstanceAs (Decidable (C ⊓ D ∈ t ↔ C ∈ t ∧ D ∈ t))
  | .sup C D => inferInstanceAs (Decidable (C ⊔ D ∈ t ↔ C ∈ t ∨ D ∈ t))
  | .atom _ | .ex _ _ | .all _ _ => inferInstanceAs (Decidable True)

/-- Being a type for a finite TBox is decidable. -/
instance (T : Finset (GCI (Concept NC R NI))) (S t : Finset (Concept NC R NI)) :
    Decidable (IsType (T : TBox (Concept NC R NI)) S t) :=
  -- The three conditions quantify over finite sets.
  decidable_of_iff (t ⊆ S ∧ (∀ D ∈ S, D.IsRespectedBy t) ∧ ∀ g ∈ T, g.lhs ∈ t → g.rhs ∈ t)
    ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩, fun h ↦ ⟨h.subset, h.respects, h.axioms⟩⟩

/-- Whether a concept allows a successor type is decidable. -/
instance (r : R) (t t' : Finset (Concept NC R NI)) (D : Concept NC R NI) :
    Decidable (D.Allows r t t') :=
  -- Only restrictions impose a condition, on memberships in `t` and `t'`.
  match D with
  | .ex s D => inferInstanceAs (Decidable (s = r → D ∈ t' → ∃[s] D ∈ t))
  | .all s D => inferInstanceAs (Decidable (s = r → ∀[s] D ∈ t → D ∈ t'))
  | .atom _ | .top | .bot | .not _ | .inf _ _ | .sup _ _ => inferInstanceAs (Decidable True)

/-- Compatibility of types is decidable. -/
instance (S : Finset (Concept NC R NI)) (r : R) (t t' : Finset (Concept NC R NI)) :
    Decidable (Compatible S r t t') :=
  -- It is a condition for each element of the finite set `S`.
  inferInstanceAs (Decidable (∀ D ∈ S, D.Allows r t t'))

/-- Whether the successor required by a concept has a witness is decidable. -/
instance (S : Finset (Concept NC R NI)) (𝒯 : Finset (Finset (Concept NC R NI)))
    (t : Finset (Concept NC R NI)) (D : Concept NC R NI) : Decidable (D.HasWitness S 𝒯 t) :=
  -- Only restrictions impose a condition, which asks for an element of the finite set `𝒯`.
  match D with
  | .ex r D =>
    inferInstanceAs (Decidable (∃[r] D ∈ t → ∃ t' ∈ 𝒯, Compatible S r t t' ∧ D ∈ t'))
  | .all r D =>
    inferInstanceAs (Decidable (∀[r] D ∉ t → ∃ t' ∈ 𝒯, Compatible S r t t' ∧ D ∉ t'))
  | .atom _ | .top | .bot | .not _ | .inf _ _ | .sup _ _ => inferInstanceAs (Decidable True)

/-- Being witnessed is decidable. -/
instance (S : Finset (Concept NC R NI)) (𝒯 : Finset (Finset (Concept NC R NI)))
    (t : Finset (Concept NC R NI)) : Decidable (IsWitnessed S 𝒯 t) :=
  -- It is a condition for each element of the finite set `S`.
  inferInstanceAs (Decidable (∀ D ∈ S, D.HasWitness S 𝒯 t))

/-! ### Type elimination -/

/-- All types over `S` for the finite TBox `T`. -/
def types (T : Finset (GCI (Concept NC R NI))) (S : Finset (Concept NC R NI)) :
    Finset (Finset (Concept NC R NI)) :=
  {t ∈ S.powerset | IsType (T : TBox (Concept NC R NI)) S t}

/-- `types T S` contains exactly the types over `S` for `T`. -/
theorem mem_types {T : Finset (GCI (Concept NC R NI))} {S t : Finset (Concept NC R NI)} :
    t ∈ types T S ↔ IsType (T : TBox (Concept NC R NI)) S t := by
  -- A type is a subset of `S`, so the first condition follows from the second.
  rw [types, Finset.mem_filter, Finset.mem_powerset]
  exact and_iff_right_of_imp IsType.subset

/-- Type elimination: remove all types that are not witnessed, and repeat this with the remaining
types until nothing changes. Baader et al. (2017), Chapter 5.

Deviation: each round removes all unwitnessed types at once, not a single one. -/
def eliminate (S : Finset (Concept NC R NI)) (𝒯 : Finset (Finset (Concept NC R NI))) :
    Finset (Finset (Concept NC R NI)) :=
  if _h : {t ∈ 𝒯 | IsWitnessed S 𝒯 t} = 𝒯 then 𝒯
  else eliminate S {t ∈ 𝒯 | IsWitnessed S 𝒯 t}
termination_by 𝒯.card
-- If something changes, the number of types decreases.
decreasing_by exact Finset.card_lt_card ((Finset.filter_subset _ _).ssubset_of_ne _h)

/-- Type elimination only removes types. -/
theorem eliminate_subset (S : Finset (Concept NC R NI))
    (𝒯 : Finset (Finset (Concept NC R NI))) : eliminate S 𝒯 ⊆ 𝒯 := by
  -- Induction along the rounds of the elimination.
  induction 𝒯 using eliminate.induct S with
  | case1 𝒯 h =>
    -- Nothing changes: the result is `𝒯`.
    rw [eliminate, dite_eq_left h]
  | case2 𝒯 h ih =>
    -- The result is a subset of the remaining types, which are a subset of `𝒯`.
    rw [eliminate, dite_eq_right h]
    exact ih.trans (Finset.filter_subset _ _)

/-- All surviving types are witnessed by surviving types. -/
theorem isWitnessed_of_mem_eliminate {S : Finset (Concept NC R NI)}
    {𝒯 : Finset (Finset (Concept NC R NI))} {t : Finset (Concept NC R NI)}
    (ht : t ∈ eliminate S 𝒯) : IsWitnessed S (eliminate S 𝒯) t := by
  -- Induction along the rounds of the elimination.
  induction 𝒯 using eliminate.induct S with
  | case1 𝒯 h =>
    -- Nothing changes: every type in `𝒯` is witnessed in `𝒯`.
    rw [eliminate, dite_eq_left h] at ht ⊢
    exact (Finset.mem_filter.1 (h.symm ▸ ht)).2
  | case2 𝒯 h ih =>
    -- The result is that for the remaining types.
    rw [eliminate, dite_eq_right h] at ht ⊢
    exact ih ht

/-- Type elimination keeps every set of types that are witnessed within the set. -/
theorem subset_eliminate {S : Finset (Concept NC R NI)}
    {𝒰 𝒯 : Finset (Finset (Concept NC R NI))} (h𝒰 : ∀ t ∈ 𝒰, IsWitnessed S 𝒰 t)
    (hsub : 𝒰 ⊆ 𝒯) : 𝒰 ⊆ eliminate S 𝒯 := by
  -- Induction along the rounds of the elimination.
  induction 𝒯 using eliminate.induct S with
  | case1 𝒯 h =>
    -- Nothing changes: the result is `𝒯`.
    rwa [eliminate, dite_eq_left h]
  | case2 𝒯 h ih =>
    -- No type of `𝒰` is removed in the first round, since it is witnessed in `𝒰 ⊆ 𝒯`.
    rw [eliminate, dite_eq_right h]
    exact ih fun t ht ↦ Finset.mem_filter.2 ⟨hsub ht, (h𝒰 t ht).mono hsub⟩

end Decidable

/-! ### Decision procedures -/

variable [DecidableEq NC] [DecidableEq NR] [DecidableEq NI]

/-- Correctness of type elimination: `C` is satisfiable with respect to the finite TBox `T` iff some
surviving type contains `C`. Baader et al. (2017), Chapter 5. -/
theorem satisfiableWrt_iff_exists_eliminate {T : Finset (GCI (Concept NC NR NI))}
    {C : Concept NC NR NI} :
    SatisfiableWrt (T : TBox (Concept NC NR NI)) C ↔
      ∃ t ∈ eliminate (closure T C) (types T (closure T C)), C ∈ t := by
  -- Satisfiability is the existence of a witnessed set of types with a type containing `C`.
  have hC : C ∈ closure T C := by
    rw [← Finset.mem_coe, coe_closure]
    exact .inl C.self_mem_subconcepts
  rw [satisfiableWrt_iff_exists_isWitnessedSet (isClosed_of_coe_eq (coe_closure T C))
    (containsSides_of_coe_eq (coe_closure T C)) hC]
  constructor
  · -- (→) Every witnessed set of types survives the elimination.
    rintro ⟨𝒰, h𝒰, t, ht, hCt⟩
    exact ⟨t, subset_eliminate (fun s hs ↦ (h𝒰 s hs).2)
      (fun s hs ↦ mem_types.2 (h𝒰 s hs).1) ht, hCt⟩
  · -- (←) The surviving types form a witnessed set.
    rintro ⟨t, ht, hCt⟩
    exact ⟨_, fun s hs ↦ ⟨mem_types.1 (eliminate_subset _ _ hs),
      isWitnessed_of_mem_eliminate hs⟩, t, ht, hCt⟩

/-- Satisfiability of an ALC concept with respect to a finite TBox is decidable.
Baader et al. (2017), Chapter 5. -/
instance decidableSatisfiableWrt (T : Finset (GCI (Concept NC NR NI))) (C : Concept NC NR NI) :
    Decidable (SatisfiableWrt (T : TBox (Concept NC NR NI)) C) :=
  -- Run type elimination and search the result for a type containing `C`.
  decidable_of_iff' _ satisfiableWrt_iff_exists_eliminate

/-- Subsumption of ALC concepts with respect to a finite TBox is decidable. -/
instance decidableEntailsGCI (T : Finset (GCI (Concept NC NR NI))) (C D : Concept NC NR NI) :
    Decidable ((T : TBox (Concept NC NR NI)) ⊫ C ⊑ D) :=
  -- `C ⊑ D` is entailed iff `C ⊓ ¬D` is not satisfiable.
  decidable_of_iff' _ entails_gci_iff_not_satisfiableWrt

omit [DecidableEq NC] [DecidableEq NR] [DecidableEq NI] in
/-- A TBox is consistent iff `⊤` is satisfiable with respect to it. -/
theorem consistent_iff_satisfiableWrt_top {T : TBox (Concept NC NR NI)} :
    Consistent T ↔ SatisfiableWrt T (⊤ : Concept NC NR NI) := by
  constructor
  · -- (→) The domain of a model has an element, which is in `⊤^I`.
    rintro ⟨Δ, ⟨x⟩, I, hI⟩
    exact ⟨Δ, I, hI, x, trivial⟩
  · -- (←) An element of `⊤^I` shows that the domain is nonempty.
    rintro ⟨Δ, I, hI, x, -⟩
    exact ⟨Δ, ⟨x⟩, I, hI⟩

/-- Consistency of a finite ALC TBox is decidable. -/
instance decidableConsistent (T : Finset (GCI (Concept NC NR NI))) :
    Decidable (Consistent (T : TBox (Concept NC NR NI))) :=
  -- Decide the satisfiability of `⊤`.
  decidable_of_iff' _ consistent_iff_satisfiableWrt_top

end ALC

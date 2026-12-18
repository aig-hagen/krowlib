/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.ALC.Types
public import Mathlib.Data.Set.Card

/-!
# The finite model property of ALC

A concept that is satisfiable with respect to a finite ALC TBox is satisfiable in a finite model,
whose size is at most exponential in the number of subconcepts.
Baader, Horrocks, Lutz, Sattler (2017), Chapter 3.

## Main results

* `ALC.exists_finite_model`: the bounded model property, with at most `2 ^ n` elements for `n`
  subconcepts.
* `ALC.satisfiableWrt_iff_exists_finite`: the finite model property.

## Implementation notes

* The finite model is the model of types (`ALC.typeModel`), not the quotient of a given model
  (filtration) as in the textbook. Both have at most one element for each set of subconcepts.

## References

* F. Baader, I. Horrocks, C. Lutz, U. Sattler, *An Introduction to Description Logic*, Cambridge
  University Press (2017), Chapter 3.
-/

@[expose] public section

namespace ALC

open DL

universe u₁ u₂ u₃

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃}

/-- Bounded model property: a concept that is satisfiable with respect to a finite TBox is
satisfiable in a model of the TBox with at most `2 ^ n` elements, where `n` is the number of
subconcepts of the concept and the TBox. Baader et al. (2017), Chapter 3. -/
theorem exists_finite_model {T : TBox (Concept NC NR NI)} (hT : T.Finite) {C : Concept NC NR NI}
    (h : SatisfiableWrt T C) :
    ∃ (Δ : Type (max u₁ u₂ u₃)) (_ : Finite Δ) (I : Interpretation NC NR NI Δ),
      I ⊨ T ∧ (C.ext I).Nonempty ∧
        Nat.card Δ ≤ 2 ^ (C.subconcepts ∪ subconcepts T).ncard := by
  -- Let `S` be the finite set of subconcepts of `C` and `T`.
  have hfin := C.finite_subconcepts.union (finite_subconcepts hT)
  have hcoe : (hfin.toFinset : Set _) = C.subconcepts ∪ subconcepts T := hfin.coe_toFinset
  have hS := isClosed_of_coe_eq hcoe
  have hTS := containsSides_of_coe_eq hcoe
  have hC : C ∈ hfin.toFinset := hfin.mem_toFinset.2 (.inl C.self_mem_subconcepts)
  -- Since `C` is satisfiable, there is a witnessed set `𝒯` of types with a type `t` containing `C`.
  obtain ⟨𝒯, h𝒯, t, ht, hCt⟩ := (satisfiableWrt_iff_exists_isWitnessedSet hS hTS hC).1 h
  -- The model of these types has finitely many elements, and `t` is in the extension of `C`.
  refine ⟨ULift.{u₃} 𝒯, inferInstance, typeModel hfin.toFinset 𝒯 ⟨t, ht⟩,
    typeModel_satisfies hS hTS h𝒯 _, ⟨⟨⟨t, ht⟩⟩, (mem_ext_typeModel hS h𝒯 _ hC _).2 hCt⟩, ?_⟩
  -- Every type is a subset of `S`, and `S` has `2 ^ n` subsets.
  have hsub : 𝒯 ⊆ hfin.toFinset.powerset := fun s hs ↦ Finset.mem_powerset.2 (h𝒯 s hs).1.subset
  rw [Nat.card_ulift, Nat.card_eq_fintype_card, Fintype.card_coe,
    Set.ncard_eq_toFinset_card _ hfin, ← Finset.card_powerset]
  exact Finset.card_le_card hsub

/-- Finite model property: with respect to a finite TBox, a concept is satisfiable iff it is
satisfiable in a finite model. Baader et al. (2017), Chapter 3. -/
theorem satisfiableWrt_iff_exists_finite {T : TBox (Concept NC NR NI)} (hT : T.Finite)
    {C : Concept NC NR NI} :
    SatisfiableWrt T C ↔ ∃ (Δ : Type (max u₁ u₂ u₃)) (_ : Finite Δ)
      (I : Interpretation NC NR NI Δ), I ⊨ T ∧ (C.ext I).Nonempty := by
  constructor
  · -- (→) This is the bounded model property without the bound.
    intro h
    obtain ⟨Δ, hΔ, I, hI, hC, -⟩ := exists_finite_model hT h
    exact ⟨Δ, hΔ, I, hI, hC⟩
  · -- (←) A finite model is a model.
    rintro ⟨Δ, -, I, hI, hC⟩
    exact ⟨Δ, I, hI, hC⟩

end ALC

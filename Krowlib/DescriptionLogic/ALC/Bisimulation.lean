/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.HML.FromALC

/-!
# Bisimulation for ALC

Bisimulations between interpretations, and the invariance of ALC concepts under them: related
elements belong to the same ALC concepts. Baader, Horrocks, Lutz, Sattler (2017), Chapter 3.

## Main definitions

* `ALC.IsBisimulation R I₁ I₂ Z`: the relation `Z` between the domains of `I₁` and `I₂` is a
  bisimulation with respect to the role expressions `R`.
* `ALC.Bisimilar R I₁ x₁ I₂ x₂` (`(I₁, x₁) ∼ (I₂, x₂)`): some bisimulation relates `x₁` and `x₂`.

## Main results

* `ALC.isBisimulation_iff`: the definition unfolded into the three conditions of the literature.
* `ALC.Concept.mem_ext_iff_of_isBisimulation`, `ALC.Concept.mem_ext_iff_of_bisimilar`: ALC
  concepts are invariant under bisimulation.

## Implementation notes

* Bisimulation is a notion of ALC, not of the shared layer `DL`: DLs with number restrictions are
  not invariant under it, and other DLs need other notions.
* The conditions on role successors are CSLib's `LTS.IsBisimulation` for the transition systems
  of the interpretations (`DL.Interpretation.toLTS`), so that CSLib's theory of bisimulations
  (composition, union, bisimilarity as the largest bisimulation) applies. CSLib's notion does not
  mention atoms; the condition on concept names is added here.
* The bisimulation is relative to the type `R` of role expressions: the conditions on successors
  are required for every `r : R`. For role names this is the bisimulation of ALC; for role
  expressions with inverses it is the stronger notion needed for ALCI.
* Both domains are in the same universe. The classes `RoleLanguage` and `ConceptLanguage` have
  the universe of the domain as a parameter, so one instance interprets `R` in one universe only;
  domains in different universes would need two instances.
* Invariance is derived from CSLib's theorem for Hennessy–Milner logic through the translation of
  `Logic/HML/FromALC.lean`.

## References

* F. Baader, I. Horrocks, C. Lutz, U. Sattler, *An Introduction to Description Logic*, Cambridge
  University Press (2017), Chapter 3.
-/

@[expose] public section

namespace ALC

open DL Cslib

universe u₁ u₂ u₃ v w

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {R : Type v} {Δ₁ Δ₂ : Type w}

/-- `Z` is a bisimulation between the interpretations `I₁` and `I₂` with respect to the role
expressions `R`: related elements are in the same concept names, and every `r`-successor of one
is matched by an `r`-successor of the other such that the successors are related again.
Baader et al. (2017), Chapter 3. -/
structure IsBisimulation (R : Type v) [RoleLanguage R NR] (I₁ : Interpretation NC NR NI Δ₁)
    (I₂ : Interpretation NC NR NI Δ₂) (Z : Δ₁ → Δ₂ → Prop) : Prop where
  /-- Related elements are in the same concept names. -/
  atom : ∀ ⦃x₁ x₂⦄, Z x₁ x₂ → ∀ A, x₁ ∈ I₁.concept A ↔ x₂ ∈ I₂.concept A
  /-- `Z` is a bisimulation between the transition systems: the successors of related elements
  match in both directions. -/
  lts : (I₁.toLTS R).IsBisimulation (I₂.toLTS R) Z

variable [RoleLanguage R NR] {I₁ : Interpretation NC NR NI Δ₁} {I₂ : Interpretation NC NR NI Δ₂}
  {Z : Δ₁ → Δ₂ → Prop} {x₁ : Δ₁} {x₂ : Δ₂}

/-- The definition of a bisimulation as in the literature: for related elements `x₁`, `x₂`,
(i) they are in the same concept names, (ii) every `r`-successor `y₁` of `x₁` has a related
`r`-successor `y₂` of `x₂`, and (iii) every `r`-successor `y₂` of `x₂` has a related
`r`-successor `y₁` of `x₁`. Baader et al. (2017), Chapter 3. -/
theorem isBisimulation_iff : IsBisimulation R I₁ I₂ Z ↔ ∀ x₁ x₂, Z x₁ x₂ →
    (∀ A, x₁ ∈ I₁.concept A ↔ x₂ ∈ I₂.concept A) ∧
    (∀ (r : R) y₁, I₁.roleExt r x₁ y₁ → ∃ y₂, I₂.roleExt r x₂ y₂ ∧ Z y₁ y₂) ∧
    (∀ (r : R) y₂, I₂.roleExt r x₂ y₂ → ∃ y₁, I₁.roleExt r x₁ y₁ ∧ Z y₁ y₂) := by
  constructor
  · -- (→) The first condition is `atom`; the other two are the two halves of `lts` at `r`.
    intro h x₁ x₂ hx
    exact ⟨h.atom hx, fun r ↦ (h.lts hx r).1, fun r ↦ (h.lts hx r).2⟩
  · -- (←) Conversely, the three conditions give `atom` and, for each `r`, both halves of `lts`.
    intro h
    exact ⟨fun x₁ x₂ hx ↦ (h x₁ x₂ hx).1,
      fun x₁ x₂ hx r ↦ ⟨(h x₁ x₂ hx).2.1 r, (h x₁ x₂ hx).2.2 r⟩⟩

/-- `(I₁, x₁) ∼ (I₂, x₂)`: the elements `x₁` of `I₁` and `x₂` of `I₂` are bisimilar, i.e. related
by some bisimulation. Baader et al. (2017), Chapter 3. -/
def Bisimilar (R : Type v) [RoleLanguage R NR] (I₁ : Interpretation NC NR NI Δ₁) (x₁ : Δ₁)
    (I₂ : Interpretation NC NR NI Δ₂) (x₂ : Δ₂) : Prop :=
  ∃ Z, IsBisimulation R I₁ I₂ Z ∧ Z x₁ x₂

/-- ALC concepts are invariant under bisimulation: elements related by a bisimulation belong to
the same ALC concepts. Baader et al. (2017), Chapter 3. -/
theorem Concept.mem_ext_iff_of_isBisimulation (h : IsBisimulation R I₁ I₂ Z) (hx : Z x₁ x₂)
    (C : Concept NC R NI) : x₁ ∈ C.ext I₁ ↔ x₂ ∈ C.ext I₂ := by
  -- Membership in `C^I` is satisfaction of the proposition `C.toHML` of Hennessy–Milner logic.
  rw [← satisfies_toHML, ← satisfies_toHML]
  -- `Z` is a bisimulation of the transition systems under which the valuations of the concept
  -- names agree, so related states satisfy the same propositions (CSLib).
  exact Logic.Modal.isBisimulation_satisfies_iff (m₁ := I₁.toHML R) (m₂ := I₂.toHML R) h.lts
    (fun hZ A ↦ h.atom hZ A) hx C.toHML

/-- Bisimilar elements belong to the same ALC concepts. Baader et al. (2017), Chapter 3. -/
theorem Concept.mem_ext_iff_of_bisimilar (h : Bisimilar R I₁ x₁ I₂ x₂) (C : Concept NC R NI) :
    x₁ ∈ C.ext I₁ ↔ x₂ ∈ C.ext I₂ := by
  -- Take a bisimulation `Z` relating `x₁` and `x₂` and apply invariance under `Z`.
  obtain ⟨Z, hZ, hx⟩ := h
  exact mem_ext_iff_of_isBisimulation hZ hx C

end ALC

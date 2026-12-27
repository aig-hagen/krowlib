/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.EL.Basic

/-!
# The canonical model of an EL TBox

Every EL TBox `T` has a single model that decides all subsumptions with respect to `T`: its
elements are the EL concepts, and an element `C` belongs to the extension of a concept `D` iff `T`
entails `C ⊑ D`. So `T` entails a concept inclusion iff this one model satisfies it.
Baader, Horrocks, Lutz, Sattler (2017), Chapter 6.

## Main definitions

* `EL.canonicalModel T`: the canonical model of the TBox `T`.

## Main results

* `EL.mem_ext_canonicalModel`: `C ∈ D^I` in the canonical model iff `T ⊫ C ⊑ D`.
* `EL.canonicalModel_satisfies`: the canonical model is a model of `T`.
* `EL.canonicalModel_satisfies_iff`: the canonical model satisfies `C ⊑ D` iff `T ⊫ C ⊑ D`.

## Implementation notes

* **All concepts as elements.** In the literature the elements of the canonical model are the
  concept names of a TBox in normal form, and the model is read off the result of the completion
  rules; this is `EL.completionModel` in `DescriptionLogic/EL/Completion.lean`. Here the elements
  are all EL concepts and the model is defined from entailment itself. This needs no normal form,
  works for infinite TBoxes, and characterizes subsumption between arbitrary concepts, not only
  between basic ones.
* **Role names only.** The model interprets the role names, so the concepts are over the role
  names `NR`, not over an arbitrary type of role expressions.
* **Universe.** The domain is the type of concepts, which lives in the universe of the concept and
  role names. It is not lifted to the universe over which `⊫` quantifies; the results here do not
  need the canonical model as an instance of `⊫`.
* Individual names do not occur in TBoxes; they all denote the element `⊤`.

## References

* F. Baader, I. Horrocks, C. Lutz, U. Sattler, *An Introduction to Description Logic*, Cambridge
  University Press (2017), Chapter 6.
-/

@[expose] public section

namespace EL

open DL

universe u₁ u₂ u₃

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {T : TBox (Concept NC NR NI)}
  {C D E : Concept NC NR NI}

/-! ### Subsumption and the constructors of EL -/

/-- Every concept is subsumed by `⊤`. -/
theorem entails_gci_top (T : TBox (Concept NC NR NI)) (C : Concept NC NR NI) : T ⊫ C ⊑ ⊤ :=
  -- `⊤^I` is the whole domain in every interpretation.
  fun _ _ _ _ _ _ ↦ trivial

/-- `C` is subsumed by a conjunction iff it is subsumed by both conjuncts. -/
theorem entails_gci_inf_iff : T ⊫ C ⊑ D ⊓ E ↔ T ⊫ C ⊑ D ∧ T ⊫ C ⊑ E := by
  constructor
  · -- (→) In a model `I` of `T`, `C^I ⊆ D^I ∩ E^I` is contained in `D^I` and in `E^I`.
    intro h
    exact ⟨fun Δ _ I hI _ hx ↦ (h Δ I hI hx).1, fun Δ _ I hI _ hx ↦ (h Δ I hI hx).2⟩
  · -- (←) In a model `I` of `T`, an element of `C^I` is in `D^I` and in `E^I`.
    rintro ⟨hD, hE⟩ Δ _ I hI _ hx
    exact ⟨hD Δ I hI hx, hE Δ I hI hx⟩

/-- Existential restriction is monotone: if `D` is subsumed by `E`, then `∃r.D` is subsumed by
`∃r.E`. -/
theorem entails_gci_ex (r : NR) (h : T ⊫ D ⊑ E) : T ⊫ ∃[r] D ⊑ ∃[r] E := by
  -- Let `I` be a model of `T` and `y ∈ D^I` an `r`-successor of `x`.
  rintro Δ _ I hI x ⟨y, hxy, hy⟩
  -- Then `y ∈ E^I`, so `y` witnesses `x ∈ (∃r.E)^I`.
  exact ⟨y, hxy, h Δ I hI hy⟩

/-! ### The canonical model -/

/-- The canonical model of the EL TBox `T`: its elements are the EL concepts; the element `C` is
in the concept name `A` iff `T` entails `C ⊑ A`, and `D` is an `r`-successor of `C` iff `T`
entails `C ⊑ ∃r.D`. Baader et al. (2017), Chapter 6.

Deviation: the elements are all EL concepts, not the concept names of a TBox in normal form, and
the model is defined from entailment, not from the completion rules; see the implementation
notes. -/
def canonicalModel (T : TBox (Concept NC NR NI)) :
    Interpretation NC NR NI (Concept NC NR NI) where
  concept A := {C | T ⊫ C ⊑ .atom A}
  role r C D := T ⊫ C ⊑ ∃[r] D
  -- Individual names do not occur in TBoxes; they all denote the element `⊤`.
  ind _ := ⊤

/-- The canonical model characterizes subsumption: the element `C` is in the extension of the
concept `D` iff `T` entails `C ⊑ D`. Baader et al. (2017), Chapter 6. -/
theorem mem_ext_canonicalModel : C ∈ D.ext (canonicalModel T) ↔ T ⊫ C ⊑ D := by
  -- Induction on `D`, for all elements `C`.
  induction D generalizing C with
  -- Concept name: this is the definition of the model.
  | atom A => exact Iff.rfl
  -- `⊤`: every element is in `⊤^I`, and every concept is subsumed by `⊤`.
  | top => exact iff_of_true trivial (entails_gci_top T C)
  | inf D₁ D₂ ih₁ ih₂ =>
    -- Conjunction: `C` is in both extensions iff it is subsumed by both conjuncts (induction
    -- hypotheses), iff it is subsumed by the conjunction.
    rw [Concept.ext_inf, Set.mem_inter_iff, ih₁, ih₂, entails_gci_inf_iff]
  | ex r D ih =>
    rw [Concept.mem_ext_ex]
    constructor
    · -- (→) Let `E` be an `r`-successor of `C` in `D^I`: `T` entails `C ⊑ ∃r.E`, and `E ⊑ D` by
      -- the induction hypothesis. By monotonicity `∃r.E ⊑ ∃r.D`, so `C ⊑ ∃r.D` by transitivity.
      rintro ⟨E, hCE, hE⟩
      exact entails_gci_trans hCE (entails_gci_ex r (ih.1 hE))
    · -- (←) If `T` entails `C ⊑ ∃r.D`, the element `D` is an `r`-successor of `C`. It is in
      -- `D^I` by the induction hypothesis, since `D ⊑ D`.
      intro h
      exact ⟨D, h, ih.2 (entails_gci_refl T D)⟩

/-- The canonical model of `T` is a model of `T`. Baader et al. (2017), Chapter 6. -/
theorem canonicalModel_satisfies (T : TBox (Concept NC NR NI)) : canonicalModel T ⊨ T := by
  -- Let `D ⊑ E` be an axiom of `T` and `C` an element of `D^I`.
  rintro ⟨D, E⟩ hg C hC
  -- Then `T` entails `C ⊑ D`, and `D ⊑ E` as one of its axioms; so it entails `C ⊑ E`, which
  -- means `C ∈ E^I`.
  exact mem_ext_canonicalModel.2
    (entails_gci_trans (mem_ext_canonicalModel.1 hC) (Entails.of_mem hg))

/-- The canonical model satisfies exactly the concept inclusions that `T` entails: one model
decides all subsumptions with respect to `T`. Baader et al. (2017), Chapter 6. -/
theorem canonicalModel_satisfies_iff : canonicalModel T ⊨ C ⊑ D ↔ T ⊫ C ⊑ D := by
  -- Satisfaction of `C ⊑ D` means `C^I ⊆ D^I`.
  rw [satisfies_gci, Concept.conceptLanguage_ext, Concept.conceptLanguage_ext]
  constructor
  · -- (→) The element `C` is in `C^I`, since `C ⊑ C`. So it is in `D^I`, i.e. `T` entails
    -- `C ⊑ D`.
    intro h
    exact mem_ext_canonicalModel.1 (h (mem_ext_canonicalModel.2 (entails_gci_refl T C)))
  · -- (←) Let `E ∈ C^I`, i.e. `T` entails `E ⊑ C`. With `C ⊑ D` it entails `E ⊑ D`, so
    -- `E ∈ D^I`.
    intro h E hE
    exact mem_ext_canonicalModel.2 (entails_gci_trans (mem_ext_canonicalModel.1 hE) h)

end EL

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.EL.Normalization
public import KrowlibTest.DescriptionLogic.EL.Basic
public import KrowlibTest.DescriptionLogic.EL.Completion

/-!
# Sanity checks for the normalization of EL TBoxes

The TBoxes of the earlier examples that are not in normal form: through the normal form, the
completion rules derive the entailed subsumptions and only those.
-/

@[expose] public section

namespace EL.NormalizationExamples

open DL

/-! ### The TBox for which the completion rules alone are incomplete -/

open CompletionExamples CompletionExamples.CN in
/-- From the normal form of `{Endocarditis ⊑ Inflammation ⊓ Disease}`, the completion rules derive
that endocarditis is an inflammation; without normalization they do not. -/
example : Derives (normalize notNormal)
    (.atom (.atom Endocarditis) ⊑ .atom (.atom Inflammation)) := by
  -- The normal form has the axiom of the TBox as an inclusion between two names.
  have haxiom : (.atom (.atom Endocarditis) ⊑ .atom (.atom Inflammation ⊓ .atom Disease)) ∈
      normalize notNormal := .inr ⟨_, rfl, rfl⟩
  -- The conjunction is a subconcept, so its definition says that its name is below `Inflammation`.
  have hdef : (.atom (.atom Inflammation ⊓ .atom Disease) ⊑ .atom (.atom Inflammation)) ∈
      normalize notNormal :=
    .inl (Set.mem_biUnion (subconcepts_rhs_subset (T := notNormal) rfl
      (Concept.self_mem_subconcepts _)) (.inl rfl))
  -- Chain the two axioms.
  exact .sub (.sub (.refl trivial) haxiom) hdef

/-! ### Complex concepts on both sides -/

open Examples Examples.CN

/-- The TBox of the first EL example is not in normal form: the left-hand side of its second axiom
has an existential restriction inside a conjunction. -/
example : ¬∀ g ∈ tbox, IsNormal g := by
  -- Suppose the second axiom is in normal form.
  intro h
  cases h _ (.inr rfl) with
  -- Then its left-hand side is basic, but it is a conjunction.
  | basic h _ => exact h
  -- Or both conjuncts are basic, but the second one is `∃hasLocation.Heart`.
  | inf _ h _ => exact h

/-- The completion rules derive from the normal form that an inflammation of the heart, a complex
concept, is a heart disease. -/
example : Derives (normalize (withConcepts tbox carditis (.atom HeartDisease)))
    (.atom carditis ⊑ .atom (.atom HeartDisease)) :=
  -- Completeness, applied to the subsumption proved semantically.
  derives_normalize_iff.2 tbox_entails

/-- They do not derive the converse. -/
example : ¬Derives (normalize (withConcepts tbox (.atom HeartDisease) carditis))
    (.atom (.atom HeartDisease) ⊑ .atom carditis) :=
  -- Soundness, applied to the subsumption refuted by a countermodel.
  fun h ↦ tbox_not_entails (derives_normalize_iff.1 h)

end EL.NormalizationExamples

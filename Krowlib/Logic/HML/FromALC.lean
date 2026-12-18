/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.ALC.Basic
public import Krowlib.Logic.HML.Basic

/-!
# ALC as Hennessy–Milner logic

ALC is a notational variant of the multi-modal logic K: concept names are atoms, the role
expressions are the labels, `∃r.C` is the diamond `⟨r⟩C` and `∀r.C` the box `[r]C`. An
interpretation is a transition system on its domain with a valuation of the concept names.
The translation preserves extensions. Schild (1991).

## Main definitions

* `DL.Interpretation.toLTS I R`: the transition system of `I`, with a transition from `x` to `y`
  labelled `r` iff `(x, y) ∈ r^I`.
* `DL.Interpretation.toHML I R`: the model of Hennessy–Milner logic of `I`.
* `ALC.Concept.toHML C`: the proposition of the concept `C`.

## Main results

* `ALC.Concept.satisfies_toHML`: `x` satisfies `C.toHML` in `I.toHML R` iff `x ∈ C^I`.

## Implementation notes

* The labels are the role expressions `R`, not the role names: for role expressions with
  inverses, the transition system has transitions for the inverse roles as well.
* Individual names have no counterpart in Hennessy–Milner logic and are dropped.
* `⊤`, `⊓` and `∀` are primitive in ALC and defined in CSLib; the translation maps them to
  CSLib's defined connectives.

## References

* K. Schild, *A correspondence theory for terminological logics: preliminary report*, IJCAI 1991.
-/

@[expose] public section

open Cslib Cslib.Logic.Modal

universe u₁ u₂ u₃ v w

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {R : Type v} {Δ : Type w}

namespace DL.Interpretation

variable [RoleLanguage R NR]

/-- The labelled transition system of an interpretation: the states are the elements of the
domain, the labels are the role expressions, and there is a transition from `x` to `y` labelled
`r` iff `(x, y) ∈ r^I`. -/
def toLTS (I : Interpretation NC NR NI Δ) (R : Type v) [RoleLanguage R NR] : LTS Δ R where
  Tr x r y := I.roleExt r x y

/-- The transitions of `I.toLTS R` are the pairs in the extensions of the role expressions. -/
@[simp] theorem toLTS_tr {I : Interpretation NC NR NI Δ} {r : R} {x y : Δ} :
    (I.toLTS R).Tr x r y ↔ I.roleExt r x y :=
  -- Holds by definition of `toLTS`.
  Iff.rfl

/-- The model of Hennessy–Milner logic of an interpretation: its transition system, with the
concept name `A` true at the elements of `A^I`. -/
def toHML (I : Interpretation NC NR NI Δ) (R : Type v) [RoleLanguage R NR] :
    HML.Model Δ R NC where
  lts := I.toLTS R
  v x A := x ∈ I.concept A

end DL.Interpretation

namespace ALC.Concept

open DL

/-- The proposition of Hennessy–Milner logic of an ALC concept: `∃r.C` becomes the diamond
`⟨r⟩C` and `∀r.C` the box `[r]C`. Schild (1991). -/
def toHML : Concept NC R NI → HML.Proposition R NC
  | atom A => .atom A
  -- `⊤` is CSLib's defined truth `¬⊥`.
  | top => Proposition.true
  | bot => .false
  | not C => .not C.toHML
  -- `⊓` is CSLib's defined conjunction `¬(¬φ ∨ ¬ψ)`.
  | inf C D => Proposition.and C.toHML D.toHML
  | sup C D => .or C.toHML D.toHML
  -- `∃r.C` is the diamond `⟨r⟩C` (CSLib's `d⟨r⟩`).
  | ex r C => Cslib.Logic.HasDynamicDiamond.dynDiamond r C.toHML
  -- `∀r.C` is the box `[r]C` (CSLib's `d[r]`), defined as `¬⟨r⟩¬C`.
  | all r C => Cslib.Logic.HasDynamicBox.dynBox r C.toHML

variable [RoleLanguage R NR]

/-- The translation preserves extensions: an element `x` satisfies the proposition of `C` in the
model of `I` iff `x ∈ C^I`. Schild (1991). -/
theorem satisfies_toHML (I : Interpretation NC NR NI Δ) (C : Concept NC R NI) (x : Δ) :
    Satisfies (I.toHML R).toModal x C.toHML ↔ x ∈ C.ext I := by
  -- Induction on `C`, for all elements `x`.
  induction C generalizing x with
  -- Concept name: the valuation of the model says `x ∈ A^I`.
  | atom A => rfl
  -- `⊤`: truth is satisfied everywhere, and `⊤^I` is the whole domain.
  | top => exact iff_of_true Satisfies.true trivial
  -- `⊥`: falsity is satisfied nowhere, and `⊥^I` is empty.
  | bot => rfl
  -- Negation: `x` satisfies `¬φ` iff it does not satisfy `φ`; use the induction hypothesis.
  | neg C ih => exact not_congr (ih x)
  -- Conjunction: CSLib's defined `∧` is satisfied iff both conjuncts are.
  | inf C D ihC ihD => exact Satisfies.and_iff_and.trans (and_congr (ihC x) (ihD x))
  -- Disjunction: satisfied iff one of the disjuncts is.
  | sup C D ihC ihD => exact or_congr (ihC x) (ihD x)
  | ex r C ih =>
    -- `∃r.C`: `x` satisfies `⟨r⟩φ` iff some `r`-transition leads to a state satisfying `φ`.
    refine Satisfies.hml_dynDiamond_iff_exists.trans ?_
    -- The transitions are the `r`-successors; use the induction hypothesis at each of them.
    exact exists_congr fun y ↦ and_congr Iff.rfl (ih y)
  | all r C ih =>
    -- `∀r.C`: `x` satisfies `[r]φ` iff every `r`-transition leads to a state satisfying `φ`.
    refine Satisfies.hml_dynBox_iff_forall.trans ?_
    -- The transitions are the `r`-successors; use the induction hypothesis at each of them.
    exact forall_congr' fun y ↦ imp_congr Iff.rfl (ih y)

end ALC.Concept

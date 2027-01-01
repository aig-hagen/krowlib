/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.ALC.Basic
public import Krowlib.DescriptionLogic.EL.Basic
public import Mathlib.Data.Set.Image

/-!
# EL as a fragment of ALC

Every EL concept is an ALC concept. The embedding maps each constructor of EL to the constructor
of ALC with the same name, and it preserves extensions, hence models of TBoxes and subsumption.
The semantics of the constructors agree in Baader, Brandt, Lutz (2005), Table 1 (EL), and Baader,
Nutt (2007), Section 2.2.1 (ALC); the results on the embedding are not taken from a source.

## Main definitions

* `EL.Concept.toALC C`: the ALC concept of the EL concept `C`.

## Main results

* `EL.Concept.ext_toALC`: `C.toALC` and `C` have the same extension in every interpretation.
* `EL.Concept.toALC_injective`: the embedding is injective.
* `EL.satisfies_image_toALC`: `I` is a model of the translated TBox iff it is a model of the
  TBox.
* `EL.entails_toALC_iff`: the embedding preserves and reflects subsumption with respect to a
  TBox.

## Implementation notes

* By the layout rules of krowlib, the translation lives with its target ALC; the declarations are
  in the namespace `EL` of the source, so that `C.toALC` is available by dot notation.

## References

* F. Baader, S. Brandt, C. Lutz, *Pushing the EL envelope*, IJCAI 2005.
* F. Baader, W. Nutt, *Basic Description Logics*, Chapter 2 of F. Baader, D. Calvanese,
  D. L. McGuinness, D. Nardi, P. F. Patel-Schneider (eds.), *The Description Logic Handbook*, 2nd
  ed., Cambridge University Press (2007).
-/

@[expose] public section

namespace EL

open DL

universe u₁ u₂ u₃ v w

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {R : Type v} {Δ : Type w}

namespace Concept

/-- The ALC concept of an EL concept: each constructor is mapped to the ALC constructor of the
same name. -/
def toALC : Concept NC R NI → ALC.Concept NC R NI
  | atom A => .atom A
  | top => ⊤
  | inf C D => C.toALC ⊓ D.toALC
  | ex r C => ∃[r] C.toALC

/-- The embedding maps a concept name to itself. -/
@[simp] theorem toALC_atom (A : NC) : (atom A : Concept NC R NI).toALC = .atom A :=
  -- Holds by definition of `toALC`.
  rfl

/-- The embedding maps `⊤` to `⊤`. -/
@[simp] theorem toALC_top : (⊤ : Concept NC R NI).toALC = ⊤ :=
  -- Holds by definition of `toALC`.
  rfl

/-- The embedding commutes with conjunction. -/
@[simp] theorem toALC_inf (C D : Concept NC R NI) : (C ⊓ D).toALC = C.toALC ⊓ D.toALC :=
  -- Holds by definition of `toALC`.
  rfl

/-- The embedding commutes with existential restriction. -/
@[simp] theorem toALC_ex (r : R) (C : Concept NC R NI) : (∃[r] C).toALC = ∃[r] C.toALC :=
  -- Holds by definition of `toALC`.
  rfl

/-- The embedding of EL into ALC is injective. -/
theorem toALC_injective : Function.Injective (toALC : Concept NC R NI → ALC.Concept NC R NI) := by
  -- Induction on the first concept, for all second concepts `D`.
  intro C
  induction C with
  | atom A =>
    -- Concept name: only a concept name is mapped to a concept name, and it is the same one.
    intro D h
    cases D with
    | atom B => exact congrArg atom (ALC.Concept.atom.inj h)
    | top | inf _ _ | ex _ _ => cases h
  | top =>
    -- `⊤`: only `⊤` is mapped to `⊤`.
    intro D h
    cases D with
    | top => rfl
    | atom _ | inf _ _ | ex _ _ => cases h
  | inf C₁ C₂ ih₁ ih₂ =>
    -- Conjunction: only a conjunction is mapped to a conjunction; its conjuncts have the same
    -- translations, so they are equal by induction.
    intro D h
    cases D with
    | inf D₁ D₂ =>
      obtain ⟨h₁, h₂⟩ := ALC.Concept.inf.inj h
      rw [ih₁ h₁, ih₂ h₂]
    | atom _ | top | ex _ _ => cases h
  | ex r C ih =>
    -- Existential restriction: only an existential restriction is mapped to one; the role is
    -- the same, and the bodies are equal by induction.
    intro D h
    cases D with
    | ex s D =>
      obtain ⟨hr, hC⟩ := ALC.Concept.ex.inj h
      rw [hr, ih hC]
    | atom _ | top | inf _ _ => cases h

variable [RoleLanguage R NR]

/-- The embedding preserves extensions: `C.toALC` and `C` have the same extension in every
interpretation. -/
@[simp] theorem ext_toALC (I : Interpretation NC NR NI Δ) (C : Concept NC R NI) :
    C.toALC.ext I = C.ext I := by
  -- Induction on `C`; in each case both extensions are defined by the same clause.
  induction C with
  -- Concept names and `⊤`: the same extension by definition.
  | atom A => rfl
  | top => rfl
  -- Conjunction: the intersection of the extensions, which agree by induction.
  | inf C D ihC ihD => simp only [toALC_inf, ALC.Concept.ext_inf, ext_inf, ihC, ihD]
  -- Existential restriction: the `r`-successors are the same, and the bodies agree by induction.
  | ex r C ih =>
    ext x
    simp only [toALC_ex, ALC.Concept.mem_ext_ex, mem_ext_ex, ih]

end Concept

variable [RoleLanguage R NR]

/-- An interpretation satisfies the translation of an EL concept inclusion iff it satisfies the
inclusion. -/
@[simp] theorem satisfies_map_toALC {I : Interpretation NC NR NI Δ} {g : GCI (Concept NC R NI)} :
    I ⊨ g.map Concept.toALC ↔ I ⊨ g := by
  -- Both say `C^I ⊆ D^I`, for the same extensions by `ext_toALC`.
  obtain ⟨C, D⟩ := g
  simp

/-- An interpretation is a model of the translation of an EL TBox iff it is a model of the
TBox. -/
theorem satisfies_image_toALC {I : Interpretation NC NR NI Δ} {T : TBox (Concept NC R NI)} :
    I ⊨ GCI.map Concept.toALC '' T ↔ I ⊨ T := by
  -- The members of the translated TBox are the translations of the members of `T`, and each is
  -- satisfied iff the original inclusion is.
  simp

/-- The embedding of EL into ALC preserves and reflects subsumption with respect to a TBox:
`C` is subsumed by `D` with respect to `T` in EL iff the same holds for the translations in ALC. -/
theorem entails_toALC_iff {T : TBox (Concept NC R NI)} {C D : Concept NC R NI} :
    GCI.map Concept.toALC '' T ⊫ C.toALC ⊑ D.toALC ↔ T ⊫ C ⊑ D := by
  -- Both sides quantify over the same interpretations. An interpretation is a model of the
  -- translated TBox iff it is a model of `T`, and the translated inclusion is the translation
  -- of `C ⊑ D`, which it satisfies iff it satisfies `C ⊑ D`.
  simp only [Entails, satisfies_image_toALC, ← GCI.map_mk Concept.toALC C D, satisfies_map_toALC]

end EL

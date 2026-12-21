/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Basic

/-!
# Standard and strong equivalence

Two frameworks are equivalent under a semantics if they have the same extensions, and strongly
equivalent if this remains true whenever both are extended by the same framework.

## Main definitions

* `AF.Equivalent σ F G`: `F` and `G` have the same `σ`-extensions.
* `AF.StronglyEquivalent σ F G`: `F ⊔ H` and `G ⊔ H` have the same `σ`-extensions for
  every `H`. Oikarinen, Woltran (2011), Definition 2.

## Main results

* `AF.stronglyEquivalent_equivalence`: strong equivalence is an equivalence relation.
* `AF.StronglyEquivalent.equivalent`: strong equivalence implies equivalence.

## Implementation notes

* Both notions are written `F.Equivalent σ G` and `F.StronglyEquivalent σ G`.
* The union `F ∪ H` of the paper is the supremum `F ⊔ H` in the order on frameworks.
* `H` ranges over the frameworks with arguments in `U`. If the arguments of `F` and `G` exhaust `U`,
  then `H` cannot contain any further argument. Theorems that need such a fresh argument assume
  that there is one.
* In the paper all frameworks are finite, so there `H` ranges over the finite frameworks only, while
  here it ranges over all frameworks. Frameworks that are strongly equivalent here are therefore
  also strongly equivalent in the sense of the paper. The converse does not follow from the
  definition, but for finite `F` and `G` it follows from the characterizations by kernels: strong
  equivalence in the paper's sense implies equal kernels, and equal kernels imply strong equivalence
  here.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
-/

@[expose] public section

namespace AF

variable {U : Type*} {σ : Semantics U} {F G : AF U}

/-- `F` and `G` are (standard) equivalent with respect to `σ`: they have the same extensions. -/
def Equivalent (σ : Semantics U) (F G : AF U) : Prop := σ F = σ G

/-- `F` and `G` are strongly equivalent with respect to `σ`: for every framework `H`, the extensions
of `F ⊔ H` and `G ⊔ H` are the same. Oikarinen, Woltran (2011), Definition 2. -/
def StronglyEquivalent (σ : Semantics U) (F G : AF U) : Prop :=
  ∀ H : AF U, σ (F ⊔ H) = σ (G ⊔ H)

/-- Strong equivalence is an equivalence relation: reflexive, symmetric and transitive. -/
theorem stronglyEquivalent_equivalence (σ : Semantics U) : Equivalence (StronglyEquivalent σ) where
  -- Each property holds because equality of the sets of extensions has it, for every `H`.
  refl _ _ := rfl
  symm h H := (h H).symm
  trans h₁ h₂ H := (h₁ H).trans (h₂ H)

/-- Strong equivalence implies standard equivalence. -/
theorem StronglyEquivalent.equivalent (h : F.StronglyEquivalent σ G) : F.Equivalent σ G := by
  -- Adding the empty framework changes neither `F` nor `G`.
  have hbot := h ⊥
  rwa [sup_bot_eq, sup_bot_eq] at hbot

end AF

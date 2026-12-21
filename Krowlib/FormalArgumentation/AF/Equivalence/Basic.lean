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
* `AF.args_subset_of_stronglyEquivalent`: for most semantics, strongly equivalent frameworks
  have the same arguments.

## Implementation notes

* Both notions are written `F.Equivalent σ G` and `F.StronglyEquivalent σ G`.
* The union `F ∪ H` of the paper is the supremum `F ⊔ H` in the order on frameworks.
* `H` ranges over the frameworks with arguments in `U`. If the arguments of `F` and `G` exhaust `U`,
  then `H` cannot contain any further argument. Theorems that need such a fresh argument assume
  that there is one.
* The characterizations by kernels come from papers that only consider finite frameworks. Baumann,
  Spanring (2017) states them for infinite ones, without proof. Where such a theorem needs an extra
  assumption or a different proof, its docstring says so.
* In the paper `H` is finite, while here it may be infinite. For finite `F` and `G` this makes no
  difference: finite `H` suffice to show that the kernels are equal, and equal kernels imply strong
  equivalence for every `H`.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
* R. Baumann, C. Spanring, *A study of unrestricted abstract argumentation frameworks*, IJCAI 2017.
-/

@[expose] public section

open Set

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

/-- Suppose that whenever all arguments except `x` attack themselves and `{x}` is admissible, `{x}`
is a `σ`-extension. If `F` and `G` are strongly equivalent under `σ`, then every argument of `F` is
one of `G`. This is used for the characterizations of strong equivalence by kernels. It covers the
case `A(F) ≠ A(G)` in the paper's proof for the a-kernel (`AF.admissibleKernel_tfae`).

For `a ∈ A(F) \ A(G)` the paper adds only the argument `a`. This needs a `σ`-extension of `G ⊔ H` to
exist, which may fail for semi-stable semantics if `G` is infinite (Baumann, Spanring (2017), covers
this case, but omits the proof). So here `H` also lets all other arguments attack themselves, which
makes `{a}` a `σ`-extension of `G ⊔ H`. -/
theorem args_subset_of_stronglyEquivalent
    (hσ : ∀ (K : AF U) (x : U), (∀ c ∈ K.args, c ≠ x → K.Attacks c c) → K.IsAdmissible {x} →
      {x} ∈ σ K)
    (h : F.StronglyEquivalent σ G) : F.args ⊆ G.args := by
  intro a haF
  by_contra haG
  -- In `H`, all arguments except `a` attack themselves; `A` only contains the argument `a`.
  let B : Set U := (F.args ∪ G.args) \ {a}
  let H : AF U := ⟨B, {(x, y) : U × U | x = y ∧ x ∈ B}, by
    rintro ⟨x, y⟩ ⟨rfl, hx⟩
    exact ⟨hx, hx⟩⟩
  let A : AF U := ⟨{a}, ∅, empty_subset _⟩
  -- `a` is an argument of `F`, so adding it to `F ⊔ H` changes nothing.
  have hF : F ⊔ (H ⊔ A) = F ⊔ H := by
    have hA : A ≤ F := ⟨singleton_subset_iff.2 haF, empty_subset _⟩
    rw [sup_comm H A, ← sup_assoc, sup_eq_left.2 hA]
  -- In `G ⊔ (H ⊔ A)`, all arguments except `a` attack themselves.
  have hself : ∀ c ∈ (G ⊔ (H ⊔ A)).args, c ≠ a → (G ⊔ (H ⊔ A)).Attacks c c := by
    rintro c (hc | hc | hc) hca
    · exact Or.inr (Or.inl ⟨rfl, Or.inr hc, hca⟩)
    · exact Or.inr (Or.inl ⟨rfl, hc⟩)
    · exact absurd hc hca
  -- Nothing attacks `a` there, since `a` is neither an argument of `G` nor of `H`.
  have hnot (c : U) : ¬(G ⊔ (H ⊔ A)).Attacks c a := by
    rintro (hca | ⟨rfl, hcB⟩ | hca)
    · exact haG (G.att_subset hca).2
    · exact hcB.2 rfl
    · exact hca
  -- So `{a}` is admissible, and hence a `σ`-extension of `G ⊔ (H ⊔ A)`.
  have hadm : (G ⊔ (H ⊔ A)).IsAdmissible {a} := by
    refine ⟨⟨singleton_subset_iff.2 (Or.inr (Or.inr rfl)), ?_⟩, ?_⟩
    · rintro c - _ rfl
      exact hnot c
    · rintro _ rfl c hca
      exact absurd hca (hnot c)
  have hmem := hσ _ a hself hadm
  -- By strong equivalence, it is one of `F ⊔ (H ⊔ A) = F ⊔ H`, and hence of `G ⊔ H`.
  rw [← h (H ⊔ A), hF, h H] at hmem
  -- But `a` is not an argument of `G ⊔ H`.
  rcases σ.subset_args _ _ hmem rfl with haG' | haB
  · exact haG haG'
  · exact haB.2 rfl

end AF

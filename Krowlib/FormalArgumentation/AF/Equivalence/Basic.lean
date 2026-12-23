/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Basic

/-!
# Standard and strong equivalence

Two frameworks are (standard) equivalent under a semantics if they have the same extensions, and
strongly equivalent if this remains true whenever both are extended by the same framework. So
strongly equivalent frameworks can replace each other inside any larger framework.

This file defines both notions for an arbitrary semantics. The other files of this folder are:

* `Standard.lean`: relations between standard equivalence under different semantics.
* `Stable.lean`, `Admissible.lean`, `Grounded.lean`, `Complete.lean`: characterizations of strong
  equivalence by kernels. A kernel of `F` removes the attacks that never matter for a semantics, no
  matter how `F` is extended, and two frameworks are strongly equivalent iff their kernels are
  equal.
* `Relations.lean`: relations between strong equivalence under different semantics.

## Main definitions

* `AF.Equivalent σ F G`: `F` and `G` have the same `σ`-extensions.
* `AF.StronglyEquivalent σ F G`: `F ⊔ H` and `G ⊔ H` have the same `σ`-extensions for
  every `H`. Oikarinen, Woltran (2011), Definition 2.

## Main results

* `AF.stronglyEquivalent_equivalence`: strong equivalence is an equivalence relation.
* `AF.StronglyEquivalent.equivalent`: strong equivalence implies standard equivalence.
* `AF.args_subset_of_stronglyEquivalent`: a condition on `σ` under which strongly equivalent
  frameworks have the same arguments.

## Implementation notes

* The union `F ∪ H` of the literature is the supremum `F ⊔ H` in the order on frameworks.
* Frameworks may be infinite, and `U` may be any type, while Oikarinen, Woltran (2011), Gaggl,
  Woltran (2011) and Baumann, Linsbichler, Woltran (2016) only consider finite frameworks. In strong
  equivalence, `H` may be infinite, too.
* An element of `U` is *fresh* if it is an argument of neither `F` nor `G`. Fresh arguments always
  exist if `F` and `G` are finite and `U` is infinite, but not in general. Equal kernels imply
  strong equivalence without them. The proofs of the converse use one for the s-kernel, two for the
  g-kernel and the c-kernel, and none for the a-kernel. Theorems that need fresh arguments assume
  them explicitly.
* To show that strong equivalence implies equal kernels, the literature gives a framework `H` for
  which `F ⊔ H` and `G ⊔ H` have different extensions. Here each such `H` has a lemma
  `exists_…_sup_iff…`, which says that the extensions of `K ⊔ H` reveal a property of the attacks of
  `K`, for every `K` with the given arguments. It is then applied to both `F` and `G`.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
* S. A. Gaggl, S. Woltran, *Strong equivalence for argumentation semantics based on conflict-free
  sets*, ECSQARU 2011.
* R. Baumann, T. Linsbichler, S. Woltran, *Verifiability of argumentation semantics*, COMMA 2016.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} {σ : Semantics U} {F G : AF U}

/-- `F` and `G` are (standard) equivalent under `σ`: they have the same `σ`-extensions. This
compares the two frameworks as they are, without extending them. -/
def Equivalent (σ : Semantics U) (F G : AF U) : Prop := σ F = σ G

/-- `F` and `G` are strongly equivalent under `σ`: for every framework `H`, the frameworks `F ⊔ H`
and `G ⊔ H` have the same `σ`-extensions. So `F` can be replaced by `G` inside any larger framework.
Oikarinen, Woltran (2011), Definition 2.

Note: `H` may be infinite. For finite `F` and `G` with enough fresh arguments this makes no
difference, since finite `H` already suffice to show that the kernels are equal. -/
def StronglyEquivalent (σ : Semantics U) (F G : AF U) : Prop :=
  ∀ H : AF U, σ (F ⊔ H) = σ (G ⊔ H)

/-- Strong equivalence is an equivalence relation: reflexive, symmetric and transitive. -/
theorem stronglyEquivalent_equivalence (σ : Semantics U) : Equivalence (StronglyEquivalent σ) where
  -- Each property holds because equality of the sets of extensions has it, for every `H`.
  refl _ _ := rfl
  symm h H := (h H).symm
  trans h₁ h₂ H := (h₁ H).trans (h₂ H)

/-- Strong equivalence implies standard equivalence, by choosing the empty framework for `H`. The
converse does not hold. -/
theorem StronglyEquivalent.equivalent (h : F.StronglyEquivalent σ G) : F.Equivalent σ G := by
  -- Adding the empty framework changes neither `F` nor `G`.
  have hbot := h ⊥
  rwa [sup_bot_eq, sup_bot_eq] at hbot

/-- Let `σ` be a semantics under which `{x}` is an extension whenever all arguments except `x`
attack themselves and nothing attacks `x`. If `F` and `G` are strongly equivalent under `σ`, then
every argument of `F` is one of `G`. This is used for the characterizations by the a-kernel
(`AF.admissibleKernel_eq_of_stronglyEquivalent`), the g-kernel
(`AF.groundedKernel_tfae`), and the s-kernel for stage semantics
(`AF.stableKernel_eq_iff_stronglyEquivalent_stage`).

Note: for `a ∈ A(F) \ A(G)`, the proofs of Oikarinen, Woltran (2011), Theorems 2 and 3, only add the
argument `a`. This needs a `σ`-extension of `G ⊔ H` to exist, which may fail for semi-stable
semantics if `G` is infinite. Here `H` also lets all other arguments attack themselves, so that
`{a}` is a `σ`-extension of `G ⊔ H`. No fresh argument is needed. -/
theorem args_subset_of_stronglyEquivalent
    (hσ : ∀ (K : AF U) (x : U), x ∈ K.args → (∀ c ∈ K.args, c ≠ x → K.Attacks c c) →
      (∀ c, ¬K.Attacks c x) → {x} ∈ σ K)
    (h : F.StronglyEquivalent σ G) : F.args ⊆ G.args := by
  intro a haF
  by_contra haG
  -- In `H`, all arguments except `a` attack themselves; `A` only contains the argument `a`.
  let B : Set U := (F.args ∪ G.args) \ {a}
  let H : AF U := AF(B, {(x, x) | x ∈ B})
  -- The attacks of `H`, written as a condition.
  have hH (x y : U) : H.Attacks x y ↔ x = y ∧ x ∈ B := by
    simp [H, and_comm]
  let A : AF U := AF({a}, ∅)
  -- `a` is an argument of `F`, so adding it to `F ⊔ H` changes nothing.
  have hF : F ⊔ (H ⊔ A) = F ⊔ H := by
    have hA : A ≤ F := ⟨singleton_subset_iff.2 haF, empty_subset _⟩
    rw [sup_comm H A, ← sup_assoc, sup_eq_left.2 hA]
  -- In `G ⊔ (H ⊔ A)`, all arguments except `a` attack themselves.
  have hself : ∀ c ∈ (G ⊔ (H ⊔ A)).args, c ≠ a → (G ⊔ (H ⊔ A)).Attacks c c := by
    rintro c (hc | hc | hc) hca
    · exact Or.inr (Or.inl ((hH c c).2 ⟨rfl, Or.inr hc, hca⟩))
    · exact Or.inr (Or.inl ((hH c c).2 ⟨rfl, hc⟩))
    · exact absurd hc hca
  -- Nothing attacks `a` there, since `a` is neither an argument of `G` nor of `H`.
  have hnot (c : U) : ¬(G ⊔ (H ⊔ A)).Attacks c a := by
    rintro (hca | hca | hca)
    · exact haG (G.att_subset hca).2
    · obtain ⟨rfl, hcB⟩ := (hH c a).1 hca
      exact hcB.2 rfl
    · exact hca
  -- So `{a}` is a `σ`-extension of `G ⊔ (H ⊔ A)`.
  have hmem := hσ _ a (Or.inr (Or.inr rfl)) hself hnot
  -- By strong equivalence, it is one of `F ⊔ (H ⊔ A) = F ⊔ H`, and hence of `G ⊔ H`.
  rw [← h (H ⊔ A), hF, h H] at hmem
  -- But `a` is not an argument of `G ⊔ H`.
  rcases σ.subset_args _ _ hmem rfl with haG' | haB
  · exact haG haG'
  · exact haB.2 rfl

end AF

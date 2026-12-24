/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Propositional.Entailment
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Compactness and definability in propositional logic

The compactness theorem of propositional logic over an arbitrary set of atoms, and the definability
of all sets of interpretations by single formulas over finitely many atoms.

## Main results

* `PL.satisfiable_iff_forall_finite`: a set of formulas is satisfiable iff all of its finite subsets
  are. Enderton (2001), Section 1.7.
* `PL.Formula.exists_satisfies_iff_mem`: over finitely many atoms, every set of interpretations is
  the set of models of a formula.

## References

* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press (2001).
-/

@[expose] public section

namespace PL

open Formula Filter

variable {U : Type*}

/-- Compactness theorem of propositional logic: `Γ` is satisfiable iff every finite subset of `Γ` is
satisfiable. Enderton (2001), Section 1.7.

Deviation: Enderton extends `Γ` to a maximal finitely satisfiable set, for countably many atoms;
this proof takes the limit of models of the finite subsets along an ultrafilter, which works for
arbitrarily many atoms. -/
theorem satisfiable_iff_forall_finite {Γ : Set (Formula U)} :
    Satisfiable Γ ↔ ∀ Δ ⊆ Γ, Δ.Finite → Satisfiable Δ := by
  classical
  -- (→) A subset of a satisfiable set is satisfiable.
  refine ⟨fun h Δ hΔ _ ↦ h.mono hΔ, fun h ↦ ?_⟩
  -- (←) Choose a model `J s` for the part of `Γ` in each finite set `s` of formulas.
  have hs : ∀ s : Finset (Formula U), Satisfiable {φ | φ ∈ s ∧ φ ∈ Γ} := fun s ↦
    h _ (fun _ hφ ↦ hφ.2) (s.finite_toSet.subset fun _ hφ ↦ hφ.1)
  choose J hJ using hs
  -- Let `𝒰` be an ultrafilter that contains all sets `{s | s₀ ⊆ s}`, and let `I` be the limit of
  -- the interpretations `J s`: an atom is true in `I` iff it is true in `𝒰`-almost all `J s`.
  let 𝒰 : Ultrafilter (Finset (Formula U)) := Ultrafilter.of atTop
  let I : Set U := {p | ∀ᶠ s in (𝒰 : Filter (Finset (Formula U))), p ∈ J s}
  -- Then every formula is true in `I` iff it is true in `𝒰`-almost all `J s`.
  have hI : ∀ φ : Formula U, I ⊨ φ ↔ ∀ᶠ s in (𝒰 : Filter (Finset (Formula U))), J s ⊨ φ := by
    intro φ
    induction φ with
    -- An atom: by definition of `I`.
    | atom p => rfl
    -- `⊥` is true nowhere, `⊤` everywhere.
    | bot => simp [𝒰.neBot.ne]
    | top => simp
    -- Negation: an ultrafilter contains a set or its complement.
    | not φ ih => rw [satisfies_not, ih, ← Ultrafilter.eventually_not]; rfl
    -- Conjunction: a filter is closed under intersections.
    | and φ ψ ihφ ihψ => exact (and_congr ihφ ihψ).trans eventually_and.symm
    -- Disjunction: an ultrafilter that contains a union contains one of the parts.
    | or φ ψ ihφ ihψ => exact (or_congr ihφ ihψ).trans Ultrafilter.eventually_or.symm
    -- Implication: combine the arguments for negation and disjunction.
    | imp φ ψ ihφ ihψ => exact (imp_congr ihφ ihψ).trans Ultrafilter.eventually_imp.symm
  -- `I` is a model of `Γ`: a formula `φ ∈ Γ` is true in `J s` for all `s` that contain `φ`.
  refine ⟨I, fun φ hφ ↦ (hI φ).2 (Ultrafilter.of_le atTop ?_)⟩
  filter_upwards [eventually_ge_atTop {φ}] with s hsφ
  exact hJ s φ ⟨hsφ (Finset.mem_singleton_self φ), hφ⟩

/-- Over finitely many atoms, every interpretation `I` is the only model of some formula. -/
theorem Formula.exists_satisfies_iff_eq [Finite U] (I : Set U) :
    ∃ φ : Formula U, ∀ J, J ⊨ φ ↔ J = I := by
  -- More generally, for every finite set `s` of atoms there is a formula whose models are the
  -- interpretations that agree with `I` on `s`.
  have h : ∀ s : Set U, s.Finite → ∃ φ : Formula U, ∀ J, J ⊨ φ ↔ ∀ p ∈ s, p ∈ J ↔ p ∈ I := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    -- No atoms: all interpretations agree with `I`.
    | empty => exact ⟨⊤, by simp⟩
    -- One more atom `p`: add the literal over `p` that is true in `I`.
    | @insert p s _ _ ih =>
      obtain ⟨φ, hφ⟩ := ih
      by_cases hp : p ∈ I
      · -- `p` is true in `I`: add `p`.
        exact ⟨atom p ⊓ φ, fun J ↦ by simp [hφ, hp]⟩
      · -- `p` is false in `I`: add `∼p`.
        exact ⟨∼(atom p) ⊓ φ, fun J ↦ by simp [hφ, hp]⟩
  -- For the set of all atoms, agreeing with `I` means being equal to `I`.
  obtain ⟨φ, hφ⟩ := h Set.univ Set.finite_univ
  exact ⟨φ, fun J ↦ (hφ J).trans (by simp [Set.ext_iff])⟩

/-- Over finitely many atoms, every set `N` of interpretations is the set of models of a formula. -/
theorem Formula.exists_satisfies_iff_mem [Finite U] (N : Set (Set U)) :
    ∃ φ : Formula U, ∀ J, J ⊨ φ ↔ J ∈ N := by
  -- Induction on the finite set `N`.
  induction N, N.toFinite using Set.Finite.induction_on with
  -- No interpretations: `⊥` has no models.
  | empty => exact ⟨⊥, by simp⟩
  -- One more interpretation `I`: take the disjunction with a formula whose only model is `I`.
  | @insert I N _ _ ih =>
    obtain ⟨φ, hφ⟩ := ih
    obtain ⟨ψ, hψ⟩ := exists_satisfies_iff_eq I
    exact ⟨ψ ⊔ φ, fun J ↦ by simp [hφ, hψ]⟩

end PL

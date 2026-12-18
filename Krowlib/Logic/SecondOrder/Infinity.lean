/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.SecondOrder.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Infinity is definable in second-order logic

The second-order sentence "there is an injective, non-surjective function" (Dedekind infinity)
holds in a structure iff its domain is infinite. By compactness no first-order sentence does this,
so second-order logic is more expressive than first-order logic.

## Main definitions

* `SOL.Sentence.infinite L`: Dedekind's infinity axiom as a second-order sentence over `L`, using
  equality and a binary relation variable for the graph of the function.

## Main results

* `SOL.Sentence.realize_infinite_iff`: `M ⊨ infinite L` iff `M` is infinite.

## References

* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press (2001),
  Section 4.1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SOL

universe u v z

variable (L : Language.{u, v})

namespace Sentence

open Formula

/-- The relation variable `F`, applied to two bound variables: `F(xᵢ, xⱼ)`. -/
abbrev appF {n : ℕ} (i j : Fin n) : Formula L Empty n [2] := app .zero ![&i, &j]

/-- Dedekind's infinity axiom: there is a binary relation `F` that is the graph of a total,
injective and non-surjective function. -/
def infinite : Sentence L :=
  ex₂ 2 <|
    -- `F` is total: `∀x ∃y F(x, y)`.
    all (Formula.ex (appF L 0 1)) ⊓
    -- `F` is functional: `∀x ∀y ∀z (F(x, y) ∧ F(x, z) → y = z)`.
    all (all (all (appF L 0 1 ⊓ appF L 0 2 ⟹ equal &1 &2))) ⊓
    -- `F` is injective: `∀x ∀y ∀z (F(x, z) ∧ F(y, z) → x = y)`.
    all (all (all (appF L 0 2 ⊓ appF L 1 2 ⟹ equal &0 &1))) ⊓
    -- `F` is not surjective: `∃y ∀x ¬F(x, y)`.
    Formula.ex (all ∼(appF L 1 0))

variable {L} {M : Type z} [L.Structure M]

omit [L.Structure M] in
/-- Applying a function to the entries of a pair gives the pair of values. -/
private theorem comp_pair {β : Type*} (g : β → M) (a b : β) :
    (fun i ↦ g (![a, b] i)) = ![g a, g b] := by
  -- Compare both pairs at the two indices `0` and `1`, where both sides agree by definition.
  ext i; fin_cases i <;> rfl

/-- The meaning of `infinite`, with the quantifiers spelled out. -/
theorem realize_infinite :
    (infinite L).Realize M ↔ ∃ F : Set (Fin 2 → M),
      (∀ x, ∃ y, ![x, y] ∈ F) ∧
      (∀ x y z, ![x, y] ∈ F → ![x, z] ∈ F → y = z) ∧
      (∀ x y z, ![x, z] ∈ F → ![y, z] ∈ F → x = y) ∧
      ∃ y, ∀ x, ![x, y] ∉ F := by
  -- Unfold the semantics of the quantifiers and connectives of `infinite`.
  simp only [Sentence.Realize, infinite, appF, SOL.Formula.realize_ex₂,
    SOL.Formula.realize_inf, SOL.Formula.realize_all, SOL.Formula.realize_ex,
    SOL.Formula.realize_imp, SOL.Formula.realize_app, SOL.Formula.realize_equal,
    SOL.Formula.realize_not, RelAssignment.cons_zero, and_imp, and_assoc]
  -- Both sides quantify over the relation `F`; compare them for a fixed `F`.
  refine exists_congr fun F ↦ ?_
  -- Evaluate the variable terms `&i`: the pairs of terms become pairs of their values.
  simp only [comp_pair, Term.realize, Function.comp_apply, Sum.elim_inr]
  -- Read off the values of the bound variables from the assignments built by `Fin.snoc`.
  simp [Fin.snoc]

/-- Dedekind's characterization: a type is infinite iff it has an injective, non-surjective
self-map. -/
theorem infinite_iff_exists_injective_not_surjective :
    Infinite M ↔ ∃ f : M → M, f.Injective ∧ ¬f.Surjective := by
  constructor
  · -- (→) An infinite `M` has as many elements as `Option M`, which has one more element.
    intro _
    obtain ⟨e⟩ : Nonempty (Option M ≃ M) := Cardinal.eq.1 <| by
      -- `#(Option M) = #M + 1 = #M`, since `#M` is infinite.
      rw [Cardinal.mk_option]
      exact Cardinal.add_one_eq (Cardinal.aleph0_le_mk M)
    -- Map `x` to the image of `some x` under the bijection `e`: an injective map.
    refine ⟨e ∘ some, e.injective.comp (Option.some_injective M), fun h ↦ ?_⟩
    -- It misses the image of `none`: otherwise `some x = none` for some `x`.
    obtain ⟨x, hx⟩ := h (e none)
    exact Option.some_ne_none x (e.injective hx)
  · -- (←) On a finite type, every injective self-map is surjective.
    rintro ⟨f, hinj, hsurj⟩
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hsurj (Finite.injective_iff_surjective.1 hinj)

/-- `infinite L` holds exactly in the infinite structures. -/
theorem realize_infinite_iff : (infinite L).Realize M ↔ Infinite M := by
  -- Spell out `infinite L`, and characterize infinity by Dedekind's criterion.
  rw [realize_infinite, infinite_iff_exists_injective_not_surjective]
  constructor
  · -- (→) Let `F` be the graph of a total, functional, injective, non-surjective relation.
    rintro ⟨F, htot, hfun, hinj, y₀, hy₀⟩
    -- Totality gives a function `f` with `F(x, f x)` for all `x`.
    choose f hf using htot
    -- `f` is injective: from `f x = f y`, both `F(x, f x)` and `F(y, f x)` hold, so `x = y`.
    refine ⟨f, fun x y hxy ↦ hinj x y (f x) (hf x) (hxy ▸ hf y), fun h ↦ ?_⟩
    -- `f` is not surjective: `f x = y₀` would give `F(x, y₀)`, which no `x` satisfies.
    obtain ⟨x, hx⟩ := h y₀
    exact hy₀ x (hx ▸ hf x)
  · -- (←) Take the graph `{(x, y) | y = f x}` of an injective, non-surjective `f`.
    rintro ⟨f, hinj, hsurj⟩
    -- It is total, since `(x, f x)` is in the graph.
    refine ⟨{w | w 1 = f (w 0)}, fun x ↦ ⟨f x, by simp⟩, fun x y z hy hz ↦ ?_,
      fun x y z hx hy ↦ ?_, ?_⟩
    · -- It is functional: `y = f x` and `z = f x` give `y = z`.
      simp_all
    · -- It is injective: `z = f x` and `z = f y` give `f x = f y`, hence `x = y`.
      exact hinj (by simp_all)
    · -- It misses a value `y` that `f` misses: `(x, y)` in the graph would mean `y = f x`.
      obtain ⟨y, hy⟩ := not_forall.1 hsurj
      exact ⟨y, fun x hx ↦ hy ⟨x, by simp_all⟩⟩

end Sentence

end SOL

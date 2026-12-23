/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Admissible
public import Krowlib.FormalArgumentation.AF.Principles.LanguageIndependence
public import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for isomorphisms and language independence

* The definition agrees with the literal one from the literature, where an isomorphism is only
  defined on the arguments.
* A semantics that singles out an argument by its name violates language independence.
* An isomorphism between different universes transfers an extension from `Fin 2` to `ℕ`.

## References

* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
-/

@[expose] public section

namespace AF.Examples

open Set

/-! ### Comparison with the literature -/

/-- Language independence agrees with van der Torre, Vesic (2018), Principle 1 read literally, where
an isomorphism is a bijection `m` between the argument sets. -/
theorem languageIndependence_iff_equiv {U : Type*} (σ : Semantics U) :
    σ.LanguageIndependence ↔
      ∀ (F G : AF U) (m : F.args ≃ G.args),
        (∀ a b : F.args, F.Attacks a b ↔ G.Attacks (m a) (m b)) →
          σ G = {T | ∃ E ∈ σ F, {b | ∃ a : F.args, (a : U) ∈ E ∧ (m a : U) = b} = T} := by
  classical
  constructor
  · intro h F G e he
    -- Extend the bijection to all of `U` by the identity.
    let m : U → U := fun x ↦ if hx : x ∈ F.args then e ⟨x, hx⟩ else x
    have hme : ∀ x (hx : x ∈ F.args), m x = e ⟨x, hx⟩ := fun x hx ↦ by simp [m, hx]
    have hm : IsIsomorphism m F G := by
      refine ⟨⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩, fun a ha b hb ↦ ?_⟩
      · rw [hme x hx]
        exact (e _).property
      · rw [hme x hx, hme y hy] at hxy
        simpa using e.injective (Subtype.ext hxy)
      · exact ⟨e.symm ⟨y, hy⟩, (e.symm _).property, by rw [hme _ (e.symm ⟨y, hy⟩).property]; simp⟩
      · rw [hme a ha, hme b hb]
        exact he ⟨a, ha⟩ ⟨b, hb⟩
    rw [h F G m hm]
    ext T
    refine exists_congr fun E ↦ and_congr_right fun hE ↦ ?_
    have himage : m '' E = {b | ∃ a : F.args, (a : U) ∈ E ∧ (e a : U) = b} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, σ.subset_args F E hE hx⟩, hx, (hme x _).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, hme x x.property⟩
    rw [himage]
  · intro h F G m hm
    rw [h F G (hm.bijOn.equiv m) fun a b ↦ hm.attacks_iff a a.property b b.property]
    ext T
    refine exists_congr fun E ↦ and_congr_right fun hE ↦ ?_
    have himage : {b | ∃ a : F.args, (a : U) ∈ E ∧ (hm.bijOn.equiv m a : U) = b} = m '' E := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, σ.subset_args F E hE hx⟩, hx, rfl⟩
    rw [himage]

/-! ### A semantics that depends on names -/

/-- The semantics whose only extension contains `0` if it is an argument, and nothing else. -/
def onlyZero : Semantics (Fin 2) where
  extensions F := {F.args ∩ {0}}
  subset_args _ _ h := by
    rw [mem_singleton_iff.1 h]
    exact inter_subset_left

/-- `onlyZero` violates language independence: swapping the two arguments of `0 ⇄ 1` is an
isomorphism, but maps the extension `{0}` to `{1}`. -/
theorem onlyZero_not_languageIndependence : ¬onlyZero.LanguageIndependence := by
  intro h
  have hm : IsIsomorphism (Equiv.swap (0 : Fin 2) 1) twoCycle twoCycle := by
    -- All elements of the universe are arguments.
    have hargs : twoCycle.args = univ := by ext x; fin_cases x <;> simp
    refine ⟨hargs ▸ (Equiv.swap 0 1).bijective.bijOn_univ, fun a _ b _ ↦ ?_⟩
    rw [twoCycle_attacks_iff, twoCycle_attacks_iff]
    simp
  have h0 : (twoCycle.args ∩ {0} : Set (Fin 2)) ∈ onlyZero twoCycle := rfl
  rw [h _ _ _ hm] at h0
  obtain ⟨E, hE, hE0⟩ := h0
  obtain rfl : E = twoCycle.args ∩ {0} := hE
  have h1 : (1 : Fin 2) ∈ twoCycle.args ∩ {0} := hE0 ▸ ⟨0, ⟨by simp, rfl⟩, by simp⟩
  simp at h1

/-! ### Different universes -/

/-- The mutual attack `5 ⇄ 7` over `ℕ`. -/
def natCycle : AF ℕ := AF({5, 7}, {(5, 7), (7, 5)})

/-- Renaming `0` to `5` and `1` to `7` is an isomorphism from `0 ⇄ 1` to `5 ⇄ 7`. -/
theorem natCycle_isIsomorphism :
    IsIsomorphism (fun i : Fin 2 ↦ if i = 0 then 5 else 7) twoCycle natCycle := by
  refine ⟨⟨fun i _ ↦ ?_, fun i _ j _ hij ↦ ?_, fun n hn ↦ ?_⟩, fun i _ j _ ↦ ?_⟩
  · fin_cases i <;> simp [natCycle]
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rcases hn with rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
  · fin_cases i <;> fin_cases j <;> simp [natCycle, attacks_iff]

/-- `{5}` is admissible in `5 ⇄ 7`, since `{0}` is admissible in `0 ⇄ 1`. -/
theorem natCycle_isAdmissible : natCycle.IsAdmissible {5} := by
  simpa using (natCycle_isIsomorphism.isAdmissible_image_iff (by simp)).2
    twoCycle_isAdmissible_zero

end AF.Examples

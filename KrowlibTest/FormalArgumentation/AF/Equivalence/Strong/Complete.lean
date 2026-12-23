/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Equivalence.Strong.Complete
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for strong equivalence under complete semantics

## Main results

* `AF.Examples.woltran12_not_equivalent`: `0 → 0, 0 → 1, 1 → 0` has other complete extensions than
  its a-kernel and its g-kernel.
* `AF.Examples.woltran13_stronglyEquivalent`: two different frameworks that are strongly equivalent
  under complete semantics.
* `AF.Examples.stronglyEquivalent_complete_completeKernel_ne`: the characterization
  `AF.completeKernel_eq_iff_stronglyEquivalent` fails without fresh arguments.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
-/

@[expose] public section

namespace AF.Examples

open Set

/-! ### The a-kernel and the g-kernel are too weak -/

/-- The framework `0 → 0, 0 → 1, 1 → 0`. Oikarinen, Woltran (2011), Example 12 (`G`), with the
arguments `a, b` numbered `0, 1`. -/
abbrev woltran12G : AF (Fin 2) := AF({0, 1}, {(0, 0), (0, 1), (1, 0)})

/-- The framework `0 → 0, 1 → 0`. Oikarinen, Woltran (2011), Example 12 (`G^aκ`). -/
abbrev woltran12A : AF (Fin 2) := AF({0, 1}, {(0, 0), (1, 0)})

/-- The framework `0 → 0, 0 → 1`. Oikarinen, Woltran (2011), Example 12 (`G^gκ`). -/
abbrev woltran12K : AF (Fin 2) := AF({0, 1}, {(0, 0), (0, 1)})

/-- `0 → 0, 0 → 1, 1 → 0` has the complete extensions `∅` and `{1}`. Its a-kernel only has `{1}`,
and its g-kernel only `∅`. So neither kernel preserves the complete extensions.
Oikarinen, Woltran (2011), Example 12, with the arguments `a, b` numbered `0, 1`. -/
theorem woltran12_not_equivalent :
    woltran12G.admissibleKernel = woltran12A ∧ woltran12G.groundedKernel = woltran12K ∧
      ¬woltran12G.Equivalent Semantics.complete woltran12A ∧
      ¬woltran12G.Equivalent Semantics.complete woltran12K := by
  -- `∅` and `{1}` are complete in `G`, but each is missing in one of the kernels.
  have hG₀ : woltran12G.IsComplete ∅ := by decide
  have hG₁ : woltran12G.IsComplete {1} := by decide
  have hA₀ : ¬woltran12A.IsComplete ∅ := by decide
  have hK₁ : ¬woltran12K.IsComplete {1} := by decide
  refine ⟨?_, ?_, fun h ↦ hA₀ ((Set.ext_iff.1 h ∅).1 hG₀),
    fun h ↦ hK₁ ((Set.ext_iff.1 h {1}).1 hG₁)⟩
  · -- The a-kernel removes only `(0, 1)`.
    ext p
    · rfl
    · obtain ⟨a, b⟩ := p
      change woltran12G.admissibleKernel.Attacks a b ↔ woltran12A.Attacks a b
      rw [admissibleKernel_attacks]
      revert a b
      decide
  · -- The g-kernel removes only `(1, 0)`.
    ext p
    · rfl
    · obtain ⟨a, b⟩ := p
      change woltran12G.groundedKernel.Attacks a b ↔ woltran12K.Attacks a b
      rw [groundedKernel_attacks]
      revert a b
      decide

/-! ### Attacks between self-attacking arguments do not matter -/

/-- The framework `0 ⇄ 1, 1 → 1, 1 → 2, 2 → 2`. Oikarinen, Woltran (2011), Example 13 (`F`), with
the arguments `a, b, c` numbered `0, 1, 2`. -/
abbrev woltran13F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 0), (1, 1), (1, 2), (2, 2)})

/-- The framework `0 ⇄ 1, 1 → 1, 2 → 1, 2 → 2`. Oikarinen, Woltran (2011), Example 13 (`G`), with
the arguments `a, b, c` numbered `0, 1, 2`. -/
abbrev woltran13G : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 0), (1, 1), (2, 1), (2, 2)})

/-- The two frameworks are different, but strongly equivalent under complete semantics: they only
differ in attacks between the self-attacking arguments `1` and `2`, so they have the same c-kernel.
Oikarinen, Woltran (2011), Example 13. -/
theorem woltran13_stronglyEquivalent :
    woltran13F ≠ woltran13G ∧ woltran13F.StronglyEquivalent Semantics.complete woltran13G := by
  constructor
  · -- Only the first framework contains the attack `(1, 2)`.
    intro h
    have hF : woltran13F.Attacks 1 2 := by decide
    have hG : ¬woltran13G.Attacks 1 2 := by decide
    exact hG (h ▸ hF)
  · -- Compare the attacks of the c-kernels.
    refine stronglyEquivalent_complete_of_completeKernel_eq ?_
    ext p
    · rfl
    · obtain ⟨a, b⟩ := p
      change woltran13F.completeKernel.Attacks a b ↔ woltran13G.completeKernel.Attacks a b
      rw [completeKernel_attacks, completeKernel_attacks]
      revert a b
      decide

/-! ### The fresh argument is needed -/

/-- The framework `0 → 0, 0 ⇄ 1, 1 ⇄ 2, 2 → 2`. Oikarinen, Woltran (2011), Example 19 (`F`), with
the arguments `a, b, c` numbered `0, 1, 2`. -/
abbrev woltran19F : AF (Fin 3) :=
  AF({0, 1, 2}, {(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2)})

/-- The framework `0 → 0, 1 → 0, 1 ⇄ 2, 2 → 2`. Oikarinen, Woltran (2011), Example 19 (`G`), with
the arguments `a, b, c` numbered `0, 1, 2`. -/
abbrev woltran19G : AF (Fin 3) := AF({0, 1, 2}, {(0, 0), (1, 0), (1, 2), (2, 1), (2, 2)})

/-- `AF.completeKernel_eq_iff_stronglyEquivalent` fails without fresh arguments: over the universe
`{0, 1, 2}`, the frameworks `woltran19F` and `woltran19G` are strongly equivalent under complete
semantics, but their c-kernels differ. Oikarinen, Woltran (2011), Example 19.

Note: Oikarinen, Woltran (2011) do not restrict the universe, but only add frameworks `H` with the
arguments `a`, `b` and `c`. Here every `H` is of this form, since there are no other arguments. -/
theorem stronglyEquivalent_complete_completeKernel_ne :
    woltran19F.StronglyEquivalent Semantics.complete woltran19G ∧
      woltran19F.completeKernel ≠ woltran19G.completeKernel := by
  constructor
  · intro H
    -- In every framework `K` that contains `G`, the complete extensions are `∅`, and `{1}` if `1`
    -- does not attack itself.
    have hcomplete {K : AF (Fin 3)} (hK : woltran19G ≤ K) (E : Set (Fin 3)) :
        K.IsComplete E ↔ E = ∅ ∨ (¬K.Attacks 1 1 ∧ E = {1}) := by
      have h00 : K.Attacks 0 0 := hK.2 (by simp)
      have h10 : K.Attacks 1 0 := hK.2 (by simp)
      have h12 : K.Attacks 1 2 := hK.2 (by simp)
      have h21 : K.Attacks 2 1 := hK.2 (by simp)
      have h22 : K.Attacks 2 2 := hK.2 (by simp)
      constructor
      · -- "⇒": `0` and `2` attack themselves, so a conflict-free set is contained in `{1}`.
        intro hE
        have hcf := hE.isAdmissible.isConflictFree
        have hsub : E ⊆ {1} := by
          intro x hx
          fin_cases x
          · exact absurd h00 (hcf.not_attacks 0 hx 0 hx)
          · rfl
          · exact absurd h22 (hcf.not_attacks 2 hx 2 hx)
        rcases subset_singleton_iff_eq.1 hsub with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨hcf.not_attacks 1 rfl 1 rfl, rfl⟩
      · rintro (rfl | ⟨h11, rfl⟩)
        · -- `∅` is complete, since every argument is attacked.
          refine ⟨isAdmissible_empty, fun x _ hx ↦ ?_⟩
          have hatt : ∃ y, K.Attacks y x := by
            fin_cases x
            · exact ⟨0, h00⟩
            · exact ⟨2, h21⟩
            · exact ⟨2, h22⟩
          obtain ⟨y, hy⟩ := hatt
          obtain ⟨z, hz, -⟩ := hx y hy
          exact hz.elim
        · refine ⟨⟨⟨singleton_subset_iff.2 (K.att_subset h12).1, ?_⟩, ?_⟩, ?_⟩
          · -- `{1}` is conflict-free, since `1` does not attack itself.
            rintro _ rfl _ rfl
            exact h11
          · -- `1` attacks all of its possible attackers, `0` and `2`.
            rintro _ rfl y hy
            fin_cases y
            · exact ⟨1, rfl, h10⟩
            · exact absurd hy h11
            · exact ⟨1, rfl, h12⟩
          · -- `{1}` does not defend `0` and `2`: `1` attacks both and is not attacked by itself.
            intro x _ hx
            have hno (h : K.Attacks 1 x) : False := by
              obtain ⟨_, rfl, h'⟩ := hx 1 h
              exact h11 h'
            fin_cases x
            · exact (hno h10).elim
            · rfl
            · exact (hno h12).elim
    -- Both unions contain `G`, and `1` attacks itself in them iff it does so in `H`.
    have hle : woltran19G ≤ woltran19F := by
      refine ⟨subset_rfl, ?_⟩
      rintro ⟨a, b⟩
      revert a b
      decide
    ext E
    rw [Semantics.mem_complete, Semantics.mem_complete, hcomplete (hle.trans le_sup_left),
      hcomplete le_sup_left]
    simp
  · -- The attack `(0, 1)` is kept in the first c-kernel, since `1` does not attack itself.
    intro h
    have h01 : woltran19F.completeKernel.Attacks 0 1 := by
      simp [completeKernel_attacks]
    rw [h] at h01
    simp [completeKernel_attacks] at h01

end AF.Examples

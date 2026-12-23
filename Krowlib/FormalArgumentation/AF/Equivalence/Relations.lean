/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Classes.Cycles
public import Krowlib.FormalArgumentation.AF.Equivalence.Complete

/-!
# Relations between strong equivalence under different semantics

The kernels show how strong equivalence under one semantics relates to strong equivalence under
another. They only remove attacks that involve self-attacking arguments, so strongly equivalent
self-loop free frameworks are equal.

## Main results

* `AF.stronglyEquivalent_stable_of_admissible`: strong equivalence under admissible, preferred,
  ideal, semi-stable or eager semantics implies strong equivalence under stable semantics.
  Oikarinen, Woltran (2011), Theorem 5(1).
* `AF.stronglyEquivalent_complete_iff`: strong equivalence under complete semantics is strong
  equivalence under grounded semantics and one of these five semantics.
  Oikarinen, Woltran (2011), Theorem 5(2).
* `AF.IsSelfLoopFree.kernels_eq_self`: a self-loop free framework is equal to its kernels.
  Oikarinen, Woltran (2011), Lemma 12.
* `AF.IsSelfLoopFree.eq_iff_stronglyEquivalent`: self-loop free frameworks are strongly equivalent
  iff they are equal. Oikarinen, Woltran (2011), Theorem 6.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
-/

@[expose] public section

namespace AF

variable {U : Type*} {F G : AF U} {σ : Semantics U}

/-! ### Relations between the semantics -/

/-- Strong equivalence under admissible, preferred, ideal, semi-stable or eager semantics implies
strong equivalence under stable semantics. Oikarinen, Woltran (2011), Theorem 5(1). -/
theorem stronglyEquivalent_stable_of_admissible
    (hσ : σ ∈ ({.admissible, .preferred, .ideal, .semiStable, .eager} : Set (Semantics U)))
    (h : F.StronglyEquivalent σ G) : F.StronglyEquivalent Semantics.stable G :=
  -- The frameworks have the same a-kernel, and hence the same s-kernel.
  stronglyEquivalent_stable_of_stableKernel_eq
    (stableKernel_eq_of_admissibleKernel_eq ((admissibleKernel_eq_iff_stronglyEquivalent hσ).2 h))

/-- Two frameworks are strongly equivalent under complete semantics iff they are so under grounded
semantics and under `σ`, where `σ` is admissible, preferred, ideal, semi-stable or eager semantics,
if there is a fresh argument. Oikarinen, Woltran (2011), Theorem 5(2). -/
theorem stronglyEquivalent_complete_iff
    (hσ : σ ∈ ({.admissible, .preferred, .ideal, .semiStable, .eager} : Set (Semantics U)))
    (hfresh : ∃ c, c ∉ F.args ∧ c ∉ G.args) :
    F.StronglyEquivalent Semantics.complete G ↔
      F.StronglyEquivalent σ G ∧ F.StronglyEquivalent Semantics.grounded G := by
  rw [← admissibleKernel_eq_iff_stronglyEquivalent hσ]
  constructor
  · -- "⇒": the same complete extensions give the same preferred and grounded extensions.
    exact fun h ↦ ⟨(admissibleKernel_eq_iff_stronglyEquivalent (σ := .preferred) (by simp)).2
      fun H ↦ Equivalent.preferred_of_complete (h H), fun H ↦ Equivalent.grounded_of_complete (h H)⟩
  · -- "⇐": the frameworks have the same c-kernel.
    exact fun ⟨hak, hgr⟩ ↦ stronglyEquivalent_complete_of_completeKernel_eq
      (completeKernel_eq_of_stronglyEquivalent_grounded hfresh hak hgr)

/-! ### Self-loop free frameworks -/

/-- A self-loop free framework is equal to its s-kernel, a-kernel, c-kernel and g-kernel.
Oikarinen, Woltran (2011), Lemma 12. -/
theorem IsSelfLoopFree.kernels_eq_self (hF : F.IsSelfLoopFree) :
    F.stableKernel = F ∧ F.admissibleKernel = F ∧ F.completeKernel = F ∧ F.groundedKernel = F := by
  -- No argument attacks itself.
  unfold IsSelfLoopFree at hF
  -- Each kernel keeps the arguments, and only removes attacks that involve a self-attacking
  -- argument.
  exact ⟨AF.ext rfl (Set.ext fun ⟨a, b⟩ ↦ stableKernel_attacks.trans (by simp [hF, attacks_iff])),
    AF.ext rfl (Set.ext fun ⟨a, b⟩ ↦ admissibleKernel_attacks.trans (by simp [hF, attacks_iff])),
    AF.ext rfl (Set.ext fun ⟨a, b⟩ ↦ completeKernel_attacks.trans (by simp [hF, attacks_iff])),
    AF.ext rfl (Set.ext fun ⟨a, b⟩ ↦ groundedKernel_attacks.trans (by simp [hF, attacks_iff]))⟩

/-- Two self-loop free frameworks are equal iff they are strongly equivalent under `σ`, where
`σ` is stable, admissible, preferred, ideal, semi-stable, eager, complete or grounded semantics, if
there is a fresh argument. Oikarinen, Woltran (2011), Theorem 6. -/
theorem IsSelfLoopFree.eq_iff_stronglyEquivalent
    (hσ : σ ∈ ({.stable, .admissible, .preferred, .ideal, .semiStable, .eager, .complete,
      .grounded} : Set (Semantics U)))
    (hF : F.IsSelfLoopFree) (hG : G.IsSelfLoopFree)
    (hfresh : ∃ c, c ∉ F.args ∧ c ∉ G.args) : F = G ↔ F.StronglyEquivalent σ G := by
  -- "⇒" is reflexivity. For "⇐", let `F` and `G` be strongly equivalent.
  refine ⟨fun h ↦ h ▸ (stronglyEquivalent_equivalence σ).refl F, fun h ↦ ?_⟩
  -- Both frameworks are equal to their kernels.
  obtain ⟨hsF, haF, hcF, -⟩ := hF.kernels_eq_self
  obtain ⟨hsG, haG, hcG, -⟩ := hG.kernels_eq_self
  -- The five semantics that are characterized by the a-kernel.
  have hadm (hσ : σ ∈ ({.admissible, .preferred, .ideal, .semiStable, .eager} :
      Set (Semantics U))) : F = G := by
    rw [← haF, ← haG]
    exact (admissibleKernel_eq_iff_stronglyEquivalent hσ).2 h
  rcases hσ with rfl | hσ | hσ | hσ | hσ | hσ | rfl | rfl
  · -- Stable semantics: the s-kernels are equal.
    rw [← hsF, ← hsG]
    exact (stableKernel_eq_iff_stronglyEquivalent hfresh).2 h
  · exact hadm (by simp [hσ])
  · exact hadm (by simp [hσ])
  · exact hadm (by simp [hσ])
  · exact hadm (by simp [hσ])
  · exact hadm (by simp [hσ])
  · -- Complete semantics: the c-kernels are equal.
    rw [← hcF, ← hcG]
    exact (completeKernel_eq_iff_stronglyEquivalent hfresh).2 h
  · -- Grounded semantics: no argument attacks itself, so all attacks agree.
    obtain ⟨hargs, -, hatt⟩ := attacks_iff_of_stronglyEquivalent_grounded hfresh h
    exact AF.ext hargs (Set.ext fun ⟨a, b⟩ ↦ hatt a b (hF b))

end AF

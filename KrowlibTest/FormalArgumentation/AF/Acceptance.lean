/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel, Jonas Klein
-/
module

public import KrowlibTest.FormalArgumentation.AF.Grounded
public import KrowlibTest.FormalArgumentation.AF.Stable
public import Krowlib.FormalArgumentation.AF.Semantics.Acceptance
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for credulous and skeptical acceptance

Concrete checks on small frameworks:
* `chain` (`0 → 1 → 2`): `0` is skeptically complete, while `1` is not even credulously complete.
* `twoCycle` (`0 ⇄ 1`, Nixon diamond): `0` is credulously preferred, but neither skeptically
  preferred nor skeptically complete.
* `selfLoop` (`0 → 0`): no stable extension exists, so `0` is vacuously skeptically stable while
  not credulously stable (confirming that `(σ F).Nonempty` is needed for skeptical ⇒ credulous).
* `loneSelfLoop` (`0 → 0` inside `Fin 2`, where `1` is not an argument): even when no stable
  extension exists, the non-argument `1` is not skeptically stable, checking the `a ∈ F.args`
  guard in `SkepticallyAccepted`.
-/

@[expose] public section

namespace AF.Examples

open Set

/-! ### Chain `0 → 1 → 2` -/

/-- In `0 → 1 → 2`, `0` is skeptically accepted under complete semantics. -/
theorem chain_skepticallyAccepted_complete_zero :
    chain.SkepticallyAccepted Semantics.complete 0 :=
  (skepticallyAccepted_complete_iff_mem_grounded chain_isGrounded_zero_two).2 (by simp)

/-- In `0 → 1 → 2`, `1` is not credulously accepted under complete semantics: `0` belongs to every
complete extension and attacks `1`. -/
theorem chain_not_credulouslyAccepted_complete_one :
    ¬chain.CredulouslyAccepted Semantics.complete 1 := by
  rintro ⟨E, hE, h1E⟩
  have h0E : (0 : Fin 3) ∈ E := chain_skepticallyAccepted_complete_zero.2 E hE
  exact hE.isAdmissible.isConflictFree.not_attacks 0 h0E 1 h1E (by simp [chain_attacks_iff])

/-! ### Nixon diamond `0 ⇄ 1` -/

/-- In the Nixon diamond `0 ⇄ 1`, `{1}` is a preferred extension (symmetric to `{0}`). -/
theorem twoCycle_isPreferred_one : twoCycle.IsPreferred {1} := by
  have hadm : twoCycle.IsAdmissible {1} := by
    refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
    · rintro a rfl b rfl
      simp [twoCycle_attacks_iff]
    · rintro a rfl b hb
      exact ⟨1, rfl, by fin_cases b <;> simp [twoCycle_attacks_iff] at hb ⊢⟩
  refine ⟨hadm, fun T hT h1T x hx ↦ ?_⟩
  fin_cases x
  · exact absurd (hT.isConflictFree.not_attacks 1 (h1T rfl) 0 hx) (by simp [twoCycle_attacks_iff])
  · rfl

/-- In the Nixon diamond `0 ⇄ 1`, `0` is credulously accepted under preferred semantics. -/
theorem twoCycle_credulouslyAccepted_preferred_zero :
    twoCycle.CredulouslyAccepted Semantics.preferred 0 :=
  ⟨{0}, twoCycle_isPreferred_zero, rfl⟩

/-- In the Nixon diamond `0 ⇄ 1`, `0` is not skeptically accepted under preferred semantics:
`{1}` is preferred and does not contain `0`. -/
theorem twoCycle_not_skepticallyAccepted_preferred_zero :
    ¬twoCycle.SkepticallyAccepted Semantics.preferred 0 := by
  intro h
  have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h.2 {1} twoCycle_isPreferred_one
  simp at h0

/-- In the Nixon diamond `0 ⇄ 1`, `0` is not skeptically accepted under complete semantics. -/
theorem twoCycle_not_skepticallyAccepted_complete_zero :
    ¬twoCycle.SkepticallyAccepted Semantics.complete 0 := by
  rw [skepticallyAccepted_complete_iff_mem_grounded twoCycle_isGrounded_empty]
  simp

/-! ### Edge case: no stable extension (`selfLoop` and `loneSelfLoop`) -/

/-- In `selfLoop`, `0` is not credulously accepted under stable semantics. -/
theorem selfLoop_not_credulouslyAccepted_stable_zero :
    ¬selfLoop.CredulouslyAccepted Semantics.stable 0 := by
  rintro ⟨E, hE, -⟩
  exact selfLoop_not_isStable E hE

/-- In `selfLoop`, `0` is vacuously skeptically accepted under stable semantics, even though it is
not credulously accepted. -/
theorem selfLoop_skepticallyAccepted_stable_zero :
    selfLoop.SkepticallyAccepted Semantics.stable 0 :=
  ⟨mem_univ 0, fun E hE ↦ absurd hE (selfLoop_not_isStable E)⟩

/-- A single self-attacking argument `0 → 0` inside `Fin 2`; `1` is not an argument. -/
def loneSelfLoop : AF (Fin 2) where
  args := {0}
  att := {(0, 0)}
  att_subset := by simp

/-- `loneSelfLoop` has no stable extension. -/
theorem loneSelfLoop_not_isStable (E : Set (Fin 2)) : ¬loneSelfLoop.IsStable E := by
  intro hst
  by_cases h0 : (0 : Fin 2) ∈ E
  · exact hst.isConflictFree.not_attacks 0 h0 0 h0 (by simp [loneSelfLoop, attacks_iff])
  · obtain ⟨b, hb, hba⟩ := hst.mem_attacked 0 (by simp [loneSelfLoop]) h0
    have hb0 : b = 0 := by simpa [loneSelfLoop, attacks_iff] using hba
    exact h0 (hb0 ▸ hb)

/-- In `loneSelfLoop`, the argument `0` is vacuously skeptically stable. -/
theorem loneSelfLoop_skepticallyAccepted_stable_zero :
    loneSelfLoop.SkepticallyAccepted Semantics.stable 0 :=
  ⟨by simp [loneSelfLoop], fun E hE ↦ absurd hE (loneSelfLoop_not_isStable E)⟩

/-- In `loneSelfLoop`, the non-argument `1` is not skeptically stable, even though there are no
stable extensions. -/
theorem loneSelfLoop_not_skepticallyAccepted_stable_one :
    ¬loneSelfLoop.SkepticallyAccepted Semantics.stable 1 := by
  intro h
  have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h.1
  simp at h1

end AF.Examples

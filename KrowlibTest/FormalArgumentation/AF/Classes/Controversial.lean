/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Stable
public import Krowlib.FormalArgumentation.AF.Classes.Controversial

/-!
# Sanity checks for uncontroversial and limited controversial frameworks

The Nixon diamond `0 ⇄ 1` is uncontroversial, so Dung's Theorem 33(2) applies to it. A single
self-attacking argument is controversial with respect to itself. The empty framework shows that
Dung's Lemma 34 needs an argument.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- In the Nixon diamond `0 ⇄ 1`, an attack path alternates between the two arguments: its members
at even positions equal its first member. -/
theorem twoCycle_seq_even {f : ℕ → Fin 2} {m : ℕ}
    (hf : ∀ i < m, twoCycle.Attacks (f (i + 1)) (f i)) : ∀ k, 2 * k ≤ m → f (2 * k) = f 0 := by
  intro k
  induction k with
  | zero =>
    -- Case `k = 0`: the first member itself.
    intro _
    rfl
  | succ k ih =>
    -- Case `k + 1`: `f (2k + 2)` attacks `f (2k + 1)`, which attacks `f (2k)`, and in `0 ⇄ 1`
    -- an argument is attacked only by the other one.
    intro hk
    have h₁ := hf (2 * k) (by omega)
    have h₂ := hf (2 * k + 1) (by omega)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, ← ih (by omega)]
    revert h₁ h₂
    generalize f (2 * k + 1 + 1) = x
    generalize f (2 * k + 1) = y
    generalize f (2 * k) = z
    revert x y z
    decide

/-- The Nixon diamond `0 ⇄ 1` is uncontroversial: a path of even length leads back to its start,
so a controversial `b` with respect to `a` would be `a` itself and attack itself. -/
theorem twoCycle_isUncontroversial : twoCycle.IsUncontroversial := by
  rintro b a ⟨⟨n, f, hf0, hfb, hf⟩, ⟨n', g, hg0, hgb, hg⟩⟩
  -- The defending path has even length, so `b = a`.
  have hba : b = a := by
    rw [← hgb, ← hg0]
    exact twoCycle_seq_even hg n' le_rfl
  -- The attacking path has `f (2n) = a`, and `b = f (2n + 1)` attacks it, so `a` attacks itself.
  have heven : f (2 * n) = f 0 := twoCycle_seq_even (fun i hi ↦ hf i hi.le) n (by omega)
  have hatt := hf (2 * n) le_rfl
  rw [heven, hf0, hfb, hba] at hatt
  -- No argument of `0 ⇄ 1` attacks itself.
  have hno : ∀ x : Fin 2, ¬twoCycle.Attacks x x := by decide
  exact hno a hatt

/-- The Nixon diamond is coherent, by Dung (1995), Theorem 33(2). -/
theorem twoCycle_isCoherent : twoCycle.IsCoherent :=
  -- It is uncontroversial.
  twoCycle_isUncontroversial.isCoherent

/-- A single self-attacking argument is not limited controversial: `0` is controversial with
respect to itself, so `0, 0, …` is an infinite sequence as in Dung (1995), Definition 32(2). -/
theorem selfLoop_not_isLimitedControversial : ¬selfLoop.IsLimitedControversial :=
  -- `0` indirectly attacks itself by the path `0 ← 0`, and indirectly defends itself by the path
  -- `0 ← 0 ← 0`.
  fun h ↦ h ⟨fun _ ↦ 0, fun _ ↦
    ⟨⟨0, fun _ ↦ 0, rfl, rfl, fun _ _ ↦ (by decide : selfLoop.Attacks 0 0)⟩,
      ⟨1, fun _ ↦ 0, rfl, rfl, fun _ _ ↦ (by decide : selfLoop.Attacks 0 0)⟩⟩⟩

/-- The empty framework is uncontroversial but has no nonempty complete extension, so Dung (1995),
Lemma 34 needs the assumption that the framework has an argument. -/
theorem bot_isUncontroversial_not_exists_isComplete_nonempty :
    (⊥ : AF (Fin 1)).IsUncontroversial ∧ ¬∃ E, (⊥ : AF (Fin 1)).IsComplete E ∧ E.Nonempty := by
  refine ⟨fun b a ⟨⟨n, f, _, _, hf⟩, _⟩ ↦ ?_, fun ⟨E, hco, a, ha⟩ ↦ ?_⟩
  · -- The empty framework has no attacks.
    simpa [Attacks] using hf 0 (Nat.zero_le _)
  · -- A complete extension is a set of arguments, and there are none.
    simpa using hco.isAdmissible.isConflictFree.subset_args ha

end AF.Examples

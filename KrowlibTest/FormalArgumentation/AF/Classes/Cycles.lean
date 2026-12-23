/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Classes.WellFounded
public import KrowlibTest.FormalArgumentation.AF.Semantics.Naive
public import KrowlibTest.FormalArgumentation.AF.Semantics.Stable
public import Krowlib.FormalArgumentation.AF.Classes.Cycles

/-!
# Sanity checks for acyclic, odd-cycle-free and self-loop free frameworks

The chain `0 → 1 → 2` is acyclic. The infinite chain `⋯ → 2 → 1 → 0` is acyclic but not
well-founded, so `AF.IsAcyclic.isWellFounded` needs finiteness. A self-attacking argument and the
cycle `0 → 1 → 2 → 0` are odd cycles; only the latter is self-loop free.
-/

@[expose] public section

namespace AF.Examples

/-- The chain `0 → 1 → 2` is acyclic, as it is well-founded. -/
theorem chain_isAcyclic : chain.IsAcyclic :=
  -- Dung's Theorem 30 setting: well-founded.
  chain_isWellFounded.isAcyclic

/-- `descending` is acyclic: following attacks, the arguments get smaller. -/
theorem descending_isAcyclic : descending.IsAcyclic := by
  -- Along a cycle `f`, `f (i + 1) = f i + 1`, so `f i = f 0 + i`.
  rintro ⟨n, f, hc⟩
  have h : ∀ i : Fin (n + 1), f i = f 0 + i := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      -- `f (i + 1)` attacks `f i`.
      have h := hc.attacks i.castSucc
      rw [Fin.coeSucc_eq_succ] at h
      change f i.succ = f i.castSucc + 1 at h
      rw [Fin.val_succ, h, ih, Fin.val_castSucc]
      omega
  -- But `f 0` attacks `f n = f 0 + n`.
  have h₀ := hc.attacks (Fin.last n)
  rw [Fin.last_add_one] at h₀
  change f 0 = f (Fin.last n) + 1 at h₀
  rw [h (Fin.last n), Fin.val_last] at h₀
  omega

/-- A self-attacking argument is a cycle of length `1`. -/
theorem selfLoop_not_isOddCycleFree : ¬selfLoop.IsOddCycleFree :=
  -- `0` attacks itself.
  not_not.2 ⟨0, fun _ ↦ 0, ⟨by decide, by decide⟩, by decide⟩

/-- `0 → 1 → 2 → 0` is a cycle of length `3`. -/
theorem threeCycle_not_isOddCycleFree : ¬threeCycle.IsOddCycleFree :=
  -- Walking backwards from `2`: `1` attacks `2`, `0` attacks `1` and `2` attacks `0`.
  not_not.2 ⟨2, Fin.rev, ⟨Fin.rev_injective, by decide⟩, by decide⟩

/-- The cycle `0 → 1 → 2 → 0` is self-loop free. -/
theorem threeCycle_isSelfLoopFree : threeCycle.IsSelfLoopFree := by
  -- Check every argument.
  unfold IsSelfLoopFree
  decide

/-- A framework with a self-attacking argument is not self-loop free. -/
theorem selfLoop_not_isSelfLoopFree : ¬selfLoop.IsSelfLoopFree :=
  -- `0` attacks itself.
  fun h ↦ h 0 (by decide)

end AF.Examples

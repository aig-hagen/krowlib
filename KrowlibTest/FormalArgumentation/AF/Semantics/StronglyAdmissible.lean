/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Grounded
public import Krowlib.FormalArgumentation.AF.Semantics.StronglyAdmissible

/-!
# Sanity checks for strongly admissible sets

On the chain `0 → 1 → 2` the strongly admissible sets are `∅`, `{0}` and `{0, 2}`; on the mutual
attack `0 ⇄ 1` the set `{0}` is admissible but not strongly admissible.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- The strongly admissible sets of `0 → 1 → 2` are `∅`, `{0}` and `{0, 2}`: the unattacked `0`
needs no defenders, and `2` needs `0`. -/
theorem chain_isStronglyAdmissible_iff {S : Set (Fin 3)} :
    chain.IsStronglyAdmissible S ↔ S = ∅ ∨ S = {0} ∨ S = {0, 2} := by
  -- `S` is a finite set, and there are only finitely many of them.
  lift S to Finset (Fin 3) using S.toFinite
  norm_cast
  -- Check every finite set.
  revert S
  decide

/-- In `0 ⇄ 1`, `{0}` is admissible but not strongly admissible: only `0` itself defends `0` against
`1`. -/
theorem twoCycle_not_isStronglyAdmissible_zero :
    twoCycle.IsAdmissible {0} ∧ ¬twoCycle.IsStronglyAdmissible {0} := by
  -- Check both definitions on the finite framework.
  decide

end AF.Examples

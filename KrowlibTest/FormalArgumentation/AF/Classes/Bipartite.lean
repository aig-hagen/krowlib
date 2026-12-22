/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Classes.Cycles
public import Krowlib.FormalArgumentation.AF.Classes.Bipartite
public import Krowlib.FormalArgumentation.AF.Classes.Coherent

/-!
# Sanity checks for bipartite frameworks

The Nixon diamond `0 ⇄ 1` is bipartite, hence free of odd cycles and, being finite, coherent. The
odd cycle `0 → 1 → 2 → 0` is not bipartite.
-/

@[expose] public section

namespace AF.Examples

/-- The Nixon diamond `0 ⇄ 1` is bipartite, with parts `{0}` and `{1}`. -/
theorem twoCycle_isBipartite : twoCycle.IsBipartite :=
  -- Every attack goes between `0` and `1`.
  ⟨{0}, by decide⟩

/-- The Nixon diamond `0 ⇄ 1` is coherent, since it is finite and has no odd cycle. -/
theorem twoCycle_isCoherent_of_isBipartite : twoCycle.IsCoherent :=
  -- Bipartite AFs are odd-cycle-free.
  twoCycle_isBipartite.isOddCycleFree.isCoherent (Set.toFinite _)

/-- The odd cycle `0 → 1 → 2 → 0` is not bipartite. -/
theorem threeCycle_not_isBipartite : ¬threeCycle.IsBipartite :=
  -- It is an odd cycle.
  fun h ↦ threeCycle_not_isOddCycleFree h.isOddCycleFree

end AF.Examples

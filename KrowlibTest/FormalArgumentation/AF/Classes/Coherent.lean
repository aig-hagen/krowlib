/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import KrowlibTest.FormalArgumentation.AF.Semantics.Stable
public import Krowlib.FormalArgumentation.AF.Classes.Coherent

/-!
# Sanity checks for coherent frameworks

A single self-attacking argument is not coherent. A positive example follows from Dung's
Theorem 33(1) in `KrowlibTest/FormalArgumentation/AF/Classes/Controversial.lean`.
-/

@[expose] public section

namespace AF.Examples

open Set

/-- A single self-attacking argument is not coherent: `∅` is preferred but not stable. -/
theorem selfLoop_not_isCoherent : ¬selfLoop.IsCoherent :=
  -- Coherence would make the preferred `∅` stable.
  fun h ↦ selfLoop_isPreferred_empty_not_isStable.2 (h ∅ selfLoop_isPreferred_empty_not_isStable.1)

end AF.Examples

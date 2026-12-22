/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Finite argumentation frameworks

## Main definitions

* `AF.IsFinite F`: `F` has only finitely many arguments.

## Implementation notes

`AF.IsFinite` is an `abbrev` for `F.args.Finite`, so that Mathlib's results on finite sets apply to
it without unfolding. Most papers consider finite AFs over an infinite universe; this is the case
`F.IsFinite` together with `[Infinite U]`.
-/

@[expose] public section

namespace AF

variable {U : Type*} (F : AF U)

/-- `F` is finite: its set of arguments is finite. -/
abbrev IsFinite : Prop := F.args.Finite

end AF

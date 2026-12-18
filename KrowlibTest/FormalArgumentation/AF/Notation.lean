/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Reduct
public import Krowlib.FormalArgumentation.AF.Semantics.Admissible

/-!
# Checks for the notation

Each notation expands to the intended term (checked by `rfl` against the explicit form), and
combinations parse the way a paper reader would read them. These guard against a notation silently
changing the meaning of statements.
-/

-- This file only contains checks (`example`s), which are private by design.
set_option linter.privateModule false

@[expose] public section

namespace AF.Examples

open Set

variable {U : Type*} (F G : AF U) (S T : Set U)

/-! ### Expansions -/

example : S⁺_F = F.attacked S := rfl
example : S⁻_F = F.attackers S := rfl
example : S⊕_F = F.range S := rfl
example : F ↓ S = F.restrict S := rfl
example : F ^ S = F.reduct S := rfl
example : Γ_{F} S = F.defended S := rfl

/-! ### Parsing of combinations -/

example : S⁺_(F ^ T) = (F.reduct T).attacked S := rfl
example : (S ∪ T)⁺_F = F.attacked (S ∪ T) := rfl
example : F ↓ S \ T = F.restrict (S \ T) := rfl
example : F ⊔ G ↓ S = (F ⊔ G).restrict S := rfl
example : F ↓ S ↓ T = (F.restrict S).restrict T := rfl
example : F ^ S ↓ T = (F.reduct S).restrict T := rfl
example : (F ^ S) ^ T = (F.reduct S).reduct T := rfl
example (a : U) : F ^ {a} = F.reduct {a} := rfl

/-! ### `fix_af` -/

section
fix_af F

example : S⁺ = S⁺_F := rfl
example : S⁻ = S⁻_F := rfl
example : Γ S = Γ_{F} S := rfl

end

end AF.Examples

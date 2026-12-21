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

/-- `S⁺_F` is the set of arguments attacked by `S`. -/
example : S⁺_F = F.attacked S := rfl
/-- `S⁻_F` is the set of arguments attacking `S`. -/
example : S⁻_F = F.attackers S := rfl
/-- `S⊕_F` is the range of `S`. -/
example : S⊕_F = F.range S := rfl
/-- `F ↓ S` is the restriction of `F` to `S`. -/
example : F ↓ S = F.restrict S := rfl
/-- `F ^ S` is the `S`-reduct of `F`. -/
example : F ^ S = F.reduct S := rfl
/-- `Γ_{F} S` is the characteristic function applied to `S`. -/
example : Γ_{F} S = F.defended S := rfl

/-! ### Parsing of combinations -/

/-- The framework in the index can be a reduct. -/
example : S⁺_(F ^ T) = (F.reduct T).attacked S := rfl
/-- The set can be a union in parentheses. -/
example : (S ∪ T)⁺_F = F.attacked (S ∪ T) := rfl
/-- `↓` binds more loosely than `\`. -/
example : F ↓ S \ T = F.restrict (S \ T) := rfl
/-- `↓` binds more loosely than `⊔`, so the union is restricted as a whole. -/
example : F ⊔ G ↓ S = (F ⊔ G).restrict S := rfl
/-- Repeated restrictions are read from left to right. -/
example : F ↓ S ↓ T = (F.restrict S).restrict T := rfl
/-- `^` binds more tightly than `↓`, so the reduct is restricted. -/
example : F ^ S ↓ T = (F.reduct S).restrict T := rfl
/-- An iterated reduct is written with parentheses. -/
example : (F ^ S) ^ T = (F.reduct S).reduct T := rfl
/-- The set can be a singleton. -/
example (a : U) : F ^ {a} = F.reduct {a} := rfl

end AF.Examples

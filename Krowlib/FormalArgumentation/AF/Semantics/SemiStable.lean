/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Klein
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Preferred

/-!
# Semi-stable extensions

## Main definitions

* `AF.IsSemiStable F E`: `E` is a complete extension whose range `E ∪ E⁺` is maximal among the
  ranges of complete extensions. Caminada (2006), Definition 4.

## Main results

* `AF.IsSemiStable.isComplete`: every semi-stable extension is complete.
* `AF.IsSemiStable.isPreferred`: every semi-stable extension is preferred.
  Caminada (2006), Theorem 2.

Caminada (2006), Theorem 1 (every stable extension is semi-stable) is `AF.IsStable.isSemiStable`
in `Krowlib.FormalArgumentation.AF.Semantics.Stable`.

## References

* M. Caminada, *Semi-stable semantics*, COMMA 2006.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {E : Set U}

/-- `E` is a semi-stable extension of `F`: a complete extension whose range `E⊕_F = E ∪ E⁺_F`
is maximal (with respect to set inclusion) among the ranges of complete extensions.
Caminada (2006), Definition 4.

Deviation: the paper assumes `F` to be finite; here it is arbitrary. For infinite frameworks
semi-stable extensions need not exist. -/
def IsSemiStable (E : Set U) : Prop := MaximalFor F.IsComplete F.range E

variable {F}

/-- Every semi-stable extension is complete. This is the first part of the definition, as a lemma so
that proofs can refer to it by name. -/
theorem IsSemiStable.isComplete (hss : F.IsSemiStable E) : F.IsComplete E := hss.prop

/-- Every semi-stable extension is a preferred extension. Caminada (2006), Theorem 2.

Deviation: the paper defines preferred extensions as maximal complete extensions and compares `E`
with a larger complete extension. Here preferred means maximal admissible (Dung (1995),
Definition 7), so a larger admissible set `T` is first extended to a preferred, hence complete,
extension `P ⊇ T` (Dung (1995), Theorem 11(2) and Theorem 25(1)). -/
theorem IsSemiStable.isPreferred (hss : F.IsSemiStable E) : F.IsPreferred E := by
  refine ⟨hss.isComplete.isAdmissible, fun T hT hET a haT ↦ ?_⟩
  -- Extend the admissible `T ⊇ E` to a preferred, hence complete, extension `P ⊇ T`.
  obtain ⟨P, hTP, hP⟩ := hT.exists_isPreferred_superset
  have hEP := hET.trans hTP
  -- `a ∈ P ⊆ P⊕ ⊆ E⊕` by maximality of the range of `E`, so `a ∈ E` or `a ∈ E⁺`.
  rcases hss.2 hP.isComplete (range_mono hEP) (Or.inl (hTP haT)) with haE | ⟨b, hb, hba⟩
  · exact haE
  · -- `b ∈ E ⊆ P` attacks `a ∈ P`: a conflict inside `P`.
    exact absurd hba (hP.isAdmissible.isConflictFree.not_attacks b (hEP hb) a (hTP haT))

end AF

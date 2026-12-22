/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Equivalence.Basic

/-!
# Standard equivalence under different semantics

If one semantics is defined from the extensions of another, frameworks that are equivalent under the
second are also equivalent under the first.

## Main results

* `AF.Equivalent.preferred_of_admissible`, `AF.Equivalent.ideal_of_admissible`: frameworks with the
  same admissible sets have the same preferred and ideal extensions. Oikarinen, Woltran (2011),
  Proposition 1(1) and (2).
* `AF.Equivalent.grounded_of_stronglyAdmissible`: frameworks with the same strongly admissible sets
  have the same grounded extension. Baumann, Linsbichler, Woltran (2016), Proposition 1(3).

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
* R. Baumann, T. Linsbichler, S. Woltran, *Verifiability of argumentation semantics*, COMMA 2016.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} {F G : AF U}

/-- Frameworks with the same admissible sets have the same preferred extensions, the maximal
admissible sets. Oikarinen, Woltran (2011), Proposition 1(1). -/
theorem Equivalent.preferred_of_admissible (h : F.Equivalent Semantics.admissible G) :
    F.Equivalent Semantics.preferred G := by
  -- The admissible sets are the same predicate in both frameworks.
  have hadm : F.IsAdmissible = G.IsAdmissible := funext fun E ↦ propext (Set.ext_iff.1 h E)
  ext E
  rw [Semantics.mem_preferred, Semantics.mem_preferred, IsPreferred, IsPreferred, hadm]

/-- Frameworks with the same admissible sets have the same ideal extensions, which are defined by
admissible sets, in part through the preferred extensions. Oikarinen, Woltran (2011),
Proposition 1(2). -/
theorem Equivalent.ideal_of_admissible (h : F.Equivalent Semantics.admissible G) :
    F.Equivalent Semantics.ideal G := by
  -- The admissible sets are the same predicate in both frameworks.
  have hadm : F.IsAdmissible = G.IsAdmissible := funext fun E ↦ propext (Set.ext_iff.1 h E)
  ext E
  simp only [Semantics.mem_ideal, IsIdeal, IsPreferred, hadm]

/-- Frameworks with the same strongly admissible sets have the same grounded extension.
Baumann, Linsbichler, Woltran (2016), Proposition 1(3). -/
theorem Equivalent.grounded_of_stronglyAdmissible
    (h : F.Equivalent Semantics.stronglyAdmissible G) : F.Equivalent Semantics.grounded G := by
  -- It suffices to show that the grounded extension of `F` is the one of `G`, since the other
  -- direction is symmetric.
  suffices key : ∀ {F G : AF U}, F.Equivalent Semantics.stronglyAdmissible G →
      ∀ E, F.IsGrounded E → G.IsGrounded E from
    Set.ext fun E ↦ ⟨key h E, key (Eq.symm h) E⟩
  intro F G h E hgr
  -- Both grounded extensions are the greatest strongly admissible set, of `F` and of `G`.
  have hsa (S : Set U) : F.IsStronglyAdmissible S ↔ G.IsStronglyAdmissible S := Set.ext_iff.1 h S
  obtain ⟨E', hgr'⟩ := G.exists_isGrounded
  have hEE' := ((hsa E).1 hgr.isStronglyAdmissible).subset_of_isGrounded hgr'
  have hE'E := ((hsa E').2 hgr'.isStronglyAdmissible).subset_of_isGrounded hgr
  exact hEE'.antisymm hE'E ▸ hgr'

end AF

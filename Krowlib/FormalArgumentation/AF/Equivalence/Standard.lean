/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Semantics.Basic

/-!
# Standard equivalence

Two frameworks are (standard) equivalent under a semantics if they have the same extensions. If the
extensions under one semantics are determined by those under another, then frameworks that are
equivalent under the second are also equivalent under the first. Counterexamples show that no other
relations hold between stable, admissible, preferred, complete, grounded, ideal, semi-stable and
eager semantics.

## Main definitions

* `AF.Equivalent σ F G`: `F` and `G` have the same `σ`-extensions.

## Main results

* `AF.Equivalent.preferred_of_admissible`, `AF.Equivalent.ideal_of_admissible`: frameworks with the
  same admissible sets have the same preferred and ideal extensions. Oikarinen, Woltran (2011),
  Proposition 1(1) and (2).
* `AF.Equivalent.preferred_of_complete`, `AF.Equivalent.grounded_of_complete`,
  `AF.Equivalent.ideal_of_complete`: frameworks with the same complete extensions have the same
  preferred, grounded and ideal extensions. Oikarinen, Woltran (2011), Proposition 1(3)–(5).
* `AF.Equivalent.eager_of_admissible_of_semiStable`: frameworks with the same admissible sets and
  the same semi-stable extensions have the same eager extensions. Oikarinen, Woltran (2011),
  Proposition 2.
* `AF.Equivalent.grounded_of_stronglyAdmissible`: frameworks with the same strongly admissible sets
  have the same grounded extension. Baumann, Linsbichler, Woltran (2016), Proposition 1(3).
* `AF.exists_equivalent_not_complete_grounded`,
  `AF.exists_equivalent_not_admissible`,
  `AF.exists_equivalent_not_stable_semiStable_eager`,
  `AF.exists_equivalent_grounded_ideal_eager_not`,
  `AF.exists_equivalent_preferred_grounded_stable_semiStable_not`,
  `AF.exists_equivalent_stable_semiStable_eager_not`,
  `AF.exists_equivalent_not_stable`,
  `AF.exists_equivalent_stable_not`:
  no other relations hold. Oikarinen, Woltran (2011), Table 1 and Examples 1–7.

## Implementation notes

* The positive results are used in the characterizations of strong equivalence: applied to `F ⊔ H`
  and `G ⊔ H`, they carry strong equivalence over from one semantics to another.
* Each counterexample is one theorem: the frameworks have the same extensions under the semantics
  listed first, but not under those listed second. Together they cover all entries of
  Oikarinen, Woltran (2011), Table 1. The extensions are compared with `decide`, so the frameworks
  are stated over the finite universe `Fin n`.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
* R. Baumann, T. Linsbichler, S. Woltran, *Verifiability of argumentation semantics*, COMMA 2016.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} {F G : AF U}

/-- `F` and `G` are (standard) equivalent under `σ`: they have the same `σ`-extensions. This
compares the two frameworks as they are, without extending them. -/
def Equivalent (σ : Semantics U) (F G : AF U) : Prop := σ F = σ G

/-! ### Relations between the semantics -/

/-- Frameworks with the same admissible sets have the same preferred extensions, since these are the
maximal admissible sets. Oikarinen, Woltran (2011), Proposition 1(1). -/
theorem Equivalent.preferred_of_admissible (h : F.Equivalent Semantics.admissible G) :
    F.Equivalent Semantics.preferred G := by
  -- The admissible sets are the same predicate in both frameworks.
  have hadm : F.IsAdmissible = G.IsAdmissible := funext fun E ↦ propext (Set.ext_iff.1 h E)
  ext E
  rw [Semantics.mem_preferred, Semantics.mem_preferred, IsPreferred, IsPreferred, hadm]

/-- Frameworks with the same admissible sets have the same ideal extensions, since these are the
maximal admissible sets contained in every preferred extension, and the preferred extensions are the
same. Oikarinen, Woltran (2011), Proposition 1(2). -/
theorem Equivalent.ideal_of_admissible (h : F.Equivalent Semantics.admissible G) :
    F.Equivalent Semantics.ideal G := by
  -- The admissible sets are the same predicate in both frameworks.
  have hadm : F.IsAdmissible = G.IsAdmissible := funext fun E ↦ propext (Set.ext_iff.1 h E)
  ext E
  simp only [Semantics.mem_ideal, IsIdeal, IsPreferred, hadm]

/-- Frameworks with the same complete extensions have the same preferred extensions, since these are
the maximal complete extensions. Oikarinen, Woltran (2011), Proposition 1(3). -/
theorem Equivalent.preferred_of_complete (h : F.Equivalent Semantics.complete G) :
    F.Equivalent Semantics.preferred G := by
  -- It suffices to show that the preferred extensions of `F` are preferred in `G`, since the other
  -- direction is symmetric.
  suffices key : ∀ {F G : AF U}, F.Equivalent Semantics.complete G →
      ∀ E, F.IsPreferred E → G.IsPreferred E from
    Set.ext fun E ↦ ⟨key h E, key (Eq.symm h) E⟩
  intro F G h E hpr
  have hco (S : Set U) : F.IsComplete S ↔ G.IsComplete S := Set.ext_iff.1 h S
  -- `E` is complete in `F`, so it is complete and hence admissible in `G`.
  refine ⟨((hco E).1 hpr.isComplete).isAdmissible, fun T hT hET ↦ ?_⟩
  -- An admissible set `T ⊇ E` of `G` is contained in a preferred extension `P` of `G`.
  obtain ⟨P, hTP, hP⟩ := hT.exists_isPreferred_superset
  -- `P` is complete in `G`, so it is admissible in `F`, and `P ⊆ E` since `E` is maximal.
  exact hTP.trans (hpr.le_of_ge ((hco P).2 hP.isComplete).isAdmissible (hET.trans hTP))

/-- Frameworks with the same complete extensions have the same grounded extension, since this is the
least complete extension. Oikarinen, Woltran (2011), Proposition 1(4). -/
theorem Equivalent.grounded_of_complete (h : F.Equivalent Semantics.complete G) :
    F.Equivalent Semantics.grounded G := by
  -- It suffices to show that the grounded extension of `F` is the one of `G`, since the other
  -- direction is symmetric.
  suffices key : ∀ {F G : AF U}, F.Equivalent Semantics.complete G →
      ∀ E, F.IsGrounded E → G.IsGrounded E from
    Set.ext fun E ↦ ⟨key h E, key (Eq.symm h) E⟩
  intro F G h E hgr
  -- Both grounded extensions are the least complete extension, of `F` and of `G`.
  have hco (S : Set U) : F.IsComplete S ↔ G.IsComplete S := Set.ext_iff.1 h S
  obtain ⟨E', hgr'⟩ := G.exists_isGrounded
  have hEE' := hgr.subset_of_isComplete ((hco E').2 hgr'.isComplete)
  have hE'E := hgr'.subset_of_isComplete ((hco E).1 hgr.isComplete)
  exact hEE'.antisymm hE'E ▸ hgr'

/-- Frameworks with the same complete extensions have the same ideal extension, since this is a
complete extension, and the preferred extensions are the same. Oikarinen, Woltran (2011),
Proposition 1(5). -/
theorem Equivalent.ideal_of_complete (h : F.Equivalent Semantics.complete G) :
    F.Equivalent Semantics.ideal G := by
  -- The ideal extension of `F` is contained in the one of `G`. This is stated for arbitrary `F` and
  -- `G`, since the other direction is symmetric.
  have hsub {F G : AF U} (h : F.Equivalent Semantics.complete G) {E E' : Set U}
      (hid : F.IsIdeal E) (hid' : G.IsIdeal E') : E ⊆ E' := by
    -- `E` is complete in `F`, so it is complete and hence admissible in `G`.
    have hadm : G.IsAdmissible E := ((Set.ext_iff.1 h E).1 hid.isComplete).isAdmissible
    -- `F` and `G` have the same preferred extensions, so `E` is contained in all those of `G`.
    have hpr (P : Set U) (hP : G.IsPreferred P) : E ⊆ P :=
      hid.subset_of_isPreferred ((Set.ext_iff.1 h.preferred_of_complete P).2 hP)
    -- So `E' ∪ E` is also admissible and contained in all of them, and `E'` is maximal.
    have hunion := isAdmissible_union_of_forall_isPreferred_subset hid'.prop ⟨hadm, hpr⟩
    exact subset_union_right.trans (hid'.le_of_ge hunion subset_union_left)
  -- Both frameworks have an ideal extension, and by the claim they are the same.
  obtain ⟨E, hE⟩ := F.exists_isIdeal
  obtain ⟨E', hE'⟩ := G.exists_isIdeal
  obtain rfl : E = E' := (hsub h hE hE').antisymm (hsub (Eq.symm h) hE' hE)
  -- Ideal extensions are unique.
  ext S
  exact ⟨fun hS ↦ hE.unique hS ▸ hE', fun hS ↦ hE'.unique hS ▸ hE⟩

/-- Frameworks with the same admissible sets and the same semi-stable extensions have the same eager
extensions, since these are the maximal admissible sets contained in every semi-stable extension.
Oikarinen, Woltran (2011), Proposition 2. -/
theorem Equivalent.eager_of_admissible_of_semiStable (h : F.Equivalent Semantics.admissible G)
    (h' : F.Equivalent Semantics.semiStable G) : F.Equivalent Semantics.eager G := by
  -- Both notions are the same predicate in both frameworks.
  have hadm : F.IsAdmissible = G.IsAdmissible := funext fun E ↦ propext (Set.ext_iff.1 h E)
  have hss : F.IsSemiStable = G.IsSemiStable := funext fun E ↦ propext (Set.ext_iff.1 h' E)
  ext E
  simp only [Semantics.mem_eager, IsEager, hadm, hss]

/-- Frameworks with the same strongly admissible sets have the same grounded extension, since this
is the greatest strongly admissible set. Baumann, Linsbichler, Woltran (2016), Proposition 1(3). -/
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

/-! ### Relations that do not hold

The following frameworks show that no other relations hold: Oikarinen, Woltran (2011), Table 1. In
each of them, both frameworks have the same arguments. -/

/-- Frameworks with the same stable, semi-stable, admissible, preferred, ideal and eager extensions
need not have the same complete or grounded extensions: in `0 → 0, 0 ⇄ 1`, `∅` is complete and
grounded, while in `0 → 0, 1 → 0`, `{1}` is the only complete extension.
Oikarinen, Woltran (2011), Example 1, with the arguments `a, b` numbered `0, 1`. -/
theorem exists_equivalent_not_complete_grounded : ∃ F G : AF (Fin 2),
    (∀ σ ∈ ({.stable, .semiStable, .admissible, .preferred, .ideal, .eager} :
      Set (Semantics (Fin 2))), F.Equivalent σ G) ∧
    ∀ σ ∈ ({.complete, .grounded} : Set (Semantics (Fin 2))), ¬F.Equivalent σ G := by
  -- The two frameworks of the example.
  let F : AF (Fin 2) := AF({0, 1}, {(0, 0), (0, 1), (1, 0)})
  let G : AF (Fin 2) := AF({0, 1}, {(0, 0), (1, 0)})
  refine ⟨F, G, ?_, ?_⟩
  · -- For each of these semantics, compare all sets of arguments.
    rintro σ (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Set.ext (by decide : ∀ E, F.IsStable E ↔ G.IsStable E)
    · exact Set.ext (by decide : ∀ E, F.IsSemiStable E ↔ G.IsSemiStable E)
    · exact Set.ext (by decide : ∀ E, F.IsAdmissible E ↔ G.IsAdmissible E)
    · exact Set.ext (by decide : ∀ E, F.IsPreferred E ↔ G.IsPreferred E)
    · exact Set.ext (by decide : ∀ E, F.IsIdeal E ↔ G.IsIdeal E)
    · exact Set.ext (by decide : ∀ E, F.IsEager E ↔ G.IsEager E)
  · -- For each of these semantics, some set is an extension of only one of them.
    rintro σ (rfl | rfl) h
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsComplete E ↔ G.IsComplete E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsGrounded E ↔ G.IsGrounded E)

/-- Frameworks with the same extensions under the other semantics need not have the same admissible
sets: in both frameworks `{0, 2, 4}` is the only extension, but `{0, 2}` is admissible only in the
first one, where `2` attacks `3` and `3` attacks `4`.
Oikarinen, Woltran (2011), Example 2, with the arguments `a, …, e` numbered `0, …, 4`. -/
theorem exists_equivalent_not_admissible : ∃ F G : AF (Fin 5),
    (∀ σ ∈ ({.stable, .preferred, .ideal, .complete, .grounded, .semiStable, .eager} :
      Set (Semantics (Fin 5))), F.Equivalent σ G) ∧
    ¬F.Equivalent Semantics.admissible G := by
  -- The two frameworks of the example.
  let F : AF (Fin 5) := AF({0, 1, 2, 3, 4}, {(0, 1), (1, 2), (1, 4), (2, 3), (3, 4)})
  let G : AF (Fin 5) := AF({0, 1, 2, 3, 4}, {(0, 1), (1, 2), (1, 4), (4, 3), (3, 2)})
  refine ⟨F, G, ?_, ?_⟩
  · -- For each of these semantics, compare all sets of arguments.
    rintro σ (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Set.ext (by decide : ∀ E, F.IsStable E ↔ G.IsStable E)
    · exact Set.ext (by decide : ∀ E, F.IsPreferred E ↔ G.IsPreferred E)
    · exact Set.ext (by decide : ∀ E, F.IsIdeal E ↔ G.IsIdeal E)
    · exact Set.ext (by decide : ∀ E, F.IsComplete E ↔ G.IsComplete E)
    · exact Set.ext (by decide : ∀ E, F.IsGrounded E ↔ G.IsGrounded E)
    · exact Set.ext (by decide : ∀ E, F.IsSemiStable E ↔ G.IsSemiStable E)
    · exact Set.ext (by decide : ∀ E, F.IsEager E ↔ G.IsEager E)
  · -- Some set is an extension of only one of them.
    intro h
    exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsAdmissible E ↔ G.IsAdmissible E)

/-- Frameworks with the same admissible, preferred, complete, grounded and ideal extensions need not
have the same stable, semi-stable or eager extensions: `0` attacks the self-attacking `2` only in
the second framework. So `{0}` is stable and semi-stable only there, and the eager extension is
`{1}` in the first and `∅` in the second one.
Oikarinen, Woltran (2011), Example 3, with the arguments `a, b, c` numbered `0, 1, 2`. -/
theorem exists_equivalent_not_stable_semiStable_eager : ∃ F G : AF (Fin 3),
    (∀ σ ∈ ({.admissible, .preferred, .complete, .grounded, .ideal} :
      Set (Semantics (Fin 3))), F.Equivalent σ G) ∧
    ∀ σ ∈ ({.stable, .semiStable, .eager} : Set (Semantics (Fin 3))), ¬F.Equivalent σ G := by
  -- The two frameworks of the example.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 0), (1, 2), (2, 2)})
  let G : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 0), (1, 2), (0, 2), (2, 2)})
  refine ⟨F, G, ?_, ?_⟩
  · -- For each of these semantics, compare all sets of arguments.
    rintro σ (rfl | rfl | rfl | rfl | rfl)
    · exact Set.ext (by decide : ∀ E, F.IsAdmissible E ↔ G.IsAdmissible E)
    · exact Set.ext (by decide : ∀ E, F.IsPreferred E ↔ G.IsPreferred E)
    · exact Set.ext (by decide : ∀ E, F.IsComplete E ↔ G.IsComplete E)
    · exact Set.ext (by decide : ∀ E, F.IsGrounded E ↔ G.IsGrounded E)
    · exact Set.ext (by decide : ∀ E, F.IsIdeal E ↔ G.IsIdeal E)
  · -- For each of these semantics, some set is an extension of only one of them.
    rintro σ (rfl | rfl | rfl) h
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsStable E ↔ G.IsStable E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsSemiStable E ↔ G.IsSemiStable E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsEager E ↔ G.IsEager E)

/-- Frameworks with the same grounded, ideal and eager extensions, here `∅`, need not have the same
stable, semi-stable, preferred, admissible or complete extensions: these include `{1}` and `{2}` in
the first framework, but `{0}` and `{1}` in the second one.
Oikarinen, Woltran (2011), Example 4, with the arguments `a, b, c` numbered `0, 1, 2`. -/
theorem exists_equivalent_grounded_ideal_eager_not : ∃ F G : AF (Fin 3),
    (∀ σ ∈ ({.grounded, .ideal, .eager} : Set (Semantics (Fin 3))), F.Equivalent σ G) ∧
    ∀ σ ∈ ({.stable, .semiStable, .preferred, .admissible, .complete} :
      Set (Semantics (Fin 3))), ¬F.Equivalent σ G := by
  -- The two frameworks of the example.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(0, 0), (1, 0), (1, 2), (2, 1), (2, 0)})
  let G : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 0), (1, 2), (0, 2), (2, 2)})
  refine ⟨F, G, ?_, ?_⟩
  · -- For each of these semantics, compare all sets of arguments.
    rintro σ (rfl | rfl | rfl)
    · exact Set.ext (by decide : ∀ E, F.IsGrounded E ↔ G.IsGrounded E)
    · exact Set.ext (by decide : ∀ E, F.IsIdeal E ↔ G.IsIdeal E)
    · exact Set.ext (by decide : ∀ E, F.IsEager E ↔ G.IsEager E)
  · -- For each of these semantics, some set is an extension of only one of them.
    rintro σ (rfl | rfl | rfl | rfl | rfl) h
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsStable E ↔ G.IsStable E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsSemiStable E ↔ G.IsSemiStable E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsPreferred E ↔ G.IsPreferred E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsAdmissible E ↔ G.IsAdmissible E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsComplete E ↔ G.IsComplete E)

/-- Frameworks with the same preferred, grounded, stable and semi-stable extensions need not have
the same admissible, complete, ideal or eager extensions: `{3}` is admissible, complete, ideal and
eager only in the second framework, where `3` attacks its attacker `2`.
Oikarinen, Woltran (2011), Example 5, with the arguments `a, …, d` numbered `0, …, 3`. -/
theorem exists_equivalent_preferred_grounded_stable_semiStable_not : ∃ F G : AF (Fin 4),
    (∀ σ ∈ ({.preferred, .grounded, .stable, .semiStable} :
      Set (Semantics (Fin 4))), F.Equivalent σ G) ∧
    ∀ σ ∈ ({.admissible, .complete, .ideal, .eager} : Set (Semantics (Fin 4))),
      ¬F.Equivalent σ G := by
  -- The two frameworks of the example.
  let F : AF (Fin 4) := AF({0, 1, 2, 3}, {(0, 1), (1, 0), (0, 2), (1, 2), (2, 3)})
  let G : AF (Fin 4) := AF({0, 1, 2, 3}, {(0, 1), (1, 0), (0, 2), (1, 2), (2, 3), (3, 2)})
  refine ⟨F, G, ?_, ?_⟩
  · -- For each of these semantics, compare all sets of arguments.
    rintro σ (rfl | rfl | rfl | rfl)
    · exact Set.ext (by decide : ∀ E, F.IsPreferred E ↔ G.IsPreferred E)
    · exact Set.ext (by decide : ∀ E, F.IsGrounded E ↔ G.IsGrounded E)
    · exact Set.ext (by decide : ∀ E, F.IsStable E ↔ G.IsStable E)
    · exact Set.ext (by decide : ∀ E, F.IsSemiStable E ↔ G.IsSemiStable E)
  · -- For each of these semantics, some set is an extension of only one of them.
    rintro σ (rfl | rfl | rfl | rfl) h
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsAdmissible E ↔ G.IsAdmissible E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsComplete E ↔ G.IsComplete E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsIdeal E ↔ G.IsIdeal E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsEager E ↔ G.IsEager E)

/-- Frameworks with the same stable, semi-stable and eager extensions, here `{1}`, need not have the
same preferred, admissible, complete, grounded or ideal extensions: `{0}` is preferred only in the
first framework, whose grounded and ideal extension is `∅` instead of `{1}`.
Oikarinen, Woltran (2011), Example 6, with the arguments `a, b, c` numbered `0, 1, 2`. -/
theorem exists_equivalent_stable_semiStable_eager_not : ∃ F G : AF (Fin 3),
    (∀ σ ∈ ({.stable, .semiStable, .eager} : Set (Semantics (Fin 3))), F.Equivalent σ G) ∧
    ∀ σ ∈ ({.preferred, .admissible, .complete, .grounded, .ideal} :
      Set (Semantics (Fin 3))), ¬F.Equivalent σ G := by
  -- The two frameworks of the example.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 0), (1, 2), (2, 2)})
  let G : AF (Fin 3) := AF({0, 1, 2}, {(0, 0), (1, 0), (1, 2), (2, 2)})
  refine ⟨F, G, ?_, ?_⟩
  · -- For each of these semantics, compare all sets of arguments.
    rintro σ (rfl | rfl | rfl)
    · exact Set.ext (by decide : ∀ E, F.IsStable E ↔ G.IsStable E)
    · exact Set.ext (by decide : ∀ E, F.IsSemiStable E ↔ G.IsSemiStable E)
    · exact Set.ext (by decide : ∀ E, F.IsEager E ↔ G.IsEager E)
  · -- For each of these semantics, some set is an extension of only one of them.
    rintro σ (rfl | rfl | rfl | rfl | rfl) h
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsPreferred E ↔ G.IsPreferred E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsAdmissible E ↔ G.IsAdmissible E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsComplete E ↔ G.IsComplete E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsGrounded E ↔ G.IsGrounded E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsIdeal E ↔ G.IsIdeal E)

/-- Frameworks with the same extensions under the other semantics need not have the same stable
extensions: `{1}` is stable only in the second framework, where `1` attacks the self-attacking `0`.
Oikarinen, Woltran (2011), Example 7 (`F` and `G`), with the arguments `a, b` numbered `0, 1`. -/
theorem exists_equivalent_not_stable : ∃ F G : AF (Fin 2),
    (∀ σ ∈ ({.admissible, .preferred, .complete, .grounded, .ideal, .semiStable, .eager} :
      Set (Semantics (Fin 2))), F.Equivalent σ G) ∧
    ¬F.Equivalent Semantics.stable G := by
  -- The two frameworks of the example.
  let F : AF (Fin 2) := AF({0, 1}, {(0, 0)})
  let G : AF (Fin 2) := AF({0, 1}, {(0, 0), (1, 0)})
  refine ⟨F, G, ?_, ?_⟩
  · -- For each of these semantics, compare all sets of arguments.
    rintro σ (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Set.ext (by decide : ∀ E, F.IsAdmissible E ↔ G.IsAdmissible E)
    · exact Set.ext (by decide : ∀ E, F.IsPreferred E ↔ G.IsPreferred E)
    · exact Set.ext (by decide : ∀ E, F.IsComplete E ↔ G.IsComplete E)
    · exact Set.ext (by decide : ∀ E, F.IsGrounded E ↔ G.IsGrounded E)
    · exact Set.ext (by decide : ∀ E, F.IsIdeal E ↔ G.IsIdeal E)
    · exact Set.ext (by decide : ∀ E, F.IsSemiStable E ↔ G.IsSemiStable E)
    · exact Set.ext (by decide : ∀ E, F.IsEager E ↔ G.IsEager E)
  · -- Some set is an extension of only one of them.
    intro h
    exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsStable E ↔ G.IsStable E)

/-- Frameworks with the same stable extensions, here none, need not have the same extensions under
any of the other semantics: `{1}` is an extension only in the first framework, since `1` attacks
itself in the second one.
Oikarinen, Woltran (2011), Example 7 (`F` and `H`), with the arguments `a, b` numbered `0, 1`. -/
theorem exists_equivalent_stable_not : ∃ F G : AF (Fin 2),
    F.Equivalent Semantics.stable G ∧
    ∀ σ ∈ ({.admissible, .preferred, .complete, .grounded, .ideal, .semiStable, .eager} :
      Set (Semantics (Fin 2))), ¬F.Equivalent σ G := by
  -- The two frameworks of the example.
  let F : AF (Fin 2) := AF({0, 1}, {(0, 0)})
  let G : AF (Fin 2) := AF({0, 1}, {(0, 0), (1, 0), (1, 1)})
  refine ⟨F, G, ?_, ?_⟩
  · -- Compare all sets of arguments.
    exact Set.ext (by decide : ∀ E, F.IsStable E ↔ G.IsStable E)
  · -- For each of these semantics, some set is an extension of only one of them.
    rintro σ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) h
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsAdmissible E ↔ G.IsAdmissible E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsPreferred E ↔ G.IsPreferred E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsComplete E ↔ G.IsComplete E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsGrounded E ↔ G.IsGrounded E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsIdeal E ↔ G.IsIdeal E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsSemiStable E ↔ G.IsSemiStable E)
    · exact absurd (Set.ext_iff.1 h) (by decide : ¬∀ E, F.IsEager E ↔ G.IsEager E)

end AF

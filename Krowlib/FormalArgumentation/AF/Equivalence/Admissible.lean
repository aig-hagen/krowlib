/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Equivalence.Stable
public import Krowlib.FormalArgumentation.AF.Equivalence.Standard
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Strong equivalence under admissible, preferred, semi-stable, ideal and eager semantics

An attack from a self-attacking argument `a` to a different argument `b` never matters for
admissible sets if `b` attacks itself or attacks `a`, no matter how the framework is extended.
Removing these attacks gives the a-kernel, and two frameworks are strongly equivalent under
admissible, preferred, semi-stable, ideal or eager semantics iff their a-kernels are equal.

## Main definitions

* `AF.admissibleKernel F`: the a-kernel of `F`. Oikarinen, Woltran (2011), Definition 4.
* `AF.Semantics.FollowsUniquePreferred σ`: if a framework has a unique preferred extension, then
  this is also its unique `σ`-extension.

## Main results

* `AF.stableKernel_eq_of_admissibleKernel_eq`: frameworks with the same a-kernel have the same
  s-kernel. Oikarinen, Woltran (2011), Lemma 3.
* `AF.isAdmissible_admissibleKernel_iff`, `AF.isPreferred_admissibleKernel_iff`,
  `AF.isSemiStable_admissibleKernel_iff`, `AF.isIdeal_admissibleKernel_iff`,
  `AF.isEager_admissibleKernel_iff`: `F` and its a-kernel have the same admissible sets and the same
  preferred, semi-stable, ideal and eager extensions. Oikarinen, Woltran (2011), Lemma 4.
* `AF.admissibleKernel_sup_eq_of_admissibleKernel_eq`: equality of a-kernels is
  preserved when both frameworks are extended by the same framework.
  Oikarinen, Woltran (2011), Lemma 5.
* `AF.admissibleKernel_tfae`: two frameworks have the same a-kernel iff they are strongly equivalent
  under admissible, semi-stable, preferred, ideal or eager semantics.
  Oikarinen, Woltran (2011), Theorem 2.

## Implementation notes

* The proof that strong equivalence implies equal a-kernels is given once, for every semantics `σ`
  satisfying `AF.Semantics.FollowsUniquePreferred`. The paper uses this property for all its
  semantics except admissible.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
* R. Baumann, C. Spanring, *A study of unrestricted abstract argumentation frameworks*, IJCAI 2017.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {G K : AF U} {S E : Set U} {a b x : U} {σ : Semantics U}

/-! ### The a-kernel -/

/-- The a-kernel of `F`: an attack from a self-attacking argument `a` to a different argument `b` is
removed if `b` attacks `a` or itself. Oikarinen, Woltran (2011), Definition 4. -/
def admissibleKernel : AF U where
  args := F.args
  att := F.att \ {(a, b) : U × U | a ≠ b ∧ (a, a) ∈ F.att ∧ ((b, a) ∈ F.att ∨ (b, b) ∈ F.att)}
  att_subset := sdiff_subset.trans F.att_subset

variable {F}

/-- The a-kernel has the same arguments as `F`. -/
@[simp] theorem admissibleKernel_args : F.admissibleKernel.args = F.args := rfl

/-- `a` attacks `b` in the a-kernel iff it does so in `F` and the attack is not removed: `a = b`, or
`a` does not attack itself, or `b` attacks neither `a` nor itself. -/
theorem admissibleKernel_attacks :
    F.admissibleKernel.Attacks a b ↔
      F.Attacks a b ∧ (a = b ∨ ¬F.Attacks a a ∨ (¬F.Attacks b a ∧ ¬F.Attacks b b)) := by
  -- The condition on the right is the negation of the one for removing `(a, b)`.
  simp only [admissibleKernel, attacks_iff, mem_sdiff, mem_ofPred_eq]
  tauto

/-- The a-kernel keeps all self-attacks. -/
@[simp] theorem admissibleKernel_attacks_self :
    F.admissibleKernel.Attacks a a ↔ F.Attacks a a := by
  -- Only attacks between different arguments are removed.
  simp [admissibleKernel_attacks]

/-- The s-kernel is contained in the a-kernel, so results on the s-kernel carry over. -/
theorem stableKernel_le_admissibleKernel : F.stableKernel ≤ F.admissibleKernel := by
  refine ⟨subset_rfl, fun ⟨a, b⟩ hab ↦ ?_⟩
  -- An attack in the s-kernel is a self-attack or starts at an argument that does not attack
  -- itself.
  have h := stableKernel_attacks.1 hab
  exact admissibleKernel_attacks.2 ⟨h.1, h.2.imp_right Or.inl⟩

/-- Frameworks with the same a-kernel have the same s-kernel.
Oikarinen, Woltran (2011), Lemma 3. -/
theorem stableKernel_eq_of_admissibleKernel_eq (h : F.admissibleKernel = G.admissibleKernel) :
    F.stableKernel = G.stableKernel := by
  -- The a-kernels of `F` and `G` have the same attacks.
  have hker (a b : U) :
      F.admissibleKernel.Attacks a b ↔ G.admissibleKernel.Attacks a b := by rw [h]
  -- `F` and `G` have the same self-attacks, since the a-kernel keeps them.
  have hself (a : U) : F.Attacks a a ↔ G.Attacks a a := by simpa using hker a a
  ext p
  · -- `F` and `G` have the same arguments.
    rw [stableKernel_args, stableKernel_args, ← admissibleKernel_args, h, admissibleKernel_args]
  · obtain ⟨a, b⟩ := p
    change F.stableKernel.Attacks a b ↔ G.stableKernel.Attacks a b
    -- An attack in the s-kernel is a self-attack or starts at an argument that does not attack
    -- itself. In both cases it is also kept in the a-kernel.
    have hab := hker a b
    rw [admissibleKernel_attacks, admissibleKernel_attacks] at hab
    rw [stableKernel_attacks, stableKernel_attacks]
    have ha := hself a
    by_cases haa : F.Attacks a a
    · -- If `a` attacks itself in `F`, then also in `G`, and only the self-attack is kept.
      by_cases heq : a = b
      · subst heq
        simp [haa, ha.1 haa]
      · simp [heq, haa, ha.1 haa]
    · -- Otherwise `a` attacks itself in neither, and both kernels keep the attack `(a, b)`.
      simpa [haa, ha.not.1 haa] using hab

/-! ### The a-kernel has the same extensions -/

/-- A conflict-free set attacks the same arguments in `F` and in its a-kernel. This is used for
admissible and for semi-stable semantics below. -/
theorem IsConflictFree.attacked_admissibleKernel (hcf : F.IsConflictFree S) :
    S⁺_(F.admissibleKernel) = S⁺_F := by
  refine Subset.antisymm ?_ ?_
  · -- "⊆": the a-kernel has fewer attacks than `F`.
    exact fun a ⟨b, hb, hba⟩ ↦ ⟨b, hb, (admissibleKernel_attacks.1 hba).1⟩
  · -- "⊇": `S` attacks the same arguments in `F` and in the s-kernel, and the a-kernel contains the
    -- s-kernel.
    rw [← hcf.attacked_stableKernel]
    exact fun a ⟨b, hb, hba⟩ ↦ ⟨b, hb, stableKernel_le_admissibleKernel.2 hba⟩

/-- A conflict-free set defends the same of its own members in `F` and in its a-kernel. This is the
main step for `AF.isAdmissible_admissibleKernel_iff`.

Deviation: in its proof of Lemma 4, the paper claims this for every argument `b`, but it fails for
`b ∉ S`. If `F` has the attacks `a → a`, `a → b` and `b → a`, then `∅` defends `b` in the a-kernel,
but not in `F`. The case `b ∈ S` is enough for Lemma 4. -/
theorem IsConflictFree.defends_admissibleKernel_iff (hcf : F.IsConflictFree S) (hb : b ∈ S) :
    F.admissibleKernel.Defends S b ↔ F.Defends S b := by
  unfold Defends
  rw [hcf.attacked_admissibleKernel]
  constructor
  · -- "⇒": let `c` attack `b` in `F`.
    intro hdef c hcb
    by_cases hker : F.admissibleKernel.Attacks c b
    · -- If the attack is kept in the a-kernel, then `S` attacks `c` by assumption.
      exact hdef c hker
    · -- Otherwise `b` attacks `c` or itself. The latter is impossible, since `S` is conflict-free.
      have hbb := hcf.not_attacks b hb b hb
      have hbc : F.Attacks b c := by
        rw [admissibleKernel_attacks] at hker
        tauto
      -- So `b ∈ S` defends itself.
      exact ⟨b, hb, hbc⟩
  · -- "⇐": the a-kernel has fewer attacks than `F`.
    exact fun hdef c hcb ↦ hdef c (admissibleKernel_attacks.1 hcb).1

/-- `F` and its a-kernel have the same admissible sets.
Oikarinen, Woltran (2011), Lemma 4, for admissible semantics. -/
theorem isAdmissible_admissibleKernel_iff :
    F.admissibleKernel.IsAdmissible E ↔ F.IsAdmissible E := by
  -- `F` and its a-kernel have the same conflict-free sets.
  have hcf_iff : F.admissibleKernel.IsConflictFree E ↔ F.IsConflictFree E := by
    constructor
    · -- "⇒": the s-kernel has fewer attacks than the a-kernel, and it has the same conflict-free
      -- sets as `F`.
      exact fun hcf ↦ isConflictFree_stableKernel_iff.1 ⟨hcf.subset_args, fun a ha b hb hab ↦
        hcf.not_attacks a ha b hb (stableKernel_le_admissibleKernel.2 hab)⟩
    · -- "⇐": the a-kernel has fewer attacks than `F`.
      exact fun hcf ↦ ⟨hcf.subset_args, fun a ha b hb hab ↦
        hcf.not_attacks a ha b hb (admissibleKernel_attacks.1 hab).1⟩
  constructor
  · -- "⇒": `E` is conflict-free in `F` and defends its members there.
    intro hadm
    have hcf := hcf_iff.1 hadm.isConflictFree
    exact ⟨hcf, fun b hb ↦ (hcf.defends_admissibleKernel_iff hb).1 (hadm.defends b hb)⟩
  · -- "⇐": the same argument in the other direction.
    intro hadm
    have hcf := hadm.isConflictFree
    exact ⟨hcf_iff.2 hcf, fun b hb ↦ (hcf.defends_admissibleKernel_iff hb).2 (hadm.defends b hb)⟩

/-- `F` and its a-kernel have the same preferred extensions.
Oikarinen, Woltran (2011), Lemma 4, for preferred semantics. -/
theorem isPreferred_admissibleKernel_iff :
    F.admissibleKernel.IsPreferred E ↔ F.IsPreferred E := by
  -- Preferred extensions are the maximal admissible sets, and the admissible sets are the same.
  have hadm : F.admissibleKernel.IsAdmissible = F.IsAdmissible :=
    funext fun _ ↦ propext isAdmissible_admissibleKernel_iff
  rw [IsPreferred, IsPreferred, hadm]

/-- `F` and its a-kernel have the same semi-stable extensions.
Oikarinen, Woltran (2011), Lemma 4, for semi-stable semantics. -/
theorem isSemiStable_admissibleKernel_iff :
    F.admissibleKernel.IsSemiStable E ↔ F.IsSemiStable E := by
  -- An admissible set has the same range in `F` and in its a-kernel.
  have hrange {T : Set U} (hT : F.IsAdmissible T) : T⊕_(F.admissibleKernel) = T⊕_F := by
    rw [AF.range, AF.range, hT.isConflictFree.attacked_admissibleKernel]
  -- Semi-stable extensions are the admissible sets with maximal range.
  rw [isSemiStable_iff_maximalFor_isAdmissible, isSemiStable_iff_maximalFor_isAdmissible]
  simp only [MaximalFor, isAdmissible_admissibleKernel_iff]
  -- So compare the ranges of `E` and of any other admissible set `T`.
  refine and_congr_right fun hE ↦ forall_congr' fun T ↦ imp_congr_right fun hT ↦ ?_
  rw [hrange hE, hrange hT]

/-- `F` and its a-kernel have the same ideal extension.
Oikarinen, Woltran (2011), Lemma 4, for ideal semantics. -/
theorem isIdeal_admissibleKernel_iff : F.admissibleKernel.IsIdeal E ↔ F.IsIdeal E := by
  -- Ideal extensions are defined by admissible sets and preferred extensions, which are the same.
  simp only [IsIdeal, isAdmissible_admissibleKernel_iff, isPreferred_admissibleKernel_iff]

/-- `F` and its a-kernel have the same eager extensions.
Oikarinen, Woltran (2011), Lemma 4, for eager semantics. -/
theorem isEager_admissibleKernel_iff : F.admissibleKernel.IsEager E ↔ F.IsEager E := by
  -- Eager extensions are defined by admissible sets and semi-stable extensions, which are the same.
  simp only [IsEager, isAdmissible_admissibleKernel_iff, isSemiStable_admissibleKernel_iff]

/-! ### Equality of a-kernels is preserved under expansion -/

/-- If `F` and `G` have the same a-kernel, then so do `F ⊔ H` and `G ⊔ H`.
Oikarinen, Woltran (2011), Lemma 5. -/
theorem admissibleKernel_sup_eq_of_admissibleKernel_eq
    (h : F.admissibleKernel = G.admissibleKernel) (H : AF U) :
    (F ⊔ H).admissibleKernel = (G ⊔ H).admissibleKernel := by
  -- `F` and `G` have the same arguments.
  have hargs : F.args = G.args := by rw [← admissibleKernel_args, h, admissibleKernel_args]
  -- `F` and `G` have the same s-kernel, and so do `F ⊔ H` and `G ⊔ H`.
  have hs : (F ⊔ H).stableKernel = (G ⊔ H).stableKernel :=
    stableKernel_sup_eq_of_stableKernel_eq (stableKernel_eq_of_admissibleKernel_eq h) H
  -- Every attack of the a-kernel of `F ⊔ H` is one of the a-kernel of `G ⊔ H`. This is stated for
  -- arbitrary `F` and `G`, since the other direction is symmetric.
  have hsub {F G : AF U} (h : F.admissibleKernel = G.admissibleKernel)
      (hs : (F ⊔ H).stableKernel = (G ⊔ H).stableKernel) {a b : U}
      (hab : (F ⊔ H).admissibleKernel.Attacks a b) : (G ⊔ H).admissibleKernel.Attacks a b := by
    by_cases hsab : (F ⊔ H).stableKernel.Attacks a b
    · -- `(a, b)` is in the s-kernel of `F ⊔ H`: then it is in the one of `G ⊔ H`, which is
      -- contained in the a-kernel.
      exact stableKernel_le_admissibleKernel.2 (hs ▸ hsab)
    · -- Otherwise `a` attacks itself in `F ⊔ H`, and `b` attacks neither `a` nor itself.
      rw [stableKernel_attacks] at hsab
      obtain ⟨hab, hcond⟩ := admissibleKernel_attacks.1 hab
      obtain ⟨hba, hbb⟩ : ¬(F ⊔ H).Attacks b a ∧ ¬(F ⊔ H).Attacks b b := by tauto
      rw [sup_attacks, not_or] at hba hbb
      -- The a-kernels of `F` and `G` have the same attacks.
      have hker (x y : U) :
          F.admissibleKernel.Attacks x y ↔ G.admissibleKernel.Attacks x y := by rw [h]
      -- `b` does not attack itself in `G`, since the a-kernel keeps all self-attacks.
      have hbbG : ¬G.Attacks b b := by simpa [hbb.1] using hker b b
      -- `b` does not attack `a` in `G`: the a-kernel of `G` would keep this attack, but it is not
      -- in the a-kernel of `F`.
      have hbaG : ¬G.Attacks b a := fun hba' ↦
        hba.1 (admissibleKernel_attacks.1
          ((hker b a).2 (admissibleKernel_attacks.2 ⟨hba', Or.inr (Or.inl hbbG)⟩))).1
      -- `a` attacks `b` in `G ⊔ H`: the attack is in `H`, or it is in `F`, whose a-kernel keeps it.
      have habG : (G ⊔ H).Attacks a b := by
        rcases sup_attacks.1 hab with habF | habH
        · -- The attack is in `F`, so it is in both a-kernels and in `G`.
          have habK := admissibleKernel_attacks.2 ⟨habF, Or.inr (Or.inr ⟨hba.1, hbb.1⟩)⟩
          exact sup_attacks.2 (Or.inl (admissibleKernel_attacks.1 ((hker a b).1 habK)).1)
        · -- The attack is in `H`.
          exact sup_attacks.2 (Or.inr habH)
      -- In `G ⊔ H`, `b` attacks neither `a` nor itself, so the a-kernel keeps `(a, b)`.
      refine admissibleKernel_attacks.2 ⟨habG, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · -- `b` does not attack `a`.
        exact fun hba' ↦ (sup_attacks.1 hba').elim hbaG hba.2
      · -- `b` does not attack itself.
        exact fun hbb' ↦ (sup_attacks.1 hbb').elim hbbG hbb.2
  ext p
  · -- The arguments of both unions agree.
    simp [hargs]
  · -- The attacks agree by applying the claim in both directions.
    exact ⟨hsub h hs, hsub h.symm hs.symm⟩

/-! ### Strong equivalence implies equal a-kernels -/

/-- If a framework has a unique preferred extension, then this is also its unique `σ`-extension.

TODO: look for a reference that states this property. -/
def Semantics.FollowsUniquePreferred (σ : Semantics U) : Prop :=
  ∀ (K : AF U) (S : Set U), (∀ E, K.IsPreferred E ↔ E = S) → σ K = {S}

/-- If a framework has a unique preferred extension, then this is also its unique semi-stable
extension. This also holds for infinite frameworks, although they need not have semi-stable
extensions in general. -/
theorem Semantics.semiStable_followsUniquePreferred :
    (semiStable : Semantics U).FollowsUniquePreferred := by
  intro K S hS
  ext E
  rw [mem_semiStable, mem_singleton_iff]
  constructor
  · -- "⇒": semi-stable extensions are preferred, so `E` can only be `S`.
    exact fun hss ↦ (hS E).1 hss.isPreferred
  · -- "⇐": `S` is preferred, hence complete.
    rintro rfl
    refine ⟨((hS E).2 rfl).isComplete, fun T hT _ ↦ ?_⟩
    -- Every complete `T` is contained in a preferred extension, which can only be `S`. So `S` has
    -- the largest range.
    obtain ⟨P, hTP, hP⟩ := hT.isAdmissible.exists_isPreferred_superset
    exact range_mono ((hS P).1 hP ▸ hTP)

/-- If a framework has a unique preferred extension, then this is also its ideal extension. -/
theorem Semantics.ideal_followsUniquePreferred :
    (ideal : Semantics U).FollowsUniquePreferred := by
  intro K S hS
  -- `S` is admissible, and the largest set that is contained in every preferred extension.
  have hpr := (hS S).2 rfl
  have hid : K.IsIdeal S :=
    ⟨⟨hpr.isAdmissible, fun P hP ↦ ((hS P).1 hP).ge⟩, fun T hT _ ↦ hT.2 S hpr⟩
  -- The ideal extension is unique.
  exact Set.ext fun E ↦ ⟨fun hE ↦ hE.unique hid, fun hE ↦ hE ▸ hid⟩

/-- If a framework has a unique preferred extension, then this is also its unique eager
extension. -/
theorem Semantics.eager_followsUniquePreferred :
    (eager : Semantics U).FollowsUniquePreferred := by
  intro K S hS
  -- `S` is also the unique semi-stable extension.
  have hss (P : Set U) : K.IsSemiStable P ↔ P = S :=
    Set.ext_iff.1 (semiStable_followsUniquePreferred K S hS) P
  -- So `S` is admissible, and the largest set that is contained in every semi-stable extension.
  have hea : K.IsEager S :=
    ⟨⟨((hS S).2 rfl).isAdmissible, fun P hP ↦ ((hss P).1 hP).ge⟩,
      fun T hT _ ↦ hT.2 S ((hss S).2 rfl)⟩
  -- The eager extension is unique, since there is a semi-stable extension.
  exact Set.ext fun E ↦ ⟨fun hE ↦ hE.unique ⟨S, (hss S).2 rfl⟩ hea, fun hE ↦ hE ▸ hea⟩

/-- Let every argument of `K` except `x` attack itself, and let `σ` be a semantics that follows a
unique preferred extension. Then `{x}` is a `σ`-extension iff it is admissible: the only preferred
extension is `{x}` if this set is admissible, and `∅` otherwise.

This is used to show that strongly equivalent frameworks have the same a-kernel. There `H` lets all
arguments except one attack themselves, so that it suffices to check whether this argument is
admissible on its own. -/
theorem singleton_mem_iff_isAdmissible (hσ : σ.FollowsUniquePreferred)
    (hself : ∀ c ∈ K.args, c ≠ x → K.Attacks c c) : {x} ∈ σ K ↔ K.IsAdmissible {x} := by
  -- Every admissible set is contained in `{x}`, since all other arguments attack themselves.
  have hsub {T : Set U} (hT : K.IsAdmissible T) : T ⊆ {x} := fun c hc ↦ by
    by_contra hcx
    exact hT.isConflictFree.not_attacks c hc c hc
      (hself c (hT.isConflictFree.subset_args hc) hcx)
  by_cases hx : K.IsAdmissible {x}
  · -- If `{x}` is admissible, it is the largest admissible set, so the only preferred extension.
    have hσK : σ K = {{x}} := hσ K {x} fun E ↦ by
      refine ⟨fun hE ↦ (hsub hE.isAdmissible).antisymm (hE.le_of_ge hx (hsub hE.isAdmissible)), ?_⟩
      rintro rfl
      exact ⟨hx, fun T hT _ ↦ hsub hT⟩
    simp [hσK, hx]
  · -- Otherwise `∅` is the only admissible set, so the only preferred extension.
    have hempty {T : Set U} (hT : K.IsAdmissible T) : T = ∅ :=
      (subset_singleton_iff_eq.1 (hsub hT)).resolve_right fun h ↦ hx (h ▸ hT)
    have hσK : σ K = {∅} := hσ K ∅ fun E ↦ by
      refine ⟨fun hE ↦ hempty hE.isAdmissible, ?_⟩
      rintro rfl
      exact ⟨isAdmissible_empty, fun T hT _ ↦ (hempty hT).subset⟩
    simp [hσK, hx]

/-- For different arguments `a` and `b` there is a framework `H` that reveals whether `a` attacks
`b` without attacking itself: for every framework `K` with the arguments `A`, all arguments of `K ⊔
H` except `a` attack themselves, and `{a}` is admissible in `K ⊔ H` iff `a` attacks `b` but not
itself in `K`. The paper uses this `H` in its proof of Theorem 2, in the case `a ≠ b` and
`(a, a) ∉ R(F^aκ)`. -/
theorem exists_isAdmissible_singleton_sup_iff_attacks {A : Set U} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) :
    ∃ H : AF U, ∀ K : AF U, K.args = A →
      (∀ c ∈ (K ⊔ H).args, c ≠ a → (K ⊔ H).Attacks c c) ∧
        ((K ⊔ H).IsAdmissible {a} ↔ ¬K.Attacks a a ∧ K.Attacks a b) := by
  -- In `H`, all arguments except `a` attack themselves, `b` attacks `a`, and `a` attacks every
  -- argument except `a` and `b`.
  let H : AF U := AF(A, {(x, x) | x ∈ A \ {a}} ∪ {(b, a)} ∪ {(a, x) | x ∈ A \ {a, b}})
  -- The attacks of `H`, written as a condition.
  have hH (x y : U) : H.Attacks x y ↔ (x ∈ A ∧ y ∈ A) ∧
      ((x = y ∧ x ≠ a) ∨ (x = b ∧ y = a) ∨ (x = a ∧ y ≠ a ∧ y ≠ b)) := by
    simp [H]; grind
  refine ⟨H, fun K hK ↦ ⟨?_, ?_, ?_⟩⟩
  · -- Every argument `c ≠ a` attacks itself in `H`.
    intro c hc hca
    have hcA : c ∈ A := hc.elim (fun h ↦ hK ▸ h) id
    exact Or.inr ((hH c c).2 ⟨⟨hcA, hcA⟩, Or.inl ⟨rfl, hca⟩⟩)
  · -- "⇒": let `{a}` be admissible. Then `a` does not attack itself.
    intro hadm
    refine ⟨fun haa ↦ hadm.isConflictFree.not_attacks a rfl a rfl (Or.inl haa), ?_⟩
    -- `b` attacks `a` in `H`, so `a` attacks `b`, and this attack is not one of `H`.
    have hba : (K ⊔ H).Attacks b a :=
      Or.inr ((hH b a).2 ⟨⟨hb, ha⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    obtain ⟨x, rfl, h | h⟩ := hadm.defends a rfl b hba
    · exact h
    · grind
  · -- "⇐": let `a` attack `b`, but not itself.
    rintro ⟨haa, hKab⟩
    -- `H` does not contain the attack `(a, a)` either.
    have hnot : ¬(K ⊔ H).Attacks a a := by
      rintro (h | h)
      · exact haa h
      · grind
    refine ⟨⟨singleton_subset_iff.2 (Or.inr ha), ?_⟩, ?_⟩
    · rintro _ rfl _ rfl
      exact hnot
    · -- `a` attacks every attacker `c`: `b` in `K`, and every other argument in `H`.
      intro x hx c hc
      rw [mem_singleton_iff.1 hx] at hc
      have hcA : c ∈ A := hc.elim (fun h ↦ hK ▸ (K.att_subset h).1) (fun h ↦ ((hH c a).1 h).1.1)
      by_cases hcb : c = b
      · exact ⟨a, rfl, Or.inl (hcb ▸ hKab)⟩
      · have hca : c ≠ a := fun h ↦ hnot (h ▸ hc)
        exact ⟨a, rfl, Or.inr ((hH a c).2 ⟨⟨ha, hcA⟩, Or.inr (Or.inr ⟨rfl, hca, hcb⟩)⟩)⟩

/-- For arguments `a` and `b` there is a framework `H` that reveals whether `b` defends itself
against `a`: for every framework `K` with the arguments `A`, all arguments of `K ⊔ H` except `b`
attack themselves, and `{b}` is admissible in `K ⊔ H` iff in `K`, `b` does not attack itself, and it
attacks `a` if `a` attacks `b`. For `a = b` this only says that `b` does not attack itself.

This covers the cases `a = b` and `(a, a) ∈ R(F^aκ)` in the paper's proof of Theorem 2, which treats
them separately. In the second one, its `H` does not contain the attack
`(a, a)`, since `a` already attacks itself in `F` and `G`; adding it allows one statement for both.
-/
theorem exists_isAdmissible_singleton_sup_iff_counterattacks (a : U) {A : Set U}
    (hb : b ∈ A) :
    ∃ H : AF U, ∀ K : AF U, K.args = A →
      (∀ c ∈ (K ⊔ H).args, c ≠ b → (K ⊔ H).Attacks c c) ∧
        ((K ⊔ H).IsAdmissible {b} ↔ ¬K.Attacks b b ∧ (K.Attacks a b → K.Attacks b a)) := by
  -- In `H`, all arguments except `b` attack themselves, and `b` attacks every argument except `a`
  -- and `b`.
  let H : AF U := AF(A, {(x, x) | x ∈ A \ {b}} ∪ {(b, x) | x ∈ A \ {a, b}})
  -- The attacks of `H`, written as a condition.
  have hH (x y : U) : H.Attacks x y ↔ (x ∈ A ∧ y ∈ A) ∧
      ((x = y ∧ x ≠ b) ∨ (x = b ∧ y ≠ b ∧ y ≠ a)) := by
    simp [H]; grind
  refine ⟨H, fun K hK ↦ ⟨?_, ?_, ?_⟩⟩
  · -- Every argument `c ≠ b` attacks itself in `H`.
    intro c hc hcb
    have hcA : c ∈ A := hc.elim (fun h ↦ hK ▸ h) id
    exact Or.inr ((hH c c).2 ⟨⟨hcA, hcA⟩, Or.inl ⟨rfl, hcb⟩⟩)
  · -- "⇒": let `{b}` be admissible. Then `b` does not attack itself.
    intro hadm
    refine ⟨fun hbb ↦ hadm.isConflictFree.not_attacks b rfl b rfl (Or.inl hbb), fun hKab ↦ ?_⟩
    -- If `a` attacks `b`, then `b` attacks `a`, and this attack is not one of `H`.
    obtain ⟨x, rfl, h | h⟩ := hadm.defends b rfl a (Or.inl hKab)
    · exact h
    · grind
  · -- "⇐": let `b` not attack itself, and attack `a` if `a` attacks `b`.
    rintro ⟨hbb, hcounter⟩
    -- `H` does not contain the attack `(b, b)` either.
    have hnot : ¬(K ⊔ H).Attacks b b := by
      rintro (h | h)
      · exact hbb h
      · grind
    refine ⟨⟨singleton_subset_iff.2 (Or.inr hb), ?_⟩, ?_⟩
    · rintro _ rfl _ rfl
      exact hnot
    · -- `b` attacks every attacker `c`: `a` in `K`, and every other argument in `H`.
      intro x hx c hc
      rw [mem_singleton_iff.1 hx] at hc
      have hcA : c ∈ A := hc.elim (fun h ↦ hK ▸ (K.att_subset h).1) (fun h ↦ ((hH c b).1 h).1.1)
      have hcb : c ≠ b := fun h ↦ hnot (h ▸ hc)
      by_cases hca : c = a
      · rw [hca] at hc hcb ⊢
        -- The attack `(a, b)` is not one of `H`, so it is one of `K`.
        have hKab : K.Attacks a b := hc.resolve_right fun h ↦ by grind
        exact ⟨b, rfl, Or.inl (hcounter hKab)⟩
      · exact ⟨b, rfl, Or.inr ((hH b c).2 ⟨⟨hb, hcA⟩, Or.inr ⟨rfl, hcb, hca⟩⟩)⟩

/-- Let `σ` be a semantics that follows a unique preferred extension. Frameworks that are strongly
equivalent under `σ` have the same a-kernel. Oikarinen, Woltran (2011), Theorem 2, "(c) ⇒ (a)" to
"(f) ⇒ (a)". -/
theorem admissibleKernel_eq_of_stronglyEquivalent (hσ : σ.FollowsUniquePreferred)
    (h : F.StronglyEquivalent σ G) : F.admissibleKernel = G.admissibleKernel := by
  -- If all arguments except `x` attack themselves and nothing attacks `x`, then `{x}` is
  -- admissible, and hence a `σ`-extension.
  have hσ' (K : AF U) (x : U) (hx : x ∈ K.args) (hself : ∀ c ∈ K.args, c ≠ x → K.Attacks c c)
      (hnot : ∀ c, ¬K.Attacks c x) : {x} ∈ σ K := by
    refine (singleton_mem_iff_isAdmissible hσ hself).2 ⟨⟨singleton_subset_iff.2 hx, ?_⟩, ?_⟩
    · rintro _ rfl _ rfl
      exact hnot _
    · rintro _ rfl c hc
      exact (hnot c hc).elim
  -- So `F` and `G` have the same arguments.
  have hargs : F.args = G.args :=
    (args_subset_of_stronglyEquivalent hσ' h).antisymm
      (args_subset_of_stronglyEquivalent hσ' ((stronglyEquivalent_equivalence _).symm h))
  -- `F` and `G` agree on whether `b` defends itself against `a` without attacking itself.
  have hcounter (a : U) {b : U} (hb : b ∈ F.args) :
      (¬F.Attacks b b ∧ (F.Attacks a b → F.Attacks b a)) ↔
        (¬G.Attacks b b ∧ (G.Attacks a b → G.Attacks b a)) := by
    obtain ⟨H, hH⟩ := exists_isAdmissible_singleton_sup_iff_counterattacks a hb
    obtain ⟨hselfF, hF⟩ := hH F rfl
    obtain ⟨hselfG, hG⟩ := hH G hargs.symm
    rw [← hF, ← hG, ← singleton_mem_iff_isAdmissible hσ hselfF,
      ← singleton_mem_iff_isAdmissible hσ hselfG, h H]
  -- `F` and `G` agree on whether `a` attacks `b` without attacking itself.
  have hattack {a b : U} (ha : a ∈ F.args) (hb : b ∈ F.args) (hab : a ≠ b) :
      (¬F.Attacks a a ∧ F.Attacks a b) ↔ (¬G.Attacks a a ∧ G.Attacks a b) := by
    obtain ⟨H, hH⟩ := exists_isAdmissible_singleton_sup_iff_attacks ha hb hab
    obtain ⟨hselfF, hF⟩ := hH F rfl
    obtain ⟨hselfG, hG⟩ := hH G hargs.symm
    rw [← hF, ← hG, ← singleton_mem_iff_isAdmissible hσ hselfF,
      ← singleton_mem_iff_isAdmissible hσ hselfG, h H]
  ext p
  · simp [hargs]
  · obtain ⟨a, b⟩ := p
    change F.admissibleKernel.Attacks a b ↔ G.admissibleKernel.Attacks a b
    by_cases hmem : a ∈ F.args ∧ b ∈ F.args
    · obtain ⟨ha, hb⟩ := hmem
      -- `F` and `G` have the same self-attacks.
      have hselfa : F.Attacks a a ↔ G.Attacks a a := by simpa using (hcounter a ha).not
      have hselfb : F.Attacks b b ↔ G.Attacks b b := by simpa using (hcounter b hb).not
      by_cases hab : a = b
      · -- The a-kernels keep self-attacks.
        subst hab
        simpa using hselfa
      · -- If `a` does not attack itself, use `hattack`, and otherwise `hcounter`.
        have h₁ := hattack ha hb hab
        have h₂ := hcounter a hb
        rw [admissibleKernel_attacks, admissibleKernel_attacks]
        by_cases haa : F.Attacks a a
        · by_cases hbb : F.Attacks b b
          · -- If `a` and `b` attack themselves, `(a, b)` is removed in both a-kernels.
            simp [hab, haa, hbb, hselfa.1 haa, hselfb.1 hbb]
          · -- If only `a` attacks itself, `(a, b)` is kept iff `b` does not counterattack.
            simpa [hab, haa, hbb, hselfa.1 haa, hselfb.not.1 hbb, not_imp] using h₂.not
        · -- If `a` does not attack itself, `(a, b)` is kept iff it is an attack.
          simpa [hab, haa, hselfa.not.1 haa] using h₁
    · -- Only arguments attack each other.
      exact iff_of_false (fun hF ↦ hmem (F.admissibleKernel.att_subset hF))
        (fun hG ↦ hmem (hargs ▸ G.admissibleKernel.att_subset hG))

/-! ### The characterization of strong equivalence -/

/-- Two frameworks have the same a-kernel iff they are strongly equivalent under admissible,
semi-stable, preferred, ideal or eager semantics. Oikarinen, Woltran (2011), Theorem 2.

Note: the paper only considers finite frameworks, the results for infinite AFs are from Baumann,
Spanring (2017). This needs two minor changes to the proof, to avoid using that finite frameworks
guarantee semi-stable extensions:
`AF.args_subset_of_stronglyEquivalent` uses a different `H`, and
`AF.Semantics.semiStable_followsUniquePreferred` is shown without finiteness. -/
theorem admissibleKernel_tfae (F G : AF U) : List.TFAE [
    F.admissibleKernel = G.admissibleKernel,
    F.StronglyEquivalent Semantics.admissible G,
    F.StronglyEquivalent Semantics.semiStable G,
    F.StronglyEquivalent Semantics.preferred G,
    F.StronglyEquivalent Semantics.ideal G,
    F.StronglyEquivalent Semantics.eager G] := by
  tfae_have 1 → 2 := by
    -- Go from `F ⊔ H` to its a-kernel, which is the one of `G ⊔ H`, and back to `G ⊔ H`.
    intro h H
    ext E
    rw [Semantics.mem_admissible, Semantics.mem_admissible, ← isAdmissible_admissibleKernel_iff,
      admissibleKernel_sup_eq_of_admissibleKernel_eq h H, isAdmissible_admissibleKernel_iff]
  tfae_have 1 → 3 := by
    -- The same argument for semi-stable extensions.
    intro h H
    ext E
    rw [Semantics.mem_semiStable, Semantics.mem_semiStable, ← isSemiStable_admissibleKernel_iff,
      admissibleKernel_sup_eq_of_admissibleKernel_eq h H, isSemiStable_admissibleKernel_iff]
  tfae_have 2 → 4 :=
    -- Preferred extensions are the maximal admissible sets, so they are the same if the admissible
    -- sets are.
    fun h H ↦ Equivalent.preferred_of_admissible (h H)
  tfae_have 2 → 5 :=
    -- Ideal extensions are defined by admissible sets, in part through the preferred extensions.
    fun h H ↦ Equivalent.ideal_of_admissible (h H)
  tfae_have 1 → 6 := by
    -- The same argument as for semi-stable extensions.
    intro h H
    ext E
    rw [Semantics.mem_eager, Semantics.mem_eager, ← isEager_admissibleKernel_iff,
      admissibleKernel_sup_eq_of_admissibleKernel_eq h H, isEager_admissibleKernel_iff]
  tfae_have 3 → 1 :=
    -- A unique preferred extension is also the unique semi-stable extension.
    admissibleKernel_eq_of_stronglyEquivalent Semantics.semiStable_followsUniquePreferred
  tfae_have 4 → 1 :=
    -- The same argument for preferred semantics, where the condition holds trivially.
    admissibleKernel_eq_of_stronglyEquivalent fun _ _ hS ↦ Set.ext hS
  tfae_have 5 → 1 :=
    -- A unique preferred extension is also the ideal extension.
    admissibleKernel_eq_of_stronglyEquivalent Semantics.ideal_followsUniquePreferred
  tfae_have 6 → 1 :=
    -- A unique preferred extension is also the unique eager extension.
    admissibleKernel_eq_of_stronglyEquivalent Semantics.eager_followsUniquePreferred
  tfae_finish

/-- Two frameworks have the same a-kernel iff they are strongly equivalent under admissible
semantics. Oikarinen, Woltran (2011), Theorem 2, "(a) iff (b)". -/
theorem admissibleKernel_eq_iff_stronglyEquivalent_admissible :
    F.admissibleKernel = G.admissibleKernel ↔ F.StronglyEquivalent Semantics.admissible G :=
  -- The first two statements of Theorem 2.
  (admissibleKernel_tfae F G).out 1 2

/-- Two frameworks have the same a-kernel iff they are strongly equivalent under semi-stable
semantics. Oikarinen, Woltran (2011), Theorem 2, "(a) iff (c)". -/
theorem admissibleKernel_eq_iff_stronglyEquivalent_semiStable :
    F.admissibleKernel = G.admissibleKernel ↔ F.StronglyEquivalent Semantics.semiStable G :=
  -- The first and the third statement of Theorem 2.
  (admissibleKernel_tfae F G).out 1 3

/-- Two frameworks have the same a-kernel iff they are strongly equivalent under preferred
semantics. Oikarinen, Woltran (2011), Theorem 2, "(a) iff (d)". -/
theorem admissibleKernel_eq_iff_stronglyEquivalent_preferred :
    F.admissibleKernel = G.admissibleKernel ↔ F.StronglyEquivalent Semantics.preferred G :=
  -- The first and the fourth statement of Theorem 2.
  (admissibleKernel_tfae F G).out 1 4

/-- Two frameworks have the same a-kernel iff they are strongly equivalent under ideal semantics.
Oikarinen, Woltran (2011), Theorem 2, "(a) iff (e)". -/
theorem admissibleKernel_eq_iff_stronglyEquivalent_ideal :
    F.admissibleKernel = G.admissibleKernel ↔ F.StronglyEquivalent Semantics.ideal G :=
  -- The first and the fifth statement of Theorem 2.
  (admissibleKernel_tfae F G).out 1 5

/-- Two frameworks have the same a-kernel iff they are strongly equivalent under eager semantics.
Oikarinen, Woltran (2011), Theorem 2, "(a) iff (f)". -/
theorem admissibleKernel_eq_iff_stronglyEquivalent_eager :
    F.admissibleKernel = G.admissibleKernel ↔ F.StronglyEquivalent Semantics.eager G :=
  -- The first and the last statement of Theorem 2.
  (admissibleKernel_tfae F G).out 1 6

end AF

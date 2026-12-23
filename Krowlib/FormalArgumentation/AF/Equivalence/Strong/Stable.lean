/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Equivalence.Strong.Basic

/-!
# Strong equivalence under stable and stage semantics

Attacks from a self-attacking argument to other arguments never matter for stable and stage
extensions, no matter how the framework is extended. Removing them gives the s-kernel, and two
frameworks are strongly equivalent under stable or stage semantics iff their s-kernels are equal.

## Main definitions

* `AF.stableKernel F`: the s-kernel of `F`. Oikarinen, Woltran (2011), Definition 3.

## Main results

* `AF.isStable_stableKernel_iff`: `F` and its s-kernel have the same stable extensions.
  Oikarinen, Woltran (2011), Lemma 1.
* `AF.stableKernel_sup_eq_of_stableKernel_eq`: equality of s-kernels is preserved when both
  frameworks are extended by the same framework. Oikarinen, Woltran (2011), Lemma 2.
* `AF.stableKernel_eq_iff_stronglyEquivalent`: two frameworks have the same s-kernel iff they are
  strongly equivalent under stable semantics. Needs one fresh argument.
  Oikarinen, Woltran (2011), Theorem 1.
* `AF.stableKernel_eq_iff_stronglyEquivalent_stage`: the same for stage semantics. Needs one fresh
  argument. Gaggl, Woltran (2011), Theorem 2.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
* S. A. Gaggl, S. Woltran, *Strong equivalence for argumentation semantics based on conflict-free
  sets*, ECSQARU 2011.
* R. Baumann, C. Spanring, *A study of unrestricted abstract argumentation frameworks*, IJCAI 2017.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {G : AF U} {S E : Set U} {a b : U}

/-! ### The s-kernel -/

/-- The s-kernel of `F` removes the attacks that never matter for stable semantics: an attack from
`a` to a different argument `b` is removed if `a` attacks itself. Oikarinen, Woltran (2011),
Definition 3. -/
def stableKernel : AF U where
  args := F.args
  att := F.att \ {(a, b) : U × U | a ≠ b ∧ (a, a) ∈ F.att}
  att_subset := sdiff_subset.trans F.att_subset

variable {F}

/-- The s-kernel has the same arguments as `F`. -/
@[simp] theorem stableKernel_args : F.stableKernel.args = F.args := rfl

/-- `a` attacks `b` in the s-kernel iff it does so in `F` and the attack is not removed: `a = b`, or
`a` does not attack itself. -/
theorem stableKernel_attacks :
    F.stableKernel.Attacks a b ↔ F.Attacks a b ∧ (a = b ∨ ¬F.Attacks a a) := by
  -- "Not (`a ≠ b` and `a` attacks itself)" is the same as "`a = b` or `a` does not attack itself".
  simp only [stableKernel, attacks_iff, mem_sdiff, mem_ofPred_eq, not_and, or_iff_not_imp_left,
    ne_eq]

/-- The s-kernel keeps all self-attacks. -/
@[simp] theorem stableKernel_attacks_self : F.stableKernel.Attacks a a ↔ F.Attacks a a := by
  -- Only attacks between different arguments are removed.
  simp [stableKernel_attacks]

/-! ### The s-kernel has the same stable extensions -/

/-- `F` and its s-kernel have the same conflict-free sets. This is used for stable semantics
(`AF.isStable_stableKernel_iff`), stage semantics
(`AF.stronglyEquivalent_stage_of_stableKernel_eq`) and the a-kernel
(`AF.isAdmissible_admissibleKernel_iff`). -/
theorem isConflictFree_stableKernel_iff :
    F.stableKernel.IsConflictFree S ↔ F.IsConflictFree S := by
  constructor
  · -- "⇒": let `a, b ∈ S` with `a` attacking `b` in `F`.
    refine fun hcf ↦ ⟨hcf.subset_args, fun a ha b hb hab ↦ ?_⟩
    -- `a` does not attack itself, so the attack is still there in the s-kernel: a contradiction.
    have haa : ¬F.Attacks a a := fun h ↦ hcf.not_attacks a ha a ha (stableKernel_attacks_self.2 h)
    exact hcf.not_attacks a ha b hb (stableKernel_attacks.2 ⟨hab, Or.inr haa⟩)
  · -- "⇐": the s-kernel has fewer attacks than `F`.
    exact fun hcf ↦ ⟨hcf.subset_args, fun a ha b hb hab ↦
      hcf.not_attacks a ha b hb ((stableKernel_attacks.1 hab).1)⟩

/-- A conflict-free set attacks the same arguments in `F` and in its s-kernel. This is used for
stable semantics (`AF.isStable_stableKernel_iff`), stage semantics
(`AF.stronglyEquivalent_stage_of_stableKernel_eq`) and the a-kernel
(`AF.IsConflictFree.attacked_admissibleKernel`). -/
theorem IsConflictFree.attacked_stableKernel (hcf : F.IsConflictFree S) :
    S⁺_(F.stableKernel) = S⁺_F := by
  ext a
  -- A member `b` of `S` does not attack itself, so none of its attacks are removed.
  refine exists_congr fun b ↦ and_congr_right fun hb ↦ ?_
  simp [stableKernel_attacks, hcf.not_attacks b hb b hb]

/-- `F` and its s-kernel have the same stable extensions. Oikarinen, Woltran (2011), Lemma 1. -/
theorem isStable_stableKernel_iff : F.stableKernel.IsStable E ↔ F.IsStable E := by
  constructor
  · -- "⇒": `E` is conflict-free in `F` and attacks the same arguments there.
    intro hst
    have hcf := isConflictFree_stableKernel_iff.1 hst.isConflictFree
    exact ⟨hcf, hcf.attacked_stableKernel ▸ hst.mem_attacked⟩
  · -- "⇐": the same argument in the other direction.
    intro hst
    have hcf := hst.isConflictFree
    exact ⟨isConflictFree_stableKernel_iff.2 hcf, hcf.attacked_stableKernel ▸ hst.mem_attacked⟩

/-! ### Equal s-kernels imply strong equivalence -/

/-- If `F` and `G` have the same s-kernel, then so do `F ⊔ H` and `G ⊔ H`.
Oikarinen, Woltran (2011), Lemma 2. -/
theorem stableKernel_sup_eq_of_stableKernel_eq (h : F.stableKernel = G.stableKernel) (H : AF U) :
    (F ⊔ H).stableKernel = (G ⊔ H).stableKernel := by
  -- `F` and `G` have the same arguments.
  have hargs : F.args = G.args := by rw [← stableKernel_args, h, stableKernel_args]
  -- `F` and `G` have the same self-attacks, since the s-kernel keeps them.
  have hself (a : U) : F.Attacks a a ↔ G.Attacks a a := by
    rw [← stableKernel_attacks_self, h, stableKernel_attacks_self]
  -- `F` and `G` have the same attacks from arguments that do not attack themselves.
  have hatt (a b : U) (ha : ¬F.Attacks a a) : F.Attacks a b ↔ G.Attacks a b := by
    have hab : F.stableKernel.Attacks a b ↔ G.stableKernel.Attacks a b := by rw [h]
    simpa [stableKernel_attacks, ha, (hself a).not.1 ha] using hab
  ext p
  · -- The arguments of both unions agree.
    simp [hargs]
  · obtain ⟨a, b⟩ := p
    change (F ⊔ H).stableKernel.Attacks a b ↔ (G ⊔ H).stableKernel.Attacks a b
    simp only [stableKernel_attacks, sup_attacks, hself]
    by_cases hab : a = b
    · -- A self-attack is in one union iff it is in the other.
      subst hab
      simp [hself]
    · by_cases ha : F.Attacks a a
      · -- If `a` attacks itself in `F`, then also in `G`, and `(a, b)` is removed on both sides.
        simp [hab, (hself a).1 ha]
      · -- Otherwise `F` and `G` agree on the attack `(a, b)`.
        simp [hatt a b ha]

/-- Frameworks with the same s-kernel are strongly equivalent under stable semantics.
Oikarinen, Woltran (2011), Theorem 1, "⇒". -/
theorem stronglyEquivalent_stable_of_stableKernel_eq (h : F.stableKernel = G.stableKernel) :
    F.StronglyEquivalent Semantics.stable G := by
  intro H
  ext E
  -- Go from `F ⊔ H` to its s-kernel, which is the one of `G ⊔ H`, and back to `G ⊔ H`.
  rw [Semantics.mem_stable, Semantics.mem_stable, ← isStable_stableKernel_iff,
    stableKernel_sup_eq_of_stableKernel_eq h H, isStable_stableKernel_iff]

/-! ### Strong equivalence implies equal s-kernels -/

/-- If `F` and `G` are strongly equivalent under stable semantics, then every argument of `F` is one
of `G`. This is used for `AF.stableKernel_eq_iff_stronglyEquivalent`.

Note: this needs one fresh argument, `c`, which attacks all arguments except `a`. -/
theorem args_subset_of_stronglyEquivalent_stable
    (h : F.StronglyEquivalent Semantics.stable G) {c : U} (hcF : c ∉ F.args) (hcG : c ∉ G.args) :
    F.args ⊆ G.args := by
  intro a haF
  by_contra haG
  have hca : c ≠ a := fun hca ↦ hcF (hca ▸ haF)
  -- `H` adds `c` and lets it attack all arguments except `a`; `H'` also contains `a` itself.
  let B : Set U := (F.args ∪ G.args) \ {a}
  let H : AF U := AF(insert c B, {(c, x) | x ∈ B})
  -- The attacks of `H`, written as a condition.
  have hH (x y : U) : H.Attacks x y ↔ x = c ∧ y ∈ B := by
    simp [H, and_comm, eq_comm]
  let A : AF U := AF({a}, ∅)
  -- `a` is an argument of `F`, so adding it to `F ⊔ H` changes nothing.
  have hF : F ⊔ (H ⊔ A) = F ⊔ H := by
    have hA : A ≤ F := ⟨singleton_subset_iff.2 haF, empty_subset _⟩
    rw [sup_comm H A, ← sup_assoc, sup_eq_left.2 hA]
  -- `{a, c}` is stable in `G ⊔ H'`.
  have hst : (G ⊔ (H ⊔ A)).IsStable {a, c} := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- `a` and `c` are arguments of `H'`.
      rintro x (rfl | rfl) <;> simp [A, H]
    · -- Neither is attacked: they are not arguments of `G`, and `c` only attacks members of `B`.
      rintro x - y hy (hxy | hxy | hxy)
      · rcases hy with rfl | rfl
        · exact haG (G.att_subset hxy).2
        · exact hcG (G.att_subset hxy).2
      · have hyB : y ∈ B := ((hH x y).1 hxy).2
        rcases hy with rfl | rfl
        · exact hyB.2 rfl
        · exact hyB.1.elim hcF hcG
      · exact hxy
    · -- Every other argument belongs to `B`, so `c` attacks it.
      intro x hx hxS
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxS
      have hxB : x ∈ B := by
        rcases hx with hxG | (hxc | hxB) | hxa
        · exact ⟨Or.inr hxG, hxS.1⟩
        · exact absurd hxc hxS.2
        · exact hxB
        · exact absurd hxa hxS.1
      exact ⟨c, by simp, Or.inr (Or.inl ((hH c x).2 ⟨rfl, hxB⟩))⟩
  -- By strong equivalence, `{a, c}` is stable in `F ⊔ H' = F ⊔ H`, and hence in `G ⊔ H`.
  have hst' : (G ⊔ H).IsStable {a, c} := by
    have hst₁ : {a, c} ∈ Semantics.stable (F ⊔ (H ⊔ A)) := (h (H ⊔ A)).symm ▸ hst
    rw [hF, h H] at hst₁
    exact hst₁
  -- But `a` is not an argument of `G ⊔ H`.
  rcases hst'.isConflictFree.subset_args (mem_insert a {c}) with haG' | haca | haB
  · exact haG haG'
  · exact hca haca.symm
  · exact haB.2 rfl

/-- For arguments `a` and `b` there is a framework `H` that reveals the attack `(a, b)`: for every
framework `K` with the arguments `A`, the set `{a}` is stable in `K ⊔ H` iff `a` does not attack
itself in `K`, and `a = b` or `a` attacks `b` in `K`. This is used for
`AF.stableKernel_eq_iff_stronglyEquivalent`, and also for
`AF.stableKernel_eq_iff_stronglyEquivalent_stage`, which needs the arguments and the attackers
of `H`. -/
theorem exists_isStable_singleton_sup_iff {A : Set U} (ha : a ∈ A) (hb : b ∈ A) :
    ∃ H : AF U, H.args = A ∧ (∀ x y, H.Attacks x y → x = a) ∧ ∀ K : AF U, K.args = A →
      ((K ⊔ H).IsStable {a} ↔ ¬K.Attacks a a ∧ (a = b ∨ K.Attacks a b)) := by
  -- In `H`, `a` attacks every argument except `a` and `b`.
  let H : AF U := AF(A, {(a, x) | x ∈ A \ {a, b}})
  -- The attacks of `H`, written as a condition.
  have hH (x y : U) : H.Attacks x y ↔ x = a ∧ y ∈ A \ {a, b} := by simp [H]; grind
  refine ⟨H, rfl, fun x y h ↦ ((hH x y).1 h).1, fun K hK ↦ ?_⟩
  constructor
  · -- "⇒": let `{a}` be stable.
    intro hst
    refine ⟨fun haa ↦ hst.isConflictFree.not_attacks a rfl a rfl (Or.inl haa), ?_⟩
    -- If `b ≠ a`, then `a` attacks `b`, and this attack is not one of `H`.
    refine or_iff_not_imp_left.2 fun hab ↦ ?_
    obtain ⟨x, rfl, hxb | hxb⟩ := hst.mem_attacked b (Or.inr hb) (Ne.symm hab)
    · exact hxb
    · exact absurd (by simp) ((hH x b).1 hxb).2.2
  · -- "⇐": `{a}` is conflict-free, since `H` does not contain the attack `(a, a)` either.
    rintro ⟨haa, hab⟩
    refine ⟨⟨singleton_subset_iff.2 (Or.inr ha), ?_⟩, ?_⟩
    · rintro _ rfl _ rfl (h | h)
      · exact haa h
      · exact ((hH _ _).1 h).2.2 (by simp)
    · -- `a` attacks `b` in `K` and every other argument in `H`.
      intro c hc hca
      have hcA : c ∈ A := hc.elim (fun h ↦ hK ▸ h) id
      by_cases hcb : c = b
      · subst hcb
        exact ⟨a, rfl, Or.inl (hab.resolve_left (Ne.symm hca))⟩
      · exact ⟨a, rfl, Or.inr ((hH a c).2 ⟨rfl, hcA, by simpa [hcb] using hca⟩)⟩

/-- Two frameworks with the same arguments have the same s-kernel if they agree, for all arguments
`a` and `b`, on the property revealed by `AF.exists_isStable_singleton_sup_iff`: `a` does not attack
itself, and `a = b` or `a` attacks `b`. This is used for `AF.stableKernel_eq_iff_stronglyEquivalent`
and `AF.stableKernel_eq_iff_stronglyEquivalent_stage`. -/
theorem stableKernel_eq_of_forall_iff (hargs : F.args = G.args)
    (hreveal : ∀ a ∈ F.args, ∀ b ∈ F.args, (¬F.Attacks a a ∧ (a = b ∨ F.Attacks a b)) ↔
      (¬G.Attacks a a ∧ (a = b ∨ G.Attacks a b))) : F.stableKernel = G.stableKernel := by
  ext p
  · -- The s-kernels have the same arguments as `F` and `G`.
    simp [hargs]
  · obtain ⟨a, b⟩ := p
    change F.stableKernel.Attacks a b ↔ G.stableKernel.Attacks a b
    by_cases hab : a ∈ F.args ∧ b ∈ F.args
    · -- For `b = a` this says that `F` and `G` have the same self-attacks.
      have hself : F.Attacks a a ↔ G.Attacks a a := by simpa using (hreveal a hab.1 a hab.1).not
      -- So the two s-kernels agree on `(a, a)`, and for `a ≠ b` also on `(a, b)`.
      have hne := hreveal a hab.1 b hab.2
      rw [stableKernel_attacks, stableKernel_attacks]
      by_cases heq : a = b
      · subst heq
        simpa using hself
      · simpa [heq, and_comm] using hne
    · -- Only arguments attack each other.
      exact iff_of_false (fun hF ↦ hab (F.stableKernel.att_subset hF))
        (fun hG ↦ hab (hargs ▸ G.stableKernel.att_subset hG))

/-- Two frameworks have the same s-kernel iff they are strongly equivalent under stable semantics.
Oikarinen, Woltran (2011), Theorem 1.

Note: "⇐" needs one fresh argument, as in Baumann, Spanring (2017), Theorem 4(3). It fails without
one, see Baumann, Spanring (2017), Example 3. -/
theorem stableKernel_eq_iff_stronglyEquivalent (hfresh : ∃ c, c ∉ F.args ∧ c ∉ G.args) :
    F.stableKernel = G.stableKernel ↔ F.StronglyEquivalent Semantics.stable G := by
  -- "⇒" is shown above and needs no fresh argument. "⇐": let `F` and `G` be strongly equivalent.
  refine ⟨stronglyEquivalent_stable_of_stableKernel_eq, fun h ↦ ?_⟩
  obtain ⟨c, hcF, hcG⟩ := hfresh
  -- `F` and `G` have the same arguments.
  have hargs : F.args = G.args :=
    (args_subset_of_stronglyEquivalent_stable h hcF hcG).antisymm
      (args_subset_of_stronglyEquivalent_stable
        ((stronglyEquivalent_equivalence _).symm h) hcG hcF)
  -- Strong equivalence for the framework `H` revealing the attack `(a, b)`.
  have hreveal {a b : U} (ha : a ∈ F.args) (hb : b ∈ F.args) :
      (¬F.Attacks a a ∧ (a = b ∨ F.Attacks a b)) ↔
        (¬G.Attacks a a ∧ (a = b ∨ G.Attacks a b)) := by
    obtain ⟨H, -, -, hH⟩ := exists_isStable_singleton_sup_iff ha hb
    rw [← hH F rfl, ← hH G hargs.symm, ← Semantics.mem_stable, ← Semantics.mem_stable, h H]
  exact stableKernel_eq_of_forall_iff hargs fun _ ha _ hb ↦ hreveal ha hb

/-! ### Stage semantics -/

/-- Frameworks with the same s-kernel are strongly equivalent under stage semantics.
Gaggl, Woltran (2011), Theorem 2, "⇐". -/
theorem stronglyEquivalent_stage_of_stableKernel_eq (h : F.stableKernel = G.stableKernel) :
    F.StronglyEquivalent Semantics.stage G := by
  intro H
  ext E
  -- Every framework `K` has the same stage extensions as its s-kernel.
  have hker (K : AF U) : K.stableKernel.IsStage E ↔ K.IsStage E := by
    -- A conflict-free set has the same range in `K` and in its s-kernel.
    have hrange {T : Set U} (hT : K.IsConflictFree T) : T⊕_(K.stableKernel) = T⊕_K := by
      rw [AF.range, AF.range, hT.attacked_stableKernel]
    -- The conflict-free sets are also the same.
    simp only [IsStage, MaximalFor, isConflictFree_stableKernel_iff]
    -- So compare the ranges of `E` and of any other conflict-free set `T`.
    refine and_congr_right fun hE ↦ forall_congr' fun T ↦ imp_congr_right fun hT ↦ ?_
    rw [hrange hE, hrange hT]
  -- Go from `F ⊔ H` to its s-kernel, which is the one of `G ⊔ H`, and back to `G ⊔ H`.
  rw [Semantics.mem_stage, Semantics.mem_stage, ← hker,
    stableKernel_sup_eq_of_stableKernel_eq h H, hker]

/-- Two frameworks have the same s-kernel iff they are strongly equivalent under stage semantics.
Gaggl, Woltran (2011), Theorem 2.

Note: "⇐" needs one fresh argument, as in Baumann, Spanring (2017), Theorem 4(3). It fails without
one, see Gaggl, Woltran (2011), Example 4.

Deviation: the framework `H` in the proof of Gaggl, Woltran (2011) contains the attack `(a, a)`, so
`{a}` is not a stage extension of `F ⊔ H`, contrary to what the proof claims. Here `H` leaves out
this attack and `(b, b)`, which is not needed. It also covers self-attacks (`a = b`), for which
Gaggl, Woltran (2011) use a different framework in Lemma 3. -/
theorem stableKernel_eq_iff_stronglyEquivalent_stage (hfresh : ∃ c, c ∉ F.args ∧ c ∉ G.args) :
    F.stableKernel = G.stableKernel ↔ F.StronglyEquivalent Semantics.stage G := by
  -- "⇒" is shown above and needs no fresh argument. "⇐": let `F` and `G` be strongly equivalent.
  refine ⟨stronglyEquivalent_stage_of_stableKernel_eq, fun h ↦ ?_⟩
  obtain ⟨c, hcF, -⟩ := hfresh
  -- If all arguments except `x` attack themselves and nothing attacks `x`, then `{x}` is a stage
  -- extension: it is conflict-free, and every conflict-free set is contained in `{x}`.
  have hstage (K : AF U) (x : U) (hx : x ∈ K.args) (hself : ∀ c ∈ K.args, c ≠ x → K.Attacks c c)
      (hnot : ∀ c, ¬K.Attacks c x) : {x} ∈ Semantics.stage K := by
    refine ⟨⟨singleton_subset_iff.2 hx, ?_⟩, fun T hT _ ↦ range_mono fun d hd ↦ ?_⟩
    · rintro _ rfl _ rfl
      exact hnot _
    by_contra hdx
    exact hT.not_attacks d hd d hd (hself d (hT.subset_args hd) hdx)
  -- So `F` and `G` have the same arguments.
  have hargs : F.args = G.args :=
    (args_subset_of_stronglyEquivalent hstage h).antisymm
      (args_subset_of_stronglyEquivalent hstage ((stronglyEquivalent_equivalence _).symm h))
  -- `C` adds the fresh argument `c`, which attacks all arguments of `F` and `G`.
  let C : AF U := AF(insert c F.args, {(c, x) | x ∈ F.args})
  -- The attacks of `C`, written as a condition.
  have hC (x y : U) : C.Attacks x y ↔ x = c ∧ y ∈ F.args := by
    simp [C, and_comm, eq_comm]
  -- It remains to compare the attacks of `F` and `G` from `a` to `b`.
  refine stableKernel_eq_of_forall_iff hargs fun a ha b hb ↦ ?_
  have hac : a ≠ c := fun hac ↦ hcF (hac ▸ ha)
  -- `H` is the framework that reveals the attack `(a, b)` for stable semantics.
  obtain ⟨H, hHA, hHa, hH⟩ := exists_isStable_singleton_sup_iff
    (mem_insert_of_mem c ha) (mem_insert_of_mem c hb)
  -- Together with `C`, it also reveals this attack for stage semantics.
  have hreveal (K : AF U) (hK : K.args = F.args) :
      (K ⊔ (C ⊔ H)).IsStage {a} ↔ ¬K.Attacks a a ∧ (a = b ∨ K.Attacks a b) := by
    have hKC : (K ⊔ C).args = insert c F.args := by simp [C, hK]
    -- `C` adds no attacks from `a`.
    have hatt (d : U) : (K ⊔ C).Attacks a d ↔ K.Attacks a d :=
      sup_attacks.trans (or_iff_left fun h ↦ hac ((hC a d).1 h).1)
    -- `{c}` is conflict-free: `c` is not an argument of `K`, and does not attack itself in `C` or
    -- `H`.
    have hcc : ¬(K ⊔ C ⊔ H).Attacks c c := by
      rintro ((h | h) | h)
      · exact hcF (hK ▸ (K.att_subset h).1)
      · exact hcF ((hC c c).1 h).2
      · exact hac (hHa c c h).symm
    -- It is even stable, since `c` attacks all other arguments in `C`.
    have hc : (K ⊔ C ⊔ H).IsStable {c} := by
      refine ⟨⟨singleton_subset_iff.2 (Or.inl (Or.inr (mem_insert _ _))), ?_⟩, fun d hd hdc ↦ ?_⟩
      · rintro _ rfl _ rfl
        exact hcc
      · have hdA : d ∈ insert c F.args := hd.elim (fun h ↦ hKC ▸ h) fun h ↦ hHA ▸ h
        exact ⟨c, rfl, Or.inl (Or.inr ((hC c d).2 ⟨rfl, hdA.resolve_left hdc⟩))⟩
    -- So the stage extensions are the stable extensions, for which `H` reveals the attack.
    rw [← sup_assoc, isStage_iff_isStable ⟨_, hc⟩, hH _ hKC, hatt, hatt]
  -- Use strong equivalence for `C ⊔ H`.
  rw [← hreveal F rfl, ← hreveal G hargs.symm, ← Semantics.mem_stage, ← Semantics.mem_stage,
    h (C ⊔ H)]

end AF

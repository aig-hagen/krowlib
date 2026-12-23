/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Grounded

/-!
# Strongly admissible sets

A set of arguments is strongly admissible if it strongly defends each of its members: every attacker
of a member `a` is attacked by some other member that is itself strongly defended without using `a`.

## Main definitions

* `AF.StronglyDefends F S a`: every attacker of `a` is attacked by some `c ∈ S \ {a}` that is itself
  strongly defended by `S \ {a}`. Baroni, Giacomin (2007), Definition 13.
* `AF.IsStronglyAdmissible F S`: `S` is a set of arguments and strongly defends each of its members.
  Caminada (2014), Definition 8.

## Main results

* `AF.stronglyDefends_iff`: strong defense in the wording of Baroni, Giacomin (2007).
* `AF.isStronglyAdmissible_iff_exists_defends`: `S` is strongly admissible iff each `a ∈ S` is
  defended by a strongly admissible subset of `S \ {a}`. Caminada (2014), Theorem 1.
* `AF.isStronglyAdmissible_iff_isGrounded_restrict`: `S` is strongly admissible iff it is the
  grounded extension of `F ↓ S ∪ S⁻_F`. Caminada (2025), Definition 8.
* `AF.IsStronglyAdmissible.isAdmissible`: strongly admissible sets are admissible.
  Caminada (2014), Theorem 2.
* `AF.IsGrounded.isStronglyAdmissible`, `AF.IsStronglyAdmissible.subset_of_isGrounded`: the grounded
  extension is the greatest strongly admissible set. Baroni, Giacomin (2007), Propositions 49
  and 51.
* `AF.isStronglyAdmissible_sUnion`: unions of strongly admissible sets are strongly admissible.
  Caminada (2014), Lemma 1.

## Implementation notes

* Most papers consider finite AFs and define strong defense by recursion on the size of `S`. Here it
  is an inductive predicate: `S` strongly defends `a` only if this can be derived in a well-founded
  way. For infinite sets this excludes endless chains of defenders, and it agrees with the
  definition that Caminada (2025) gives for arbitrary AFs.
* The papers' proofs use induction on the size of `S` or the iterates `Γⁿ(∅)`, which do not work
  for infinite AFs. Here they are replaced by induction on strong defense and by fixed points
  of `Γ`.

## References

* P. Baroni, M. Giacomin, *On principle-based evaluation of extension-based argumentation
  semantics*, Artificial Intelligence 171 (2007).
* M. Caminada, *Strong Admissibility Revisited*, COMMA 2014.
* M. Caminada, P. Dunne, *Strong admissibility revisited: Theory and applications*,
  Argument & Computation 10 (2019).
* M. Caminada, *Strong Admissibility for Infinite Argumentation Frameworks*, ArgU 2025.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {S T E : Set U} {a : U}

/-! ### Definitions -/

/-- `S` strongly defends `a` in `F`: every attacker of `a` is attacked by some `c ∈ S \ {a}` that is
strongly defended by `S \ {a}`. Baroni, Giacomin (2007), Definition 13.

Deviation: the defenders `c` are collected in a set `T`, because Lean does not accept the wording of
the paper as an inductive definition. `AF.stronglyDefends_iff` is the wording of the paper. -/
inductive StronglyDefends : Set U → U → Prop
  /-- `S` strongly defends `a` if some `T ⊆ S \ {a}` defends `a` and each member of `T` is strongly
  defended by `S \ {a}`. -/
  | intro {S : Set U} {a : U} (T : Set U) (hT : T ⊆ S \ {a}) (hdef : F.Defends T a)
      (h : ∀ c ∈ T, StronglyDefends (S \ {a}) c) : StronglyDefends S a

/-- `S` is strongly admissible in `F`: a set of arguments of `F` that strongly defends each of its
members. Caminada (2014), Definition 8.

Deviation: the paper requires that each `a ∈ S` is defended by some strongly admissible subset of
`S \ {a}`. Lean does not accept this wording as an inductive definition, so the equivalent condition
of Caminada (2014), Theorem 1, is used. `AF.isStronglyAdmissible_iff_exists_defends` is the wording
of the paper. -/
structure IsStronglyAdmissible (S : Set U) : Prop where
  /-- `S` is a set of arguments of `F`. -/
  subset_args : S ⊆ F.args
  /-- `S` strongly defends each of its members. -/
  stronglyDefends : ∀ a ∈ S, F.StronglyDefends S a

variable {F}

/-! ### Strong defense -/

/-- `S` strongly defends `a` iff every attacker `b` of `a` is attacked by some `c ∈ S \ {a}` that is
strongly defended by `S \ {a}`. Baroni, Giacomin (2007), Definition 13. -/
theorem stronglyDefends_iff : F.StronglyDefends S a ↔
    ∀ b, F.Attacks b a → ∃ c ∈ S \ {a}, F.Attacks c b ∧ F.StronglyDefends (S \ {a}) c := by
  constructor
  · -- "⇒": an attacker `b` is attacked by some `c ∈ T`, and `T` has the required properties.
    rintro ⟨T, hT, hdef, h⟩ b hba
    obtain ⟨c, hc, hcb⟩ := hdef b hba
    exact ⟨c, hT hc, hcb, h c hc⟩
  · -- "⇐": let `T` consist of all members of `S \ {a}` that are strongly defended by `S \ {a}`.
    intro h
    refine ⟨{c ∈ S \ {a} | F.StronglyDefends (S \ {a}) c}, fun _ hc ↦ hc.1, fun b hba ↦ ?_,
      fun _ hc ↦ hc.2⟩
    -- `T` defends `a`: it contains the given attacker `c` of `b`.
    obtain ⟨c, hc, hcb, hsd⟩ := h b hba
    exact ⟨c, ⟨hc, hsd⟩, hcb⟩

/-- A larger set strongly defends more. Caminada, Dunne (2019), Lemma 1.

Deviation: the paper assumes `a ∈ S`, which is not needed. -/
theorem StronglyDefends.mono (h : F.StronglyDefends S a) (hST : S ⊆ T) :
    F.StronglyDefends T a := by
  induction h generalizing T with
  | @intro S a D hD hdef _ ih =>
    -- `S \ {a} ⊆ T \ {a}`, so the defenders `D` still work, by the induction hypothesis.
    have hsub : S \ {a} ⊆ T \ {a} := sdiff_subset_sdiff_left hST
    exact ⟨D, hD.trans hsub, hdef, fun c hc ↦ ih c hc hsub⟩

/-- Strong defense implies defense. Used to show that strongly admissible sets are admissible. -/
theorem StronglyDefends.defends (h : F.StronglyDefends S a) : F.Defends S a :=
  -- The defenders `T` of `a` are members of `S`.
  let ⟨_, hT, hdef, _⟩ := h
  hdef.mono (hT.trans sdiff_subset)

/-! ### Building strongly admissible sets -/

/-- The union of strongly admissible sets is strongly admissible. Caminada (2014), Lemma 1.

Deviation: the paper has two sets; here there may be any number, also infinitely many. -/
theorem isStronglyAdmissible_sUnion {C : Set (Set U)} (h : ∀ S ∈ C, F.IsStronglyAdmissible S) :
    F.IsStronglyAdmissible (⋃₀ C) := by
  refine ⟨sUnion_subset fun S hS ↦ (h S hS).subset_args, ?_⟩
  -- A member `a` of the union is strongly defended by some `S ∈ C`, hence by the larger union.
  rintro a ⟨S, hS, ha⟩
  exact ((h S hS).stronglyDefends a ha).mono (subset_sUnion_of_mem hS)

/-- Adding a defended argument to a strongly admissible set keeps it strongly admissible. This is
the counterpart of `AF.fundamental_lemma`, used for `AF.IsGrounded.isStronglyAdmissible`. -/
theorem IsStronglyAdmissible.union_singleton (h : F.IsStronglyAdmissible S) (ha : a ∈ F.args)
    (hdef : F.Defends S a) : F.IsStronglyAdmissible (S ∪ {a}) := by
  -- If `a ∈ S`, nothing is added.
  by_cases haS : a ∈ S
  · rwa [union_eq_self_of_subset_right (singleton_subset_iff.2 haS)]
  refine ⟨union_subset h.subset_args (singleton_subset_iff.2 ha), ?_⟩
  rintro c (hc | rfl)
  · -- Case `c ∈ S`: `S` strongly defends `c`, so the larger set does too.
    exact (h.stronglyDefends c hc).mono subset_union_left
  · -- Case `c = a`: `S` defends `a` and does not contain it, so `S` is the set of defenders.
    have hsub : S ⊆ (S ∪ {c}) \ {c} := fun d hd ↦ ⟨.inl hd, fun hdc ↦ haS (hdc ▸ hd)⟩
    exact ⟨S, hsub, hdef, fun d hd ↦ (h.stronglyDefends d hd).mono hsub⟩

/-- `S` is strongly admissible iff each `a ∈ S` is defended by some strongly admissible subset of
`S \ {a}`. Caminada (2014), Theorem 1. -/
theorem isStronglyAdmissible_iff_exists_defends : F.IsStronglyAdmissible S ↔
    S ⊆ F.args ∧ ∀ a ∈ S, ∃ T ⊆ S \ {a}, F.IsStronglyAdmissible T ∧ F.Defends T a := by
  constructor
  · -- "⇒": use induction on the strong defense of `a`, for any set `S` of arguments.
    intro hS
    refine ⟨hS.subset_args, fun a ha ↦ ?_⟩
    have hargs := hS.subset_args
    have hsd := hS.stronglyDefends a ha
    clear hS ha
    induction hsd with
    | @intro S a D hD hdef _ ih =>
      have hsub : S \ {a} ⊆ F.args := sdiff_subset.trans hargs
      -- By the induction hypothesis, each defender `c ∈ D` of `a` is defended by some strongly
      -- admissible set `W c ⊆ (S \ {a}) \ {c}`.
      choose! W hW hsa hWc using fun c hc ↦ ih c hc hsub
      -- Let `T` be the union of the sets `W c ∪ {c}`.
      refine ⟨⋃₀ ((fun c ↦ W c ∪ {c}) '' D), ?_, isStronglyAdmissible_sUnion ?_, fun b hba ↦ ?_⟩
      · -- `T ⊆ S \ {a}`: this holds for each `W c` and each `c ∈ D`.
        rintro x ⟨_, ⟨c, hc, rfl⟩, hx | rfl⟩
        · exact (hW c hc hx).1
        · exact hD hc
      · -- `T` is strongly admissible: each `W c ∪ {c}` is, since `W c` defends `c`.
        rintro _ ⟨c, hc, rfl⟩
        exact (hsa c hc).union_singleton (hsub (hD hc)) (hWc c hc)
      · -- `T` defends `a`: it contains all members of `D`.
        obtain ⟨c, hc, hcb⟩ := hdef b hba
        exact ⟨c, ⟨_, ⟨c, hc, rfl⟩, .inr rfl⟩, hcb⟩
  · -- "⇐": `T` strongly defends its members, so the larger set `S \ {a}` does too.
    rintro ⟨hS, h⟩
    refine ⟨hS, fun a ha ↦ ?_⟩
    obtain ⟨T, hT, hsa, hdef⟩ := h a ha
    exact ⟨T, hT, hdef, fun c hc ↦ (hsa.stronglyDefends c hc).mono hT⟩

/-! ### Relation to the grounded extension and to admissibility -/

/-- Strongly admissible sets are contained in the grounded extension. Baroni, Giacomin (2007),
Proposition 51. -/
theorem IsStronglyAdmissible.subset_of_isGrounded (h : F.IsStronglyAdmissible S)
    (hgr : F.IsGrounded E) : S ⊆ E := by
  -- Every argument that is strongly defended by some set is in `E`.
  have key : ∀ {S a}, F.StronglyDefends S a → a ∈ F.args → a ∈ E := by
    intro S a hsd
    induction hsd with
    | @intro S a T _ hdef _ ih =>
      intro ha
      -- `E` is a fixed point of `Γ`, so it is enough that `E` defends `a`.
      rw [show E = Γ_{F} E from hgr.1]
      refine ⟨ha, fun b hba ↦ ?_⟩
      -- An attacker `b` of `a` is attacked by some `c ∈ T`; `c ∈ E` by the induction hypothesis.
      obtain ⟨c, hc, hcb⟩ := hdef b hba
      exact ⟨c, ih c hc (F.att_subset hcb).1, hcb⟩
  exact fun a ha ↦ key (h.stronglyDefends a ha) (h.subset_args ha)

/-- The grounded extension is strongly admissible. Baroni, Giacomin (2007), Proposition 49. -/
theorem IsGrounded.isStronglyAdmissible (hgr : F.IsGrounded E) : F.IsStronglyAdmissible E := by
  -- Let `M` be the union of all strongly admissible sets. It is strongly admissible.
  let M : Set U := ⋃₀ {S | F.IsStronglyAdmissible S}
  have hM : F.IsStronglyAdmissible M := isStronglyAdmissible_sUnion fun _ hS ↦ hS
  -- `M` defends its members, and it contains every argument `a` it defends, since `M ∪ {a}` is
  -- strongly admissible.
  have hfix : M = Γ_{F} M := Subset.antisymm
    (fun a ha ↦ ⟨hM.subset_args ha, (hM.stronglyDefends a ha).defends⟩)
    (fun a ha ↦ ⟨M ∪ {a}, hM.union_singleton ha.1 ha.2, .inr rfl⟩)
  -- So `M` is a fixed point of `Γ` and contains `E`; it is also contained in `E`.
  have hEM : E = M := (hgr.2 hfix).antisymm (hM.subset_of_isGrounded hgr)
  exact hEM ▸ hM

/-- Strongly admissible sets are admissible, and in particular conflict-free. Caminada (2014),
Theorem 2. -/
theorem IsStronglyAdmissible.isAdmissible (h : F.IsStronglyAdmissible S) : F.IsAdmissible S := by
  -- `S` is contained in the grounded extension, which is conflict-free.
  obtain ⟨E, hgr⟩ := F.exists_isGrounded
  have hcf := hgr.isComplete.isAdmissible.isConflictFree.mono (h.subset_of_isGrounded hgr)
  -- `S` strongly defends its members, so it defends them.
  exact ⟨hcf, fun a ha ↦ (h.stronglyDefends a ha).defends⟩

/-! ### Characterization by the grounded extension of a restriction -/

/-- `S` is strongly admissible iff it is the grounded extension of the restriction of `F` to `S` and
the attackers of `S`. The right-hand side is Caminada (2025), Definition 8. -/
theorem isStronglyAdmissible_iff_isGrounded_restrict :
    F.IsStronglyAdmissible S ↔ (F ↓ S ∪ S⁻_F).IsGrounded S := by
  -- If defense by subsets of `S` carries over from `G` to `H` for members of `S`, then so does
  -- strong defense.
  have key : ∀ {G H : AF U}, (∀ T ⊆ S, ∀ a ∈ S, G.Defends T a → H.Defends T a) →
      ∀ {T a}, G.StronglyDefends T a → T ⊆ S → a ∈ S → H.StronglyDefends T a := by
    intro G H hGH T a h
    induction h with
    | @intro T a D hD hdef _ ih =>
      -- The same defenders `D` work in `H`, by the induction hypothesis.
      intro hT ha
      have hsub : T \ {a} ⊆ S := sdiff_subset.trans hT
      exact ⟨D, hD, hGH D (hD.trans hsub) a ha hdef, fun c hc ↦ ih c hc hsub (hsub (hD hc))⟩
  -- Defense carries over from `F` to the restriction: an attacker `c ∈ S` of an attacker is kept.
  have hto : ∀ T ⊆ S, ∀ a ∈ S, F.Defends T a → (F ↓ S ∪ S⁻_F).Defends T a :=
    fun T hT a _ hdef b hba ↦
      let ⟨c, hc, hcb⟩ := hdef b hba.1
      ⟨c, hc, hcb, .inl (hT hc), hba.2.1⟩
  -- Defense carries over from the restriction to `F`: the attackers of `a ∈ S` are kept.
  have hfrom : ∀ T ⊆ S, ∀ a ∈ S, (F ↓ S ∪ S⁻_F).Defends T a → F.Defends T a :=
    fun T _ a ha hdef b hba ↦
      let ⟨c, hc, hcb⟩ := hdef b ⟨hba, .inr ⟨a, ha, hba⟩, .inl ha⟩
      ⟨c, hc, hcb.1⟩
  constructor
  · -- "⇒": `S` is also strongly admissible in the restriction.
    intro h
    have h' : (F ↓ S ∪ S⁻_F).IsStronglyAdmissible S :=
      ⟨fun a ha ↦ ⟨h.subset_args ha, .inl ha⟩,
        fun a ha ↦ key hto (h.stronglyDefends a ha) subset_rfl ha⟩
    -- So `S` is contained in the grounded extension `E` of the restriction.
    obtain ⟨E, hgr⟩ := (F ↓ S ∪ S⁻_F).exists_isGrounded
    have hSE := h'.subset_of_isGrounded hgr
    have hcf := hgr.isComplete.isAdmissible.isConflictFree
    -- Conversely, let `a ∈ E`. Then `a` is in `S` or attacks some `s ∈ S`.
    have hES : E ⊆ S := by
      intro a ha
      rcases (hcf.subset_args ha).2 with haS | ⟨s, hs, has⟩
      · -- Case `a ∈ S`: nothing to show.
        exact haS
      · -- Case `a` attacks `s`: impossible, since both are in the conflict-free set `E`.
        exact (hcf.not_attacks a ha s (hSE hs) ⟨has, .inr ⟨s, hs, has⟩, .inl hs⟩).elim
    exact hES.antisymm hSE ▸ hgr
  · -- "⇐": the grounded extension of the restriction is strongly admissible there, hence in `F`.
    intro hgr
    have h' := hgr.isStronglyAdmissible
    exact ⟨fun a ha ↦ (h'.subset_args ha).1,
      fun a ha ↦ key hfrom (h'.stronglyDefends a ha) subset_rfl ha⟩

end AF

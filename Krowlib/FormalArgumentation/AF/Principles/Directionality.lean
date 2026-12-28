/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Classes.Finitary
public import Krowlib.FormalArgumentation.AF.Decidable
public import Krowlib.FormalArgumentation.AF.Semantics.Relations

/-!
# The directionality and non-interference principles

Directionality: a set of arguments that is not attacked from outside is not affected by the rest of
the framework. Non-interference requires this only for sets that are not connected to the rest at
all.

## Main definitions

* `AF.Semantics.Directionality σ`: for every unattacked set `S` of `F`, the extensions of `F ↓ S`
  are the sets `E ∩ S` for the extensions `E` of `F`. Baroni, Giacomin (2007), Definition 19.
* `AF.Semantics.WeakDirectionality σ`, `AF.Semantics.SemiDirectionality σ`: the two inclusions of
  directionality. van der Torre, Vesic (2018), Principles 16 and 17.
* `AF.Semantics.NonInterference σ`: the condition of directionality for isolated sets only.
  van der Torre, Vesic (2018), Principle 14.

## Main results

* `AF.Semantics.directionality_iff`: directionality is the conjunction of weak and
  semi-directionality. van der Torre, Vesic (2018), Observation 7.
* `AF.Semantics.Directionality.nonInterference`: directionality implies non-interference.
  van der Torre, Vesic (2018), Observation 6.
* `AF.IsAdmissible.inter_restrict`, `AF.IsAdmissible.of_restrict`: admissible sets of `F` and of
  `F ↓ S` for an unattacked set `S`. Baroni, Giacomin (2007), Lemma 56.
* Complete, grounded, preferred, ideal, admissible and strongly admissible semantics satisfy
  directionality. Baroni, Giacomin (2007), Table 1; for ideal semantics Proposition 58; for strongly
  admissible semantics Baumann, Brewka, Ulbricht (2022), Proposition 5.15.
* Stable semantics satisfies only weak directionality and naive semantics only semi-directionality;
  semi-stable, stage and eager semantics satisfy neither.
  van der Torre, Vesic (2018), Table 2, except for eager semantics.
* Naive semantics satisfies non-interference, and so do semi-stable, stage and eager semantics on
  finitary frameworks. Stable semantics does not. van der Torre, Vesic (2018), Table 2.

## Implementation notes

* `S⁻_F ⊆ S` says that `S` is unattacked, i.e. all attackers of `S` belong to `S`, and
  `S⁺_F ⊆ S` that `S` attacks no argument outside `S`. `S` is isolated if both hold.
* The papers consider finite frameworks. On infinite ones semi-stable, stage and eager semantics
  violate non-interference: if a part of the framework has no semi-stable extension, then neither
  has the whole framework. So these results are stated for a finitary framework `F` and a set `S`,
  since semi-stable and stage extensions of finitary frameworks always exist. The counterexamples
  are in `KrowlibTest.FormalArgumentation.AF.Principles.Directionality`.
* Baroni, Giacomin (2007) obtain directionality of complete, grounded and preferred semantics from
  their SCC-recursiveness. Here it is proved directly from their Lemma 56.

## References

* P. Baroni, M. Giacomin, *On principle-based evaluation of extension-based argumentation
  semantics*, Artificial Intelligence 171 (2007).
* L. van der Torre, S. Vesic, *The principle-based approach to abstract argumentation semantics*,
  in: Handbook of Formal Argumentation, College Publications (2018).
* R. Baumann, G. Brewka, M. Ulbricht, *Shedding new light on the foundations of abstract
  argumentation: Modularization and weak admissibility*, Artificial Intelligence 310 (2022).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} {F : AF U} {S E T : Set U} {a : U}

/-! ### Restriction to an unattacked set -/

/-- If `E` is conflict-free in `F`, then `E ∩ S` is conflict-free in `F ↓ S`. Used for the
restriction of all semantics based on conflict-free sets. -/
theorem IsConflictFree.inter_restrict (hcf : F.IsConflictFree E) :
    (F ↓ S).IsConflictFree (E ∩ S) :=
  -- The restriction has no new attacks.
  ⟨fun _ ha ↦ ⟨hcf.subset_args ha.1, ha.2⟩,
    fun a ha b hb hab ↦ hcf.not_attacks a ha.1 b hb.1 hab.1⟩

/-- If `E` is conflict-free in `F ↓ S`, then it is conflict-free in `F`. Used for
`AF.IsAdmissible.of_restrict` and for naive semantics. -/
theorem IsConflictFree.of_restrict (hcf : (F ↓ S).IsConflictFree E) : F.IsConflictFree E :=
  -- The restriction has all attacks of `F` between members of `S`.
  ⟨fun _ ha ↦ (hcf.subset_args ha).1, fun a ha b hb hab ↦
    hcf.not_attacks a ha b hb ⟨hab, (hcf.subset_args ha).2, (hcf.subset_args hb).2⟩⟩

/-- Let `S` be unattacked and `a ∈ S`. Then `E ∩ S` defends `a` in `F ↓ S` iff `E` defends `a` in
`F`. Used for `AF.IsAdmissible.inter_restrict` and `AF.IsAdmissible.of_restrict`. -/
theorem defends_restrict_iff (hS : S⁻_F ⊆ S) (ha : a ∈ S) :
    (F ↓ S).Defends (E ∩ S) a ↔ F.Defends E a := by
  constructor
  · -- "⇒": an attacker `b` of `a` is in `S`, so `E ∩ S` attacks it in the restriction.
    intro hdef b hba
    obtain ⟨c, hc, hcb⟩ := hdef b ⟨hba, hS ⟨a, ha, hba⟩, ha⟩
    exact ⟨c, hc.1, hcb.1⟩
  · -- "⇐": an attacker `c ∈ E` of the attacker `b ∈ S` of `a` is in `S` as well.
    intro hdef b hba
    obtain ⟨c, hc, hcb⟩ := hdef b hba.1
    have hcS : c ∈ S := hS ⟨b, hba.2.1, hcb⟩
    exact ⟨c, ⟨hc, hcS⟩, hcb, hcS, hba.2.1⟩

/-- If `S` is unattacked and `E` is admissible in `F`, then `E ∩ S` is admissible in `F ↓ S`.
Baroni, Giacomin (2007), Lemma 56, first part. -/
theorem IsAdmissible.inter_restrict (hS : S⁻_F ⊆ S) (hadm : F.IsAdmissible E) :
    (F ↓ S).IsAdmissible (E ∩ S) :=
  -- Conflict-freeness and defense both carry over to the restriction.
  ⟨hadm.isConflictFree.inter_restrict,
    fun a ha ↦ (defends_restrict_iff hS ha.2).2 (hadm.defends a ha.1)⟩

/-- If `S` is unattacked and `E` is admissible in `F ↓ S`, then `E` is admissible in `F`.
Baroni, Giacomin (2007), Lemma 56, second part. -/
theorem IsAdmissible.of_restrict (hS : S⁻_F ⊆ S) (hadm : (F ↓ S).IsAdmissible E) :
    F.IsAdmissible E := by
  -- `E` is a subset of `S`, so `E ∩ S = E`.
  have hES : E ⊆ S := fun _ ha ↦ (hadm.isConflictFree.subset_args ha).2
  refine ⟨hadm.isConflictFree.of_restrict, fun a ha ↦ (defends_restrict_iff hS (hES ha)).1 ?_⟩
  -- `E` defends its members in the restriction.
  rw [inter_eq_left.2 hES]
  exact hadm.defends a ha

/-- Let `S` be unattacked and `C` a nonempty family of conflict-free sets. If `E` is a maximal
admissible set of `F` contained in all members of `C`, then `E ∩ S` is a maximal admissible set of
`F ↓ S` contained in all sets `P ∩ S` with `P ∈ C`. Used for ideal semantics, with the preferred
extensions as `C`, and for eager semantics, with the semi-stable extensions as `C`.

This is the argument of Baroni, Giacomin (2007), Proposition 58. -/
theorem maximal_forall_subset_inter_restrict {C : Set (Set U)} (hS : S⁻_F ⊆ S) (hne : C.Nonempty)
    (hcf : ∀ P ∈ C, F.IsConflictFree P)
    (hE : Maximal (fun T ↦ F.IsAdmissible T ∧ ∀ P ∈ C, T ⊆ P) E) :
    Maximal (fun T ↦ (F ↓ S).IsAdmissible T ∧ ∀ P ∈ {P ∩ S | P ∈ C}, T ⊆ P) (E ∩ S) := by
  refine ⟨⟨hE.prop.1.inter_restrict hS, ?_⟩, ?_⟩
  · -- `E ⊆ P` implies `E ∩ S ⊆ P ∩ S`.
    rintro _ ⟨P, hP, rfl⟩
    exact inter_subset_inter_left S (hE.prop.2 P hP)
  · -- Let `T` be admissible in the restriction and contained in all `P ∩ S`. Then `T` is admissible
    -- in `F` and contained in all `P`, and so is `E ∪ T`. By maximality `T ⊆ E`.
    rintro T ⟨hT, hTC⟩ -
    have hTP : ∀ P ∈ C, T ⊆ P := fun P hP ↦ (hTC _ ⟨P, hP, rfl⟩).trans inter_subset_left
    have hunion := isAdmissible_union_of_forall_subset hne hcf hE.prop ⟨hT.of_restrict hS, hTP⟩
    exact subset_inter (subset_union_right.trans (hE.le_of_ge hunion subset_union_left))
      fun _ ha ↦ (hT.isConflictFree.subset_args ha).2

/-! ### Restriction to an isolated set -/

/-- Let `S` be isolated. If `T` is conflict-free in `F ↓ S` and `E` is conflict-free in `F`, then
`T ∪ E \ S` is conflict-free in `F`. Used for the non-interference of naive and stage semantics. -/
theorem IsConflictFree.union_sdiff (hS : S⁻_F ⊆ S) (hS' : S⁺_F ⊆ S)
    (hT : (F ↓ S).IsConflictFree T) (hE : F.IsConflictFree E) : F.IsConflictFree (T ∪ E \ S) := by
  have hTS : T ⊆ S := fun _ ha ↦ (hT.subset_args ha).2
  refine ⟨union_subset hT.of_restrict.subset_args (sdiff_subset.trans hE.subset_args), ?_⟩
  rintro a (ha | ha) b (hb | hb) hab
  · -- Case `a, b ∈ T`: `T` is conflict-free.
    exact hT.of_restrict.not_attacks a ha b hb hab
  · -- Case `a ∈ T`, `b ∈ E \ S`: `S` does not attack arguments outside `S`.
    exact hb.2 (hS' ⟨a, hTS ha, hab⟩)
  · -- Case `a ∈ E \ S`, `b ∈ T`: `S` is not attacked from outside.
    exact ha.2 (hS ⟨b, hTS hb, hab⟩)
  · -- Case `a, b ∈ E \ S`: `E` is conflict-free.
    exact hE.not_attacks a ha.1 b hb.1 hab

/-- Let `S` be isolated. If `T` is admissible in `F ↓ S` and `E` is admissible in `F`, then
`T ∪ E \ S` is admissible in `F`. Used for the non-interference of semi-stable semantics. -/
theorem IsAdmissible.union_sdiff (hS : S⁻_F ⊆ S) (hS' : S⁺_F ⊆ S)
    (hT : (F ↓ S).IsAdmissible T) (hE : F.IsAdmissible E) : F.IsAdmissible (T ∪ E \ S) := by
  refine ⟨hT.isConflictFree.union_sdiff hS hS' hE.isConflictFree, ?_⟩
  rintro a (ha | ha)
  · -- Case `a ∈ T`: `T` defends `a`.
    exact ((hT.of_restrict hS).defends a ha).mono subset_union_left
  · -- Case `a ∈ E \ S`: the defender `c ∈ E` against `b` is not in `S`, since otherwise `b` and `a`
    -- would be in `S` too.
    intro b hba
    obtain ⟨c, hc, hcb⟩ := hE.defends a ha.1 b hba
    exact ⟨c, .inr ⟨hc, fun hcS ↦ ha.2 (hS' ⟨b, hS' ⟨c, hcS, hcb⟩, hba⟩)⟩, hcb⟩

/-- Let `S` be isolated and `P` a property of sets of arguments that carries over from `F` to
`F ↓ S` and back. If `F` has some set with property `P` and maximal range, then the sets with
property `P` and maximal range in `F ↓ S` are the sets `E ∩ S` for those `E` of `F`. Used for the
non-interference of semi-stable semantics, with admissibility as `P`, and of stage semantics, with
conflict-freeness as `P`. -/
theorem maximalFor_range_restrict_iff {P : AF U → Set U → Prop} (hS : S⁻_F ⊆ S) (hS' : S⁺_F ⊆ S)
    (hargs : ∀ {T}, P (F ↓ S) T → T ⊆ S) (hinter : ∀ {E}, P F E → P (F ↓ S) (E ∩ S))
    (hunion : ∀ {T E}, P (F ↓ S) T → P F E → P F (T ∪ E \ S))
    (hex : ∃ E, MaximalFor (P F) F.range E) :
    MaximalFor (P (F ↓ S)) (F ↓ S).range T ↔ ∃ E, MaximalFor (P F) F.range E ∧ E ∩ S = T := by
  -- The range of `E ∩ S` in the restriction is the part of the range of `E` in `S`.
  have hrange : ∀ E, (E ∩ S)⊕_(F ↓ S) = E⊕_F ∩ S := by
    intro E
    ext a
    constructor
    · rintro (ha | ⟨b, hb, hba⟩)
      · -- Case `a ∈ E ∩ S`.
        exact ⟨.inl ha.1, ha.2⟩
      · -- Case `a` is attacked by some `b ∈ E ∩ S`.
        exact ⟨.inr ⟨b, hb.1, hba.1⟩, hba.2.2⟩
    · rintro ⟨ha | ⟨b, hb, hba⟩, haS⟩
      · -- Case `a ∈ E`.
        exact .inl ⟨ha, haS⟩
      · -- Case `a` is attacked by some `b ∈ E`: then `b ∈ S`, since `S` is unattacked.
        have hbS : b ∈ S := hS ⟨a, haS, hba⟩
        exact .inr ⟨b, ⟨hb, hbS⟩, hba, hbS, haS⟩
  -- Outside `S` the range of a set depends only on its members outside `S`.
  have hout : ∀ {E E' : Set U}, E \ S ⊆ E' → ∀ a ∈ E⊕_F, a ∉ S → a ∈ E'⊕_F := by
    rintro E E' hEE' a (ha | ⟨b, hb, hba⟩) haS
    · -- Case `a ∈ E`.
      exact .inl (hEE' ⟨ha, haS⟩)
    · -- Case `a` is attacked by some `b ∈ E`: then `b ∉ S`, since `S` attacks nothing outside.
      exact .inr ⟨b, hEE' ⟨hb, fun hbS ↦ haS (hS' ⟨b, hbS, hba⟩)⟩, hba⟩
  -- `T ∪ E \ S` meets `S` exactly in `T`.
  have hinter_union : ∀ {T E : Set U}, T ⊆ S → (T ∪ E \ S) ∩ S = T := by
    intro T E hTS
    rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.2 hTS]
  constructor
  · -- "⇒": let `E` have maximal range in `F`. We show that `T ∪ E \ S` has maximal range in `F`.
    intro hT
    obtain ⟨E, hE⟩ := hex
    have hTS := hargs hT.prop
    refine ⟨T ∪ E \ S, ⟨hunion hT.prop hE.prop, fun G hG hle a ha ↦ ?_⟩, hinter_union hTS⟩
    -- Let `G` have a larger range, and let `a` be in the range of `G`.
    by_cases haS : a ∈ S
    · -- Case `a ∈ S`: the range of `G ∩ S` contains that of `T`, so it is not larger.
      have hle' : T⊕_(F ↓ S) ⊆ (G ∩ S)⊕_(F ↓ S) := by
        rw [hrange, ← hinter_union (E := E) hTS, hrange]
        exact inter_subset_inter_left S hle
      have haT : a ∈ T⊕_(F ↓ S) := hT.2 (hinter hG) hle' (by rw [hrange]; exact ⟨ha, haS⟩)
      -- The range of `T` in the restriction is contained in that of `T ∪ E \ S`.
      rw [← hinter_union (E := E) hTS, hrange] at haT
      exact haT.1
    · -- Case `a ∉ S`: the range of `(E ∩ S) ∪ G \ S` contains that of `E`, so it is not larger.
      have hsub : E⊕_F ⊆ ((E ∩ S) ∪ G \ S)⊕_F := by
        intro b hb
        by_cases hbS : b ∈ S
        · -- Inside `S` the two ranges agree.
          have h : b ∈ ((E ∩ S ∪ G \ S) ∩ S)⊕_(F ↓ S) := by
            rw [hinter_union inter_subset_right, hrange]
            exact ⟨hb, hbS⟩
          rw [hrange] at h
          exact h.1
        · -- Outside `S`, the range of `E` is contained in that of `T ∪ E \ S`, hence of `G`.
          exact hout subset_union_right b (hle (hout subset_union_right b hb hbS)) hbS
      -- So `a` is in the range of `E`, and hence in that of `T ∪ E \ S`.
      have haE : a ∈ E⊕_F :=
        hE.2 (hunion (hinter hE.prop) hG) hsub (hout subset_union_right a ha haS)
      exact hout subset_union_right a haE haS
  · -- "⇐": let `T` be a set of the restriction with a larger range than `E ∩ S`.
    rintro ⟨E, hE, rfl⟩
    refine ⟨hinter hE.prop, fun T hT hle ↦ ?_⟩
    -- Then the range of `T ∪ E \ S` contains that of `E`, so it is not larger.
    have hsub : E⊕_F ⊆ (T ∪ E \ S)⊕_F := by
      intro b hb
      by_cases hbS : b ∈ S
      · -- Inside `S` this holds by assumption on `T`.
        have h := hle (show b ∈ (E ∩ S)⊕_(F ↓ S) by rw [hrange]; exact ⟨hb, hbS⟩)
        rw [← hinter_union (E := E) (hargs hT), hrange] at h
        exact h.1
      · -- Outside `S` the two ranges agree.
        exact hout subset_union_right b hb hbS
    -- Restricting to `S` gives the claim.
    change T⊕_(F ↓ S) ⊆ (E ∩ S)⊕_(F ↓ S)
    rw [hrange, ← hinter_union (E := E) (hargs hT), hrange]
    exact inter_subset_inter_left S (hE.2 (hunion hT hE.prop) hsub)

namespace Semantics

variable (σ : Semantics U)

/-! ### Definitions -/

/-- `σ` satisfies the directionality principle: for every unattacked set `S` of arguments, the
extensions of the restriction `F ↓ S` are the sets `E ∩ S` for the extensions `E` of `F`.
Baroni, Giacomin (2007), Definition 19. -/
def Directionality : Prop :=
  ∀ F, ∀ S ⊆ F.args, S⁻_F ⊆ S → σ (F ↓ S) = {E ∩ S | E ∈ σ F}

/-- `σ` satisfies the weak directionality principle: for every unattacked set `S` of arguments and
every extension `E` of `F`, `E ∩ S` is an extension of `F ↓ S`.
van der Torre, Vesic (2018), Principle 16. -/
def WeakDirectionality : Prop :=
  ∀ F, ∀ S ⊆ F.args, S⁻_F ⊆ S → {E ∩ S | E ∈ σ F} ⊆ σ (F ↓ S)

/-- `σ` satisfies the semi-directionality principle: for every unattacked set `S` of arguments,
every extension of `F ↓ S` is `E ∩ S` for some extension `E` of `F`.
van der Torre, Vesic (2018), Principle 17. -/
def SemiDirectionality : Prop :=
  ∀ F, ∀ S ⊆ F.args, S⁻_F ⊆ S → σ (F ↓ S) ⊆ {E ∩ S | E ∈ σ F}

/-- `σ` satisfies the non-interference principle: for every isolated set `S` of arguments, i.e.
without attacks between `S` and the other arguments, the extensions of `F ↓ S` are the sets `E ∩ S`
for the extensions `E` of `F`. van der Torre, Vesic (2018), Principle 14. -/
def NonInterference : Prop :=
  ∀ F, ∀ S ⊆ F.args, S⁻_F ⊆ S → S⁺_F ⊆ S → σ (F ↓ S) = {E ∩ S | E ∈ σ F}

variable {σ}

/-! ### Relations between the principles -/

/-- Directionality is the conjunction of weak directionality and semi-directionality.
van der Torre, Vesic (2018), Observation 7. -/
theorem directionality_iff :
    σ.Directionality ↔ σ.WeakDirectionality ∧ σ.SemiDirectionality :=
  -- The two principles are the two inclusions of the equality.
  ⟨fun h ↦ ⟨fun F S hS hin ↦ (h F S hS hin).superset, fun F S hS hin ↦ (h F S hS hin).subset⟩,
    fun ⟨hw, hs⟩ F S hS hin ↦ (hs F S hS hin).antisymm (hw F S hS hin)⟩

/-- Directionality implies non-interference.
van der Torre, Vesic (2018), Observation 6, first part. -/
theorem Directionality.nonInterference (h : σ.Directionality) : σ.NonInterference :=
  -- Isolated sets are unattacked.
  fun F S hS hin _ ↦ h F S hS hin

/-- If every framework has exactly one `σ`-extension, then weak directionality implies
directionality. Used for grounded and ideal semantics. -/
theorem WeakDirectionality.directionality_of_unique (h : σ.WeakDirectionality)
    (hex : ∀ F, (σ F).Nonempty) (huniq : ∀ F, (σ F).Subsingleton) : σ.Directionality := by
  refine directionality_iff.2 ⟨h, fun F S hS hin T hT ↦ ?_⟩
  -- For the extension `E` of `F`, both `E ∩ S` and `T` are the extension of the restriction.
  obtain ⟨E, hE⟩ := hex F
  exact ⟨E, hE, huniq _ (h F S hS hin ⟨E, hE, rfl⟩) hT⟩

/-! ### Semantics satisfying directionality -/

/-- Admissible semantics satisfies directionality. This is Baroni, Giacomin (2007), Lemma 56, as a
statement about the principle. -/
theorem admissible_directionality : (admissible : Semantics U).Directionality := by
  refine directionality_iff.2 ⟨?_, fun F S _ hin E hE ↦ ⟨E, hE.of_restrict hin, ?_⟩⟩
  · -- Weak directionality is the first part of the lemma.
    rintro F S _ hin _ ⟨E, hE, rfl⟩
    exact hE.inter_restrict hin
  · -- Semi-directionality is the second part, since `E ∩ S = E`.
    exact inter_eq_left.2 fun _ ha ↦ (hE.isConflictFree.subset_args ha).2

/-- Strongly admissible semantics satisfies directionality. Baumann, Brewka, Ulbricht (2022),
Proposition 5.15.

Note: Baumann, Brewka and Ulbricht build up a strongly admissible set from finitely many sets
, which need not be possible in infinite frameworks. Here the proof is by
induction on strong defense. -/
theorem stronglyAdmissible_directionality :
    (stronglyAdmissible : Semantics U).Directionality := by
  refine directionality_iff.2 ⟨?_, fun F S _ hin E hE ↦ ⟨E, ?_, ?_⟩⟩
  · -- Weak directionality: strong defense of members of `S` carries over to the restriction.
    have key : ∀ {F : AF U} {S T : Set U} {a : U}, S⁻_F ⊆ S → F.StronglyDefends T a → a ∈ S →
        (F ↓ S).StronglyDefends (T ∩ S) a := by
      intro F S T a hin h
      induction h with
      | @intro T a D hD hdef _ ih =>
        -- The defenders in `S` are enough, by the induction hypothesis.
        intro ha
        have hsub : (T ∩ S) \ {a} = (T \ {a}) ∩ S := inter_sdiff_right_comm
        refine ⟨D ∩ S, ?_, (defends_restrict_iff hin ha).2 hdef, fun c hc ↦ ?_⟩
        · rw [hsub]
          exact inter_subset_inter_left S hD
        · rw [hsub]
          exact ih c hc.1 hc.2
    rintro F S _ hin _ ⟨E, hE, rfl⟩
    exact ⟨fun a ha ↦ ⟨hE.subset_args ha.1, ha.2⟩,
      fun a ha ↦ key hin (hE.stronglyDefends a ha.1) ha.2⟩
  · -- Semi-directionality: strong defense in the restriction carries over to `F`.
    have key : ∀ {T a}, (F ↓ S).StronglyDefends T a → a ∈ S → T ⊆ S → F.StronglyDefends T a := by
      intro T a h
      induction h with
      | @intro T a D hD hdef _ ih =>
        -- The same defenders work in `F`, by the induction hypothesis.
        intro ha hT
        have hDS : D ⊆ S := hD.trans (sdiff_subset.trans hT)
        refine ⟨D, hD, (defends_restrict_iff hin ha).1 ?_,
          fun c hc ↦ ih c hc (hDS hc) (sdiff_subset.trans hT)⟩
        rwa [inter_eq_left.2 hDS]
    exact ⟨fun a ha ↦ (hE.subset_args ha).1, fun a ha ↦
      key (hE.stronglyDefends a ha) (hE.subset_args ha).2 fun _ hb ↦ (hE.subset_args hb).2⟩
  · -- `E` is a subset of `S`.
    exact inter_eq_left.2 fun _ ha ↦ (hE.subset_args ha).2

/-- Complete semantics satisfies directionality. Baroni, Giacomin (2007), Table 1. -/
theorem complete_directionality : (complete : Semantics U).Directionality := by
  refine directionality_iff.2 ⟨?_, fun F S _ hin E hE ↦ ?_⟩
  · -- Weak directionality: if `E ∩ S` defends `a ∈ S` in the restriction, then `E` defends `a`.
    rintro F S _ hin _ ⟨E, hE, rfl⟩
    exact ⟨hE.isAdmissible.inter_restrict hin, fun a ha hdef ↦
      ⟨hE.mem_of_defends a ha.1 ((defends_restrict_iff hin ha.2).1 hdef), ha.2⟩⟩
  · -- Semi-directionality: by Zorn's lemma there is a maximal admissible set `G ⊇ E` of `F` with
    -- `G ∩ S ⊆ E`, since both conditions are preserved by the union of a chain.
    have hES : E ⊆ S := fun _ ha ↦ (hE.isAdmissible.isConflictFree.subset_args ha).2
    obtain ⟨G, hEG, hG⟩ := zorn_subset_nonempty {T | F.IsAdmissible T ∧ T ∩ S ⊆ E}
      (fun C hC hchain _ ↦ ⟨⋃₀ C, ⟨isAdmissible_sUnion hchain.directedOn fun T hT ↦ (hC hT).1,
        fun _ ⟨⟨T, hT, haT⟩, haS⟩ ↦ (hC hT).2 ⟨haT, haS⟩⟩, fun _ ↦ subset_sUnion_of_mem⟩)
      E ⟨hE.isAdmissible.of_restrict hin, inter_subset_left⟩
    have hGS : G ∩ S = E := hG.prop.2.antisymm (subset_inter hEG hES)
    -- It remains to show that `G` contains each argument `a` it defends.
    refine ⟨G, ⟨hG.prop.1, fun a ha hdef ↦ ?_⟩, hGS⟩
    -- By maximality it is enough that `G ∪ {a}`, which is admissible, meets `S` only in `E`.
    refine hG.le_of_ge ⟨(fundamental_lemma hG.prop.1 ha hdef hdef).1, ?_⟩ subset_union_left
      (.inr rfl)
    rintro b ⟨hb | rfl, hbS⟩
    · -- Case `b ∈ G`: holds by the choice of `G`.
      exact hG.prop.2 ⟨hb, hbS⟩
    · -- Case `b = a ∈ S`: `E = G ∩ S` defends `a` in the restriction, and `E` is complete there.
      exact hE.mem_of_defends b ⟨ha, hbS⟩ (hGS ▸ (defends_restrict_iff hin hbS).2 hdef)

/-- Grounded semantics satisfies directionality. Baroni, Giacomin (2007), Table 1. -/
theorem grounded_directionality : (grounded : Semantics U).Directionality := by
  refine WeakDirectionality.directionality_of_unique ?_ exists_isGrounded
    fun _ _ h₁ _ h₂ ↦ h₁.unique h₂
  -- Let `G` be the grounded extension of the restriction. We show `E ∩ S = G`.
  rintro F S hS hin _ ⟨E, hE, rfl⟩
  obtain ⟨G, hG⟩ := (F ↓ S).exists_isGrounded
  -- "⊇": `E ∩ S` is complete in the restriction.
  have hGE : G ⊆ E ∩ S := hG.subset_of_isComplete
    ((complete_directionality F S hS hin).superset ⟨E, hE.isComplete, rfl⟩)
  -- "⊆": `G = G' ∩ S` for a complete extension `G'` of `F`, and `E ⊆ G'`.
  obtain ⟨G', hG', hG'S⟩ := (complete_directionality F S hS hin).subset hG.isComplete
  have hEG : E ∩ S ⊆ G := hG'S ▸ inter_subset_inter_left S (hE.subset_of_isComplete hG')
  change (F ↓ S).IsGrounded (E ∩ S)
  rwa [hEG.antisymm hGE]

/-- Preferred semantics satisfies directionality. Baroni, Giacomin (2007), Table 1. -/
theorem preferred_directionality : (preferred : Semantics U).Directionality := by
  refine directionality_iff.2 ⟨?_, fun F S _ hin E hE ↦ ?_⟩
  · -- Weak directionality: let `T ⊇ E ∩ S` be admissible in the restriction. We show that `E ∪ T`
    -- is admissible in `F`.
    rintro F S _ hin _ ⟨E, hE, rfl⟩
    refine ⟨hE.isAdmissible.inter_restrict hin, fun T hT hET ↦ ?_⟩
    have hadm := hE.isAdmissible
    have hT' := hT.of_restrict hin
    have hTS : T ⊆ S := fun _ ha ↦ (hT.isConflictFree.subset_args ha).2
    -- `E` does not attack `T`: an attacker of `T` is in `S`, hence in `E ∩ S ⊆ T`.
    have hnot : ∀ a ∈ E, ∀ b ∈ T, ¬F.Attacks a b := fun a ha b hb hab ↦
      hT'.isConflictFree.not_attacks a (hET ⟨ha, hin ⟨b, hTS hb, hab⟩⟩) b hb hab
    have hunion : F.IsAdmissible (E ∪ T) := by
      refine ⟨⟨union_subset hadm.isConflictFree.subset_args hT'.isConflictFree.subset_args, ?_⟩, ?_⟩
      · rintro a (ha | ha) b (hb | hb) hab
        · -- Case `a, b ∈ E`: `E` is conflict-free.
          exact hadm.isConflictFree.not_attacks a ha b hb hab
        · -- Case `a ∈ E`, `b ∈ T`: `E` does not attack `T`.
          exact hnot a ha b hb hab
        · -- Case `a ∈ T`, `b ∈ E`: `E` would counterattack `a ∈ T`.
          obtain ⟨c, hc, hca⟩ := hadm.defends b hb a hab
          exact hnot c hc a ha hca
        · -- Case `a, b ∈ T`: `T` is conflict-free.
          exact hT'.isConflictFree.not_attacks a ha b hb hab
      · rintro a (ha | ha)
        · -- Case `a ∈ E`: `E` defends `a`.
          exact (hadm.defends a ha).mono subset_union_left
        · -- Case `a ∈ T`: `T` defends `a`.
          exact (hT'.defends a ha).mono subset_union_right
    -- So `T ⊆ E` by maximality of `E`.
    exact subset_inter (subset_union_right.trans (hE.le_of_ge hunion subset_union_left)) hTS
  · -- Semi-directionality: `E` is admissible in `F`, so it is contained in a preferred extension
    -- `P`. Then `P ∩ S` is admissible in the restriction, and `P ∩ S = E` by maximality.
    obtain ⟨P, hEP, hP⟩ := (hE.isAdmissible.of_restrict hin).exists_isPreferred_superset
    have hEPS : E ⊆ P ∩ S :=
      subset_inter hEP fun _ ha ↦ (hE.isAdmissible.isConflictFree.subset_args ha).2
    exact ⟨P, hP, (hE.le_of_ge (hP.isAdmissible.inter_restrict hin) hEPS).antisymm hEPS⟩

/-- Ideal semantics satisfies directionality. Baroni, Giacomin (2007), Proposition 58. -/
theorem ideal_directionality : (ideal : Semantics U).Directionality := by
  refine WeakDirectionality.directionality_of_unique ?_ exists_isIdeal
    fun _ _ h₁ _ h₂ ↦ h₁.unique h₂
  rintro F S hS hin _ ⟨E, hE, rfl⟩
  -- The preferred extensions of the restriction are the sets `P ∩ S` for those of `F`.
  have h := maximal_forall_subset_inter_restrict (C := preferred F) hin F.exists_isPreferred
    (fun _ hP ↦ hP.isAdmissible.isConflictFree) hE
  rwa [← preferred_directionality F S hS hin] at h

/-! ### Stable semantics -/

/-- Stable semantics satisfies weak directionality. van der Torre, Vesic (2018), Table 2. -/
theorem stable_weakDirectionality : (stable : Semantics U).WeakDirectionality := by
  rintro F S _ hin _ ⟨E, hE, rfl⟩
  refine ⟨hE.isConflictFree.inter_restrict, fun a ha haE ↦ ?_⟩
  -- An argument `a ∈ S` outside `E` is attacked by some `b ∈ E`, and `b ∈ S` as `S` is unattacked.
  obtain ⟨b, hb, hba⟩ := hE.mem_attacked a ha.1 fun h ↦ haE ⟨h, ha.2⟩
  have hbS : b ∈ S := hin ⟨a, ha.2, hba⟩
  exact ⟨b, ⟨hb, hbS⟩, hba, hbS, ha.2⟩

/-- Stable semantics does not satisfy non-interference. van der Torre, Vesic (2018), Table 2. -/
theorem stable_not_nonInterference : ¬(stable : Semantics (Fin 2)).NonInterference := by
  intro h
  -- An unattacked argument `0` and a self-attacking argument `1`.
  let F : AF (Fin 2) := AF({0, 1}, {(1, 1)})
  -- `{0}` is isolated and a stable extension of the restriction to `{0}`, but the whole framework
  -- has no stable extension.
  have hst : (F ↓ {0}).IsStable {0} := by decide
  have hnone : ¬∃ E, F.IsStable E := by decide
  -- Non-interference yields a stable extension of the whole framework.
  have heq := h F {0} (by decide) (by decide) (by decide)
  obtain ⟨E, hE, -⟩ := heq.subset hst
  exact hnone ⟨E, hE⟩

/-- Stable semantics does not satisfy directionality, since it does not satisfy non-interference.
Baroni, Giacomin (2007), Table 1. -/
theorem stable_not_directionality : ¬(stable : Semantics (Fin 2)).Directionality :=
  fun h ↦ stable_not_nonInterference h.nonInterference

/-- Stable semantics does not satisfy semi-directionality, since it satisfies weak directionality,
but not directionality. van der Torre, Vesic (2018), Table 2. -/
theorem stable_not_semiDirectionality : ¬(stable : Semantics (Fin 2)).SemiDirectionality :=
  fun h ↦ stable_not_directionality (directionality_iff.2 ⟨stable_weakDirectionality, h⟩)

/-! ### Naive semantics -/

/-- Naive semantics satisfies semi-directionality. van der Torre, Vesic (2018), Table 2. -/
theorem naive_semiDirectionality : (naive : Semantics U).SemiDirectionality := by
  intro F S _ _ E hE
  -- `E` is conflict-free in `F`, so it is contained in a naive extension `N`. Then `N ∩ S` is
  -- conflict-free in the restriction, and `N ∩ S = E` by maximality.
  obtain ⟨N, hEN, hN⟩ := hE.isConflictFree.of_restrict.exists_isNaive_superset
  have hENS : E ⊆ N ∩ S := subset_inter hEN fun _ ha ↦ (hE.isConflictFree.subset_args ha).2
  exact ⟨N, hN, (hE.le_of_ge hN.isConflictFree.inter_restrict hENS).antisymm hENS⟩

/-- Naive semantics does not satisfy weak directionality. van der Torre, Vesic (2018), Table 2 and
Figure 7. -/
theorem naive_not_weakDirectionality : ¬(naive : Semantics (Fin 3)).WeakDirectionality := by
  intro h
  -- An argument `0` without attacks and the attack `1 → 2`.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(1, 2)})
  -- `{0, 2}` is a naive extension, but `{0}` is not a naive extension of the restriction to the
  -- unattacked set `{0, 1}`.
  have hna : F.IsNaive {0, 2} := by decide
  have hnot : ¬(F ↓ {0, 1}).IsNaive ({0, 2} ∩ {0, 1}) := by decide
  -- Weak directionality contradicts `hnot`.
  exact hnot (h F {0, 1} (by decide) (by decide) ⟨{0, 2}, hna, rfl⟩)

/-- Naive semantics does not satisfy directionality, since it does not satisfy weak directionality.
van der Torre, Vesic (2018), Table 2. -/
theorem naive_not_directionality : ¬(naive : Semantics (Fin 3)).Directionality :=
  fun h ↦ naive_not_weakDirectionality (directionality_iff.1 h).1

/-- Naive semantics satisfies non-interference. van der Torre, Vesic (2018), Table 2. -/
theorem naive_nonInterference : (naive : Semantics U).NonInterference := by
  intro F S hS hin hout
  -- "⊆" is semi-directionality.
  refine (naive_semiDirectionality F S hS hin).antisymm ?_
  -- "⊇": let `T ⊇ E ∩ S` be conflict-free in the restriction. Then `T ∪ E \ S ⊇ E` is
  -- conflict-free in `F`, so `T ⊆ E` by maximality.
  rintro _ ⟨E, hE, rfl⟩
  refine ⟨hE.isConflictFree.inter_restrict, fun T hT hET ↦ ?_⟩
  have hcf := hT.union_sdiff hin hout hE.isConflictFree
  have hsub : E ⊆ T ∪ E \ S := fun a ha ↦
    (em (a ∈ S)).elim (fun haS ↦ .inl (hET ⟨ha, haS⟩)) fun haS ↦ .inr ⟨ha, haS⟩
  exact subset_inter (subset_union_left.trans (hE.le_of_ge hcf hsub))
    fun _ ha ↦ (hT.subset_args ha).2

/-! ### Semi-stable and stage semantics -/

/-- Semi-stable semantics does not satisfy weak directionality. van der Torre, Vesic (2018), Table 2
and Figure 8.

The caption of Figure 8 says `{b}` instead of `{d}`. -/
theorem semiStable_not_weakDirectionality :
    ¬(semiStable : Semantics (Fin 6)).WeakDirectionality := by
  intro h
  -- `3 ⇄ 4`, where `3` attacks `0`, and `4` attacks `1` and `5`; `1` attacks `2`; `2` and `5`
  -- attack themselves. Figure 8 calls the arguments `a, …, f`.
  let F : AF (Fin 6) :=
    AF({0, 1, 2, 3, 4, 5}, {(3, 0), (4, 1), (1, 2), (2, 2), (3, 4), (4, 3), (4, 5), (5, 5)})
  -- `{1, 3}` is a semi-stable extension, but `{3}` is not a semi-stable extension of the
  -- restriction to the unattacked set `{3, 4, 5}`.
  have hss : F.IsSemiStable {1, 3} := by decide +kernel
  have hnot : ¬(F ↓ {3, 4, 5}).IsSemiStable ({1, 3} ∩ {3, 4, 5}) := by decide +kernel
  -- Weak directionality contradicts `hnot`.
  exact hnot (h F {3, 4, 5} (by decide) (by decide) ⟨{1, 3}, hss, rfl⟩)

/-- Semi-stable semantics does not satisfy semi-directionality. van der Torre, Vesic (2018), Table 2
and Figure 9. -/
theorem semiStable_not_semiDirectionality :
    ¬(semiStable : Semantics (Fin 3)).SemiDirectionality := by
  intro h
  -- `0 ⇄ 1 → 2`, where `2` attacks itself.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 0), (1, 2), (2, 2)})
  -- `{0}` is a semi-stable extension of the restriction to the unattacked set `{0, 1}`, but no
  -- semi-stable extension `E` of the whole framework satisfies `E ∩ {0, 1} = {0}`.
  have hss : (F ↓ {0, 1}).IsSemiStable {0} := by decide
  have hnone : ¬∃ E, F.IsSemiStable E ∧ E ∩ {0, 1} = {0} := by decide
  -- Semi-directionality contradicts `hnone`.
  exact hnone (h F {0, 1} (by decide) (by decide) hss)

/-- Semi-stable semantics does not satisfy directionality, since it does not satisfy
semi-directionality. Baroni, Giacomin (2007), Table 1. -/
theorem semiStable_not_directionality : ¬(semiStable : Semantics (Fin 3)).Directionality :=
  fun h ↦ semiStable_not_semiDirectionality (directionality_iff.1 h).2

/-- Stage semantics does not satisfy weak directionality. van der Torre, Vesic (2018), Table 2 and
Figure 8. -/
theorem stage_not_weakDirectionality : ¬(stage : Semantics (Fin 6)).WeakDirectionality := by
  intro h
  -- `3 ⇄ 4`, where `3` attacks `0`, and `4` attacks `1` and `5`; `1` attacks `2`; `2` and `5`
  -- attack themselves. Figure 8 calls the arguments `a, …, f`.
  let F : AF (Fin 6) :=
    AF({0, 1, 2, 3, 4, 5}, {(3, 0), (4, 1), (1, 2), (2, 2), (3, 4), (4, 3), (4, 5), (5, 5)})
  -- `{1, 3}` is a stage extension, but `{3}` is not a stage extension of the restriction
  -- to the unattacked set `{3, 4, 5}`.
  have hstg : F.IsStage {1, 3} := by decide +kernel
  have hnot : ¬(F ↓ {3, 4, 5}).IsStage ({1, 3} ∩ {3, 4, 5}) := by decide +kernel
  -- Weak directionality contradicts `hnot`.
  exact hnot (h F {3, 4, 5} (by decide) (by decide) ⟨{1, 3}, hstg, rfl⟩)

/-- Stage semantics does not satisfy semi-directionality. van der Torre, Vesic (2018), Table 2 and
Figure 9. -/
theorem stage_not_semiDirectionality : ¬(stage : Semantics (Fin 3)).SemiDirectionality := by
  intro h
  -- `0 ⇄ 1 → 2`, where `2` attacks itself.
  let F : AF (Fin 3) := AF({0, 1, 2}, {(0, 1), (1, 0), (1, 2), (2, 2)})
  -- `{0}` is a stage extension of the restriction to the unattacked set `{0, 1}`, but no
  -- stage extension `E` of the whole framework satisfies `E ∩ {0, 1} = {0}`.
  have hstg : (F ↓ {0, 1}).IsStage {0} := by decide
  have hnone : ¬∃ E, F.IsStage E ∧ E ∩ {0, 1} = {0} := by decide
  -- Semi-directionality contradicts `hnone`.
  exact hnone (h F {0, 1} (by decide) (by decide) hstg)

/-- Stage semantics does not satisfy directionality, since it does not satisfy semi-directionality.
van der Torre, Vesic (2018), Table 2. -/
theorem stage_not_directionality : ¬(stage : Semantics (Fin 3)).Directionality :=
  fun h ↦ stage_not_semiDirectionality (directionality_iff.1 h).2

/-- Semi-stable semantics satisfies non-interference on finitary frameworks.
van der Torre, Vesic (2018), Table 2.

Note: van der Torre and Vesic only consider finite frameworks. For infinite frameworks that are not
finitary the statement can fail, see the implementation notes. -/
theorem semiStable_nonInterference_of_isFinitary (hfin : F.IsFinitary) (hin : S⁻_F ⊆ S)
    (hout : S⁺_F ⊆ S) : semiStable (F ↓ S) = {E ∩ S | E ∈ semiStable F} := by
  -- Semi-stable extensions are the admissible sets with maximal range, and one exists.
  have hiff : ∀ {G : AF U} {E}, G.IsSemiStable E ↔ MaximalFor G.IsAdmissible G.range E :=
    isSemiStable_iff_maximalFor_isAdmissible
  ext T
  simp only [mem_semiStable, hiff]
  exact maximalFor_range_restrict_iff (P := IsAdmissible) hin hout
    (fun hT _ ha ↦ (hT.isConflictFree.subset_args ha).2) (fun hE ↦ hE.inter_restrict hin)
    (fun hT hE ↦ hT.union_sdiff hin hout hE)
    (hfin.exists_isSemiStable.imp fun _ ↦ hiff.1)

/-- Stage semantics satisfies non-interference on finitary frameworks.
van der Torre, Vesic (2018), Table 2.

Note: van der Torre and Vesic only consider finite frameworks. For infinite frameworks that are not
finitary the statement can fail, see the implementation notes. -/
theorem stage_nonInterference_of_isFinitary (hfin : F.IsFinitary) (hin : S⁻_F ⊆ S)
    (hout : S⁺_F ⊆ S) : stage (F ↓ S) = {E ∩ S | E ∈ stage F} := by
  -- Stage extensions are the conflict-free sets with maximal range, and one exists.
  ext T
  exact maximalFor_range_restrict_iff (P := IsConflictFree) hin hout
    (fun hT _ ha ↦ (hT.subset_args ha).2) (fun hE ↦ hE.inter_restrict)
    (fun hT hE ↦ hT.union_sdiff hin hout hE) hfin.exists_isStage

/-! ### Eager semantics -/

/-- Eager semantics does not satisfy weak directionality. van der Torre, Vesic (2018), Figure 3.

Table 2 of van der Torre, Vesic (2018) says that eager semantics satisfies weak directionality,
which contradicts their Figure 3. -/
theorem eager_not_weakDirectionality : ¬(eager : Semantics (Fin 5)).WeakDirectionality := by
  intro h
  -- `0 ⇄ 1 → 2` and the cycle `2 → 3 → 4 → 2`.
  let F : AF (Fin 5) := AF({0, 1, 2, 3, 4}, {(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 2)})
  -- `{1, 3}` is the eager extension, but `{1}` is not an eager extension of the restriction to the
  -- unattacked set `{0, 1}`.
  have hea : F.IsEager {1, 3} := by decide +kernel
  have hnot : ¬(F ↓ {0, 1}).IsEager ({1, 3} ∩ {0, 1}) := by decide +kernel
  -- Weak directionality contradicts `hnot`.
  exact hnot (h F {0, 1} (by decide) (by decide) ⟨{1, 3}, hea, rfl⟩)

/-- Eager semantics does not satisfy semi-directionality. van der Torre, Vesic (2018), Figure 3.

Table 2 of van der Torre, Vesic (2018) says that eager semantics satisfies semi-directionality,
which contradicts their Figure 3. -/
theorem eager_not_semiDirectionality : ¬(eager : Semantics (Fin 5)).SemiDirectionality := by
  intro h
  -- `0 ⇄ 1 → 2` and the cycle `2 → 3 → 4 → 2`.
  let F : AF (Fin 5) := AF({0, 1, 2, 3, 4}, {(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 2)})
  -- `∅` is the eager extension of the restriction to `{0, 1}`, but the eager extension `{1, 3}` of
  -- the whole framework contains `1`.
  have hea : (F ↓ {0, 1}).IsEager ∅ := by decide +kernel
  have hnone : ¬∃ E, F.IsEager E ∧ E ∩ {0, 1} = ∅ := by decide +kernel
  -- Semi-directionality contradicts `hnone`.
  exact hnone (h F {0, 1} (by decide) (by decide) hea)

/-- Eager semantics does not satisfy directionality, since it does not satisfy weak directionality.
van der Torre, Vesic (2018), Figure 3.

Table 2 of van der Torre, Vesic (2018) says that eager semantics satisfies directionality, which
contradicts their Figure 3. -/
theorem eager_not_directionality : ¬(eager : Semantics (Fin 5)).Directionality :=
  fun h ↦ eager_not_weakDirectionality (directionality_iff.1 h).1

/-- Eager semantics satisfies non-interference on finitary frameworks.
van der Torre, Vesic (2018), Table 2.

Note: van der Torre and Vesic only consider finite frameworks. For infinite frameworks that are not
finitary the statement can fail, see the implementation notes. They derive it from directionality,
which does not hold (`AF.Semantics.eager_not_directionality`); here it follows from non-interference
of semi-stable semantics. -/
theorem eager_nonInterference_of_isFinitary (hfin : F.IsFinitary) (hin : S⁻_F ⊆ S)
    (hout : S⁺_F ⊆ S) : eager (F ↓ S) = {E ∩ S | E ∈ eager F} := by
  have hss := semiStable_nonInterference_of_isFinitary hfin hin hout
  -- For an eager extension `E` of `F`, `E ∩ S` is an eager extension of the restriction, whose
  -- semi-stable extensions are the sets `P ∩ S` for those of `F`.
  have hsup : ∀ E, F.IsEager E → (F ↓ S).IsEager (E ∩ S) := by
    intro E hE
    have h := maximal_forall_subset_inter_restrict (C := semiStable F) hin hfin.exists_isSemiStable
      (fun _ hP ↦ hP.isComplete.isAdmissible.isConflictFree) hE
    rwa [← hss] at h
  refine Subset.antisymm (fun T hT ↦ ?_) (by rintro _ ⟨E, hE, rfl⟩; exact hsup E hE)
  -- Conversely, the restriction has a semi-stable extension, so its eager extension is unique.
  obtain ⟨P, hP⟩ := hfin.exists_isSemiStable
  obtain ⟨E, hE⟩ := F.exists_isEager
  exact ⟨E, hE, (hsup E hE).unique ⟨P ∩ S, hss.superset ⟨P, hP, rfl⟩⟩ hT⟩

end Semantics

end AF

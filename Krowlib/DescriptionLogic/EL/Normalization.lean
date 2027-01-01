/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.EL.Completion
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

/-!
# Normalization of EL TBoxes

Every EL TBox can be translated into a TBox in normal form that has the same consequences over the
original concept names and is only linearly larger. With this translation, the completion rules
decide subsumption between arbitrary EL concepts with respect to arbitrary EL TBoxes.
Baader, Brandt, Lutz (2005), Section 3.

## Main definitions

* `EL.Concept.subconcepts C`, `EL.subconcepts T`: the subconcepts of a concept and of a TBox.
* `EL.Concept.definition C`: the axioms that make the new concept name for `C` equivalent to `C`.
* `EL.normalize T`: the normal form of the TBox `T`.
* `EL.Concept.toNames C`: the concept `C` over the concept names of the normal form.
* `EL.expand I`, `EL.reduct J`: the translation of models between a TBox and its normal form.

## Main results

* `EL.isNormal_normalize`: `normalize T` is in normal form.
* `EL.entails_normalize_iff`: `normalize T` and `T` entail the same subsumptions between concepts
  over the original concept names.
* `EL.derives_normalize_iff`: the completion rules are sound and complete for arbitrary concepts
  and TBoxes, through the normal form.
* `EL.ncard_normalize_le`: `normalize T` has at most `3 · s + t` axioms, for `s` subconcepts and `t`
  axioms of `T`.
* `EL.ncard_subconcepts_le`: the number of subconcepts of `T` is at most the size of `T`.
* `EL.encard_derives_normalize_le`: the completion of `normalize T` has at most
  `(s + 1)² · (m + 1)` facts, for `s` subconcepts and `m` role expressions of `T`.

## Implementation notes

* The source introduces new concept names and leaves the details of the transformation to its
  technical report. Here every subconcept `C` of the TBox gets a name at
  once, and the type of names of the normal form is the type of concepts itself: the name of `C` is
  `Concept.atom C`. This needs no choice of fresh names and no termination argument. The concept
  name `A` becomes `Concept.atom (Concept.atom A)`.
* The definition of a name states both inclusions. For preserving subsumption, one of them would
  suffice for subconcepts that occur on one side of the axioms only.
* TBoxes may be infinite; only the size bounds assume finiteness.

## References

* F. Baader, S. Brandt, C. Lutz, *Pushing the EL envelope*, IJCAI 2005.
-/

@[expose] public section

namespace EL

open DL

universe u₁ u₂ u₃ v w

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {R : Type v} {Δ : Type w}

/-! ### Subconcepts -/

/-- The subconcepts of a concept, including the concept itself. -/
def Concept.subconcepts : Concept NC R NI → Set (Concept NC R NI)
  | .atom A => {.atom A}
  | .top => {⊤}
  | .inf C D => insert (C ⊓ D) (C.subconcepts ∪ D.subconcepts)
  | .ex r C => insert (∃[r] C) C.subconcepts

/-- The subconcepts of a TBox: those of the two sides of its axioms. -/
def subconcepts (T : TBox (Concept NC R NI)) : Set (Concept NC R NI) :=
  ⋃ g ∈ T, g.lhs.subconcepts ∪ g.rhs.subconcepts

/-- A concept is a subconcept of itself. -/
theorem Concept.self_mem_subconcepts (C : Concept NC R NI) : C ∈ C.subconcepts := by
  -- In each case of the definition, the concept itself is listed first.
  cases C with
  | atom | top => exact Set.mem_singleton _
  | inf | ex => exact Set.mem_insert _ _

/-- The subconcepts of a subconcept of `C` are subconcepts of `C`. -/
theorem Concept.subconcepts_subset {C D : Concept NC R NI} (h : D ∈ C.subconcepts) :
    D.subconcepts ⊆ C.subconcepts := by
  -- Induction on `C`.
  induction C with
  -- A basic concept is its only subconcept.
  | atom | top => rw [Set.mem_singleton_iff.1 h]
  | inf C₁ C₂ ih₁ ih₂ =>
    -- A subconcept of `C₁ ⊓ C₂` is the conjunction itself or a subconcept of a conjunct.
    rcases h with rfl | h | h
    · exact subset_rfl
    · exact (ih₁ h).trans (Set.subset_union_left.trans (Set.subset_insert _ _))
    · exact (ih₂ h).trans (Set.subset_union_right.trans (Set.subset_insert _ _))
  | ex r C ih =>
    -- A subconcept of `∃r.C` is the restriction itself or a subconcept of `C`.
    rcases h with rfl | h
    · exact subset_rfl
    · exact (ih h).trans (Set.subset_insert _ _)

/-- The subconcepts of the left-hand side of an axiom are subconcepts of the TBox. -/
theorem subconcepts_lhs_subset {T : TBox (Concept NC R NI)} {g : GCI (Concept NC R NI)}
    (hg : g ∈ T) : g.lhs.subconcepts ⊆ subconcepts T :=
  -- They belong to the part of the union for `g`.
  fun _ h ↦ Set.mem_biUnion hg (.inl h)

/-- The subconcepts of the right-hand side of an axiom are subconcepts of the TBox. -/
theorem subconcepts_rhs_subset {T : TBox (Concept NC R NI)} {g : GCI (Concept NC R NI)}
    (hg : g ∈ T) : g.rhs.subconcepts ⊆ subconcepts T :=
  -- They belong to the part of the union for `g`.
  fun _ h ↦ Set.mem_biUnion hg (.inr h)

/-- The subconcepts of a subconcept of `T` are subconcepts of `T`. -/
theorem subconcepts_subset {T : TBox (Concept NC R NI)} {C : Concept NC R NI}
    (h : C ∈ subconcepts T) : C.subconcepts ⊆ subconcepts T := by
  -- `C` is a subconcept of one side of an axiom `g` of `T`.
  obtain ⟨g, hg, h | h⟩ := Set.mem_iUnion₂.1 h
  -- So its subconcepts are subconcepts of the same side.
  · exact (Concept.subconcepts_subset h).trans (subconcepts_lhs_subset hg)
  · exact (Concept.subconcepts_subset h).trans (subconcepts_rhs_subset hg)

/-! ### The normal form -/

/-- The definition of the new name `atom C` of the concept `C`: axioms in normal form which say that
the name is equivalent to the outermost constructor of `C`, applied to the names of its parts. -/
def Concept.definition : Concept NC R NI → TBox (Concept (Concept NC R NI) R NI)
  -- The name of a concept name needs no definition.
  | .atom _ => ∅
  -- The name of `⊤` contains everything.
  | .top => {⊤ ⊑ .atom ⊤}
  -- The name of `C ⊓ D` is below the names of `C` and `D`, and above their conjunction.
  | .inf C D => {.atom (C ⊓ D) ⊑ .atom C, .atom (C ⊓ D) ⊑ .atom D,
      .atom C ⊓ .atom D ⊑ .atom (C ⊓ D)}
  -- The name of `∃r.C` is equivalent to `∃r` applied to the name of `C`.
  | .ex r C => {.atom (∃[r] C) ⊑ ∃[r] (.atom C), ∃[r] (.atom C) ⊑ .atom (∃[r] C)}

/-- The normal form of the TBox `T`: the definitions of the names of all subconcepts of `T`, and for
each axiom `C ⊑ D` of `T` the inclusion between the names of `C` and `D`.
Baader, Brandt, Lutz (2005), Section 3.

Deviation: the source does not spell out its transformation; this one names all subconcepts at once,
see the implementation notes. -/
def normalize (T : TBox (Concept NC R NI)) : TBox (Concept (Concept NC R NI) R NI) :=
  (⋃ C ∈ subconcepts T, C.definition) ∪ GCI.map .atom '' T

/-- The definition of a name consists of axioms in normal form. -/
theorem Concept.isNormal_definition {C : Concept NC R NI} :
    ∀ g ∈ C.definition, IsNormal g := by
  -- Go through the axioms of each case and name their form.
  intro g hg
  cases C with
  | atom => exact hg.elim
  | top =>
    obtain rfl := hg
    exact .basic trivial trivial
  | inf C D =>
    rcases hg with rfl | rfl | rfl
    exacts [.basic trivial trivial, .basic trivial trivial, .inf trivial trivial trivial]
  | ex r C =>
    rcases hg with rfl | rfl
    exacts [.exRight r trivial trivial, .exLeft r trivial trivial]

/-- `normalize T` is in normal form. Baader, Brandt, Lutz (2005), Lemma 1 (the reduction yields a
normalized TBox). -/
theorem isNormal_normalize (T : TBox (Concept NC R NI)) : ∀ g ∈ normalize T, IsNormal g := by
  rintro g (hg | ⟨g, -, rfl⟩)
  · -- An axiom from the definition of a name.
    obtain ⟨C, -, hg⟩ := Set.mem_iUnion₂.1 hg
    exact C.isNormal_definition g hg
  · -- The translation of an axiom of `T`: an inclusion between two names.
    exact .basic trivial trivial

/-! ### Translation of models -/

/-- The interpretation of the names of the normal form given by `I`: the name of `C` is interpreted
as `C^I`. -/
def expand [RoleLanguage R NR] (I : Interpretation NC NR NI Δ) :
    Interpretation (Concept NC R NI) NR NI Δ where
  concept C := C.ext I
  role := I.role
  ind := I.ind

/-- The interpretation of the original concept names given by `J`: the concept name `A` is
interpreted as its name in the normal form. -/
def reduct (J : Interpretation (Concept NC R NI) NR NI Δ) : Interpretation NC NR NI Δ where
  concept A := J.concept (.atom A)
  role := J.role
  ind := J.ind

/-- Expanding an interpretation and forgetting the new names gives the interpretation back. -/
@[simp] theorem reduct_expand [RoleLanguage R NR] (I : Interpretation NC NR NI Δ) :
    reduct (expand (R := R) I) = I :=
  -- The name of a concept name `A` is interpreted as `A^I`; roles and individuals are unchanged.
  rfl

/-- In `expand I`, every name satisfies its definition. -/
theorem expand_satisfies_definition [RoleLanguage R NR] (I : Interpretation NC NR NI Δ)
    (C : Concept NC R NI) : expand (R := R) I ⊨ C.definition := by
  -- The name of `C` is interpreted as `C^I`, so each axiom is an inclusion between equal sets or
  -- between a conjunction and a conjunct.
  intro g hg
  cases C with
  | atom => exact hg.elim
  | top =>
    obtain rfl := hg
    exact subset_rfl
  | inf C D =>
    rcases hg with rfl | rfl | rfl
    exacts [Set.inter_subset_left, Set.inter_subset_right, subset_rfl]
  | ex r C => rcases hg with rfl | rfl <;> exact subset_rfl

/-- If `J` satisfies the definitions of the names of all subconcepts of `C`, then it interprets the
name of `C` as the extension of `C`. -/
theorem ext_reduct [RoleLanguage R NR] {J : Interpretation (Concept NC R NI) NR NI Δ}
    {C : Concept NC R NI} (h : ∀ D ∈ C.subconcepts, J ⊨ D.definition) :
    C.ext (reduct J) = J.concept C := by
  -- The definition of the name of `C` itself.
  have hC := h C C.self_mem_subconcepts
  -- Induction on `C`.
  induction C with
  -- A concept name: holds by definition of `reduct`.
  | atom A => rfl
  -- `⊤`: the definition says that the name contains every element.
  | top => exact (Set.univ_subset_iff.1 (hC (⊤ ⊑ .atom ⊤) rfl)).symm
  | inf C D ihC ihD =>
    -- By induction, the names of `C` and `D` are interpreted as their extensions.
    have hsubC : ∀ E ∈ C.subconcepts, J ⊨ E.definition := fun E hE ↦ h E (.inr (.inl hE))
    have hsubD : ∀ E ∈ D.subconcepts, J ⊨ E.definition := fun E hE ↦ h E (.inr (.inr hE))
    rw [Concept.ext_inf, ihC hsubC (hsubC C C.self_mem_subconcepts),
      ihD hsubD (hsubD D D.self_mem_subconcepts)]
    -- The definition gives both inclusions between the name of `C ⊓ D` and their intersection.
    exact (hC (.atom C ⊓ .atom D ⊑ .atom (C ⊓ D)) (.inr (.inr rfl))).antisymm
      (Set.subset_inter (hC (.atom (C ⊓ D) ⊑ .atom C) (.inl rfl))
        (hC (.atom (C ⊓ D) ⊑ .atom D) (.inr (.inl rfl))))
  | ex r C ih =>
    -- By induction, the name of `C` is interpreted as the extension of `C`.
    have hsub : ∀ E ∈ C.subconcepts, J ⊨ E.definition := fun E hE ↦ h E (.inr hE)
    have hext := ih hsub (hsub C C.self_mem_subconcepts)
    -- So the extension of `∃r.C` is that of `∃r` applied to the name of `C`.
    have hex : (∃[r] C).ext (reduct J) = (∃[r] (.atom C) : Concept _ R NI).ext J := by
      ext x
      rw [Concept.mem_ext_ex, Concept.mem_ext_ex, hext]
      exact Iff.rfl
    -- The definition gives both inclusions between this set and the name of `∃r.C`.
    rw [hex]
    exact (hC (∃[r] (.atom C) ⊑ .atom (∃[r] C)) (.inr rfl)).antisymm
      (hC (.atom (∃[r] C) ⊑ ∃[r] (.atom C)) (.inl rfl))

/-- If `J` is a model of the normal form of `T`, then it interprets the name of each subconcept `C`
of `T` as the extension of `C`. -/
theorem ext_reduct_of_satisfies [RoleLanguage R NR] {T : TBox (Concept NC R NI)}
    {J : Interpretation (Concept NC R NI) NR NI Δ} (hJ : J ⊨ normalize T) {C : Concept NC R NI}
    (hC : C ∈ subconcepts T) : C.ext (reduct J) = J.concept C :=
  -- The normal form contains the definitions of all subconcepts of `C`.
  ext_reduct fun _ hD g hg ↦ hJ g (.inl (Set.mem_biUnion (subconcepts_subset hC hD) hg))

/-- A model of `T` expands to a model of the normal form of `T`. -/
theorem expand_satisfies_normalize [RoleLanguage R NR] {T : TBox (Concept NC R NI)}
    {I : Interpretation NC NR NI Δ} (hI : I ⊨ T) : expand (R := R) I ⊨ normalize T := by
  rintro g (hg | ⟨g, hg, rfl⟩)
  · -- The definitions of the names hold in every expansion.
    obtain ⟨C, -, hg⟩ := Set.mem_iUnion₂.1 hg
    exact expand_satisfies_definition I C g hg
  · -- The translation of an axiom `C ⊑ D` of `T` says `C^I ⊆ D^I`.
    exact hI g hg

/-- A model of the normal form of `T` gives a model of `T`. -/
theorem reduct_satisfies [RoleLanguage R NR] {T : TBox (Concept NC R NI)}
    {J : Interpretation (Concept NC R NI) NR NI Δ} (hJ : J ⊨ normalize T) : reduct J ⊨ T := by
  -- Let `C ⊑ D` be an axiom of `T`.
  intro g hg
  -- The extensions of `C` and `D` are the interpretations of their names.
  have hlhs := ext_reduct_of_satisfies hJ (subconcepts_lhs_subset hg g.lhs.self_mem_subconcepts)
  have hrhs := ext_reduct_of_satisfies hJ (subconcepts_rhs_subset hg g.rhs.self_mem_subconcepts)
  change g.lhs.ext (reduct J) ⊆ g.rhs.ext (reduct J)
  -- The inclusion between the names is an axiom of the normal form.
  rw [hlhs, hrhs]
  exact hJ (g.map .atom) (.inr ⟨g, hg, rfl⟩)

/-! ### Subsumption is preserved -/

/-- The concept `C` over the concept names of the normal form: each concept name `A` is replaced by
its name `atom (atom A)`. -/
def Concept.toNames : Concept NC R NI → Concept (Concept NC R NI) R NI
  | .atom A => .atom (.atom A)
  | .top => ⊤
  | .inf C D => C.toNames ⊓ D.toNames
  | .ex r C => ∃[r] C.toNames

/-- The extension of `C.toNames` in `J` is the extension of `C` in the reduct of `J`. -/
theorem Concept.ext_toNames [RoleLanguage R NR] (J : Interpretation (Concept NC R NI) NR NI Δ)
    (C : Concept NC R NI) : C.toNames.ext J = C.ext (reduct J) := by
  -- Induction on `C`.
  induction C with
  -- Concept names and `⊤`: holds by definition.
  | atom A => rfl
  | top => rfl
  -- Conjunction: both sides are the intersection for the conjuncts.
  | inf C D ihC ihD => exact congrArg₂ (· ∩ ·) ihC ihD
  | ex r C ih =>
    -- Existential restriction: the roles agree, and the extensions of `C` agree by induction.
    ext x
    exact exists_congr fun y ↦ and_congr Iff.rfl (by rw [ih])

/-- The normal form is a conservative extension: `normalize T` and `T` entail the same subsumptions
between concepts over the original concept names. Baader, Brandt, Lutz (2005), Lemma 1.

Deviation: only the correctness of the reduction; that it takes linear time is not formalized. -/
theorem entails_normalize_iff {T : TBox (Concept NC NR NI)} {C D : Concept NC NR NI} :
    normalize T ⊫ C.toNames ⊑ D.toNames ↔ T ⊫ C ⊑ D := by
  constructor
  · -- (→) A model `I` of `T` expands to a model of the normal form.
    intro h Δ _ I hI
    have hsub := h Δ (expand I) (expand_satisfies_normalize hI)
    -- There the extensions of the two concepts are those in `I`.
    rwa [satisfies_gci, Concept.conceptLanguage_ext, Concept.conceptLanguage_ext,
      Concept.ext_toNames, Concept.ext_toNames, reduct_expand] at hsub
  · -- (←) A model `J` of the normal form has a reduct that is a model of `T`.
    intro h Δ _ J hJ
    rw [satisfies_gci, Concept.conceptLanguage_ext, Concept.conceptLanguage_ext,
      Concept.ext_toNames, Concept.ext_toNames]
    exact h Δ (reduct J) (reduct_satisfies hJ)

/-- For subconcepts `C`, `D` of `T`, the normal form entails the inclusion between their names iff
`T` entails `C ⊑ D`. -/
theorem entails_normalize_atom_iff {T : TBox (Concept NC NR NI)} {C D : Concept NC NR NI}
    (hC : C ∈ subconcepts T) (hD : D ∈ subconcepts T) :
    normalize T ⊫ (.atom C : Concept (Concept NC NR NI) NR NI) ⊑ .atom D ↔ T ⊫ C ⊑ D := by
  constructor
  · -- (→) In the expansion of a model `I` of `T`, the names are interpreted as `C^I` and `D^I`.
    intro h Δ _ I hI
    exact h Δ (expand I) (expand_satisfies_normalize hI)
  · -- (←) In a model `J` of the normal form, the names are interpreted as the extensions of `C` and
    -- `D` in the reduct, which is a model of `T`.
    intro h Δ _ J hJ
    change J.concept C ⊆ J.concept D
    rw [← ext_reduct_of_satisfies hJ hC, ← ext_reduct_of_satisfies hJ hD]
    exact h Δ (reduct J) (reduct_satisfies hJ)

/-- The TBox `T` with the trivial axioms `C ⊑ C` and `D ⊑ D`. It has the same models as `T`, and `C`
and `D` are subconcepts of it, so its normal form has names for them. -/
def withConcepts (T : TBox (Concept NC R NI)) (C D : Concept NC R NI) : TBox (Concept NC R NI) :=
  insert (C ⊑ C) (insert (D ⊑ D) T)

/-- Adding `C ⊑ C` and `D ⊑ D` does not change the consequences of a TBox. -/
theorem entails_withConcepts_iff {T : TBox (Concept NC NR NI)} {C D : Concept NC NR NI}
    {g : GCI (Concept NC NR NI)} : withConcepts T C D ⊫ g ↔ T ⊫ g := by
  constructor
  · -- (→) `T` entails every axiom of the larger TBox: the two new ones hold everywhere.
    refine Entails.trans ?_
    rintro a (rfl | rfl | ha)
    exacts [entails_gci_refl T C, entails_gci_refl T D, Entails.of_mem ha]
  · -- (←) Entailment is monotone.
    exact Entails.mono fun _ h ↦ .inr (.inr h)

/-- The completion rules are sound and complete for arbitrary EL concepts and TBoxes: `T` entails
`C ⊑ D` iff the inclusion between the names of `C` and `D` is derivable from the normal form of `T`
(extended by names for `C` and `D`). Baader, Brandt, Lutz (2005), Lemmas 1 and 3.

Deviation: the source reduces `C ⊑ D` to new concept names `A`, `B` with the axioms `A ⊑ C` and
`D ⊑ B`; here `C` and `D` get their names from the normal form. -/
theorem derives_normalize_iff {T : TBox (Concept NC NR NI)} {C D : Concept NC NR NI} :
    Derives (normalize (withConcepts T C D)) (.atom C ⊑ .atom D) ↔ T ⊫ C ⊑ D := by
  -- `C` and `D` are subconcepts of the extended TBox, as sides of the added axioms.
  have hC : C ∈ subconcepts (withConcepts T C D) :=
    subconcepts_lhs_subset (T := withConcepts T C D) (g := C ⊑ C) (.inl rfl) C.self_mem_subconcepts
  have hD : D ∈ subconcepts (withConcepts T C D) :=
    subconcepts_lhs_subset (T := withConcepts T C D) (g := D ⊑ D) (.inr (.inl rfl))
      D.self_mem_subconcepts
  -- Derivability is entailment for a TBox in normal form; the normal form preserves subsumption,
  -- and so does removing the two added axioms.
  rw [derives_iff_entails (isNormal_normalize _) (Concept.isBasic_atom C) (Concept.isBasic_atom D),
    entails_normalize_atom_iff hC hD, entails_withConcepts_iff]

/-! ### The size of the normal form -/

/-- The size of a concept: the number of occurrences of names and constructors, where `∃r` counts
as one constructor. -/
def Concept.size : Concept NC R NI → ℕ
  | .atom _ => 1
  | .top => 1
  | .inf C D => C.size + D.size + 1
  | .ex _ C => C.size + 1

/-- A concept has finitely many subconcepts. -/
theorem Concept.finite_subconcepts (C : Concept NC R NI) : C.subconcepts.Finite := by
  -- Induction on `C`: each constructor adds one subconcept to those of its parts.
  induction C with
  | atom | top => exact Set.finite_singleton _
  | inf C D ihC ihD => exact (ihC.union ihD).insert _
  | ex r C ih => exact ih.insert _

/-- A concept has at most as many subconcepts as its size. -/
theorem Concept.ncard_subconcepts_le (C : Concept NC R NI) : C.subconcepts.ncard ≤ C.size := by
  -- Induction on `C`.
  induction C with
  -- A basic concept has one subconcept and size one.
  | atom | top => exact (Set.ncard_singleton _).le
  -- Conjunction: one more than the subconcepts of both conjuncts together.
  | inf C D ihC ihD =>
    exact (Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_union_le _ _).trans (Nat.add_le_add ihC ihD)))
  -- Existential restriction: one more than the subconcepts of `C`.
  | ex r C ih => exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ih)

/-- A finite TBox has finitely many subconcepts. -/
theorem finite_subconcepts {T : TBox (Concept NC R NI)} (hT : T.Finite) : (subconcepts T).Finite :=
  -- Each of the finitely many axioms contributes finitely many.
  Set.Finite.biUnion hT fun g _ ↦ g.lhs.finite_subconcepts.union g.rhs.finite_subconcepts

/-- A finite TBox has at most as many subconcepts as its size, the sum of the sizes of the two sides
of its axioms. -/
theorem ncard_subconcepts_le (T : Finset (GCI (Concept NC R NI))) :
    (subconcepts (T : TBox (Concept NC R NI))).ncard ≤ ∑ g ∈ T, (g.lhs.size + g.rhs.size) := by
  classical
  -- Induction on the finite set `T`.
  induction T using Finset.induction_on with
  -- The empty TBox has no subconcepts.
  | empty => simp [subconcepts]
  | insert g T hg ih =>
    -- The subconcepts of `T ∪ {g}` are those of the two sides of `g` and those of `T`.
    have hunion : subconcepts (↑(insert g T) : TBox (Concept NC R NI)) =
        (g.lhs.subconcepts ∪ g.rhs.subconcepts) ∪ subconcepts (T : TBox (Concept NC R NI)) := by
      rw [subconcepts, Finset.coe_insert, Set.biUnion_insert, subconcepts]
    rw [hunion, Finset.sum_insert hg]
    -- The sides of `g` have at most as many subconcepts as their sizes, and `T` by induction.
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add g.lhs.ncard_subconcepts_le g.rhs.ncard_subconcepts_le)) ih)

/-- The definition of a name is finite. -/
theorem Concept.finite_definition (C : Concept NC R NI) : C.definition.Finite := by
  -- In each case, the axioms are listed.
  cases C with
  | atom => exact Set.finite_empty
  | top => exact Set.finite_singleton _
  | inf => exact ((Set.finite_singleton _).insert _).insert _
  | ex => exact (Set.finite_singleton _).insert _

/-- The definition of a name has at most three axioms. -/
theorem Concept.ncard_definition_le (C : Concept NC R NI) : C.definition.ncard ≤ 3 := by
  cases C with
  -- No axiom for a concept name, one for `⊤`.
  | atom => exact Set.ncard_empty _ |>.le.trans (Nat.zero_le _)
  | top => exact (Set.ncard_singleton _).le.trans (by decide)
  -- Three axioms for a conjunction, two for an existential restriction.
  | inf C D =>
    exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ (Set.ncard_singleton _).le)))
  | ex r C =>
    exact (Set.ncard_insert_le _ _).trans
      ((Nat.succ_le_succ (Set.ncard_singleton _).le).trans (by decide))

/-- The normal form of a finite TBox is finite. -/
theorem finite_normalize {T : TBox (Concept NC R NI)} (hT : T.Finite) : (normalize T).Finite :=
  -- It consists of finitely many finite definitions and the translations of the axioms.
  (Set.Finite.biUnion (finite_subconcepts hT) fun C _ ↦ C.finite_definition).union (hT.image _)

/-- The normal form is linear in the size of the TBox: it has at most `3 · s + t` axioms, for `s`
subconcepts and `t` axioms of `T`. Baader, Brandt, Lutz (2005), Section 3, state
without proof that the size is linear; this form of the bound is ours. -/
theorem ncard_normalize_le {T : TBox (Concept NC R NI)} (hT : T.Finite) :
    (normalize T).ncard ≤ 3 * (subconcepts T).ncard + T.ncard := by
  classical
  -- The definitions and the translated axioms are counted separately.
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ (Set.ncard_image_le hT))
  -- Finitely many definitions with at most three axioms each: induction on their number.
  induction subconcepts T, finite_subconcepts hT using Set.Finite.induction_on with
  | empty => simp
  | @insert C S hC hS ih =>
    -- One more subconcept `C` adds at most three axioms.
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem hC hS]
    calc _ ≤ C.definition.ncard + (⋃ D ∈ S, D.definition).ncard := Set.ncard_union_le _ _
      _ ≤ 3 + 3 * S.ncard := Nat.add_le_add C.ncard_definition_le ih
      _ = 3 * (S.ncard + 1) := by ring

/-! ### The size of the completion -/

/-- The definition of the name of `C` uses only names of subconcepts of `C`. -/
theorem Concept.conceptNames_definition_subset {C : Concept NC R NI} :
    ∀ g ∈ C.definition, g.lhs.conceptNames ∪ g.rhs.conceptNames ⊆ C.subconcepts := by
  -- Every concept is a subconcept of itself.
  have hself := Concept.self_mem_subconcepts (NC := NC) (R := R) (NI := NI)
  -- Go through the axioms of each case and the names `D` occurring in them.
  intro g hg D hD
  cases C with
  | atom => exact hg.elim
  | top =>
    obtain rfl := hg
    rcases hD with hD | rfl
    exacts [hD.elim, hself _]
  | inf C₁ C₂ =>
    -- The names are those of `C₁ ⊓ C₂`, `C₁` and `C₂`.
    rcases hg with rfl | rfl | rfl
    · rcases hD with rfl | rfl
      exacts [.inl rfl, .inr (.inl (hself _))]
    · rcases hD with rfl | rfl
      exacts [.inl rfl, .inr (.inr (hself _))]
    · rcases hD with (rfl | rfl) | rfl
      exacts [.inr (.inl (hself _)), .inr (.inr (hself _)), .inl rfl]
  | ex r C =>
    -- The names are those of `∃r.C` and `C`.
    rcases hg with rfl | rfl <;> rcases hD with rfl | rfl
    exacts [.inl rfl, .inr (hself _), .inr (hself _), .inl rfl]

/-- The definition of the name of `C` uses only role expressions of `C`. -/
theorem Concept.roles_definition_subset {C : Concept NC R NI} :
    ∀ g ∈ C.definition, g.lhs.roles ∪ g.rhs.roles ⊆ C.roles := by
  -- Go through the axioms of each case and the role expressions `s` occurring in them.
  intro g hg s hs
  cases C with
  | atom => exact hg.elim
  | top =>
    obtain rfl := hg
    exact hs.elim id id
  -- The axioms for a conjunction contain no role expression.
  | inf C₁ C₂ =>
    rcases hg with rfl | rfl | rfl
    exacts [(hs.elim id id).elim, (hs.elim id id).elim, (hs.elim (·.elim id id) id).elim]
  -- The axioms for `∃r.C` contain only `r`.
  | ex r C =>
    rcases hg with rfl | rfl
    · rcases hs with hs | rfl | hs
      exacts [hs.elim, .inl rfl, hs.elim]
    · rcases hs with (rfl | hs) | hs
      exacts [.inl rfl, hs.elim, hs.elim]

/-- The role expressions of a subconcept of `C` occur in `C`. -/
theorem Concept.roles_subset {C D : Concept NC R NI} (h : D ∈ C.subconcepts) :
    D.roles ⊆ C.roles := by
  -- Induction on `C`.
  induction C with
  -- A basic concept is its only subconcept.
  | atom | top => rw [Set.mem_singleton_iff.1 h]
  | inf C₁ C₂ ih₁ ih₂ =>
    -- A subconcept is the conjunction itself or a subconcept of a conjunct.
    rcases h with rfl | h | h
    exacts [subset_rfl, (ih₁ h).trans Set.subset_union_left, (ih₂ h).trans Set.subset_union_right]
  | ex r C ih =>
    -- A subconcept is the restriction itself or a subconcept of `C`.
    rcases h with rfl | h
    exacts [subset_rfl, (ih h).trans (Set.subset_insert _ _)]

/-- The basic concepts of the normal form of `T` are `⊤` and names of subconcepts of `T`. -/
theorem basics_normalize_subset (T : TBox (Concept NC R NI)) :
    basics (normalize T) ⊆ insert ⊤ (Concept.atom '' subconcepts T) := by
  -- It suffices to consider the names `C` occurring in an axiom `g` of the normal form.
  refine Set.insert_subset_insert (Set.image_mono ?_)
  refine Set.iUnion₂_subset ?_
  rintro g (hg | ⟨g, hg, rfl⟩)
  · -- `g` belongs to the definition of a subconcept `D`: the names are subconcepts of `D`.
    obtain ⟨D, hD, hg⟩ := Set.mem_iUnion₂.1 hg
    exact (Concept.conceptNames_definition_subset g hg).trans (subconcepts_subset hD)
  · -- `g` is the translation of an axiom of `T`: the names are the two sides of the axiom.
    rintro C (rfl | rfl)
    exacts [subconcepts_lhs_subset hg (Concept.self_mem_subconcepts _),
      subconcepts_rhs_subset hg (Concept.self_mem_subconcepts _)]

/-- The role expressions of the normal form of `T` occur in `T`. -/
theorem roles_normalize_subset (T : TBox (Concept NC R NI)) : roles (normalize T) ⊆ roles T := by
  -- Consider a role expression occurring in an axiom `g` of the normal form.
  refine Set.iUnion₂_subset ?_
  rintro g (hg | ⟨g, -, rfl⟩)
  · -- `g` belongs to the definition of a subconcept `D`, which occurs in an axiom `g'` of `T`.
    obtain ⟨D, hD, hg⟩ := Set.mem_iUnion₂.1 hg
    obtain ⟨g', hg', hD⟩ := Set.mem_iUnion₂.1 hD
    -- So the role expression occurs in `D` and therefore in `g'`.
    refine (Concept.roles_definition_subset g hg).trans fun s hs ↦ Set.mem_biUnion hg' ?_
    exact hD.imp (Concept.roles_subset · hs) (Concept.roles_subset · hs)
  · -- `g` is an inclusion between two names, which contains no role expression.
    exact fun s hs ↦ (hs.elim id id).elim

/-- The polynomial bound for arbitrary finite TBoxes: the completion of the normal form of `T` has
at most `(s + 1)² · (m + 1)` facts about its basic concepts, for `s` subconcepts and `m` role
expressions of `T`. With `ncard_subconcepts_le`, this is polynomial in the size of `T`. -/
theorem encard_derives_normalize_le {T : TBox (Concept NC R NI)} (hT : T.Finite) :
    {g | Derives (normalize T) g ∧ g.lhs ∈ basics (normalize T)}.encard ≤
      ((((subconcepts T).ncard + 1) ^ 2 * ((roles T).ncard + 1) : ℕ) : ℕ∞) := by
  -- Apply the bound for TBoxes in normal form.
  refine (encard_derives_le (finite_normalize hT) (isNormal_normalize T)).trans ?_
  rw [Nat.cast_le]
  -- The normal form has at most one basic concept for each subconcept of `T`, and `⊤`.
  have hfin := (finite_subconcepts hT).image (Concept.atom (R := R) (NI := NI))
  have hbasics : (basics (normalize T)).ncard ≤ (subconcepts T).ncard + 1 :=
    (Set.ncard_le_ncard (basics_normalize_subset T) (hfin.insert _)).trans
      ((Set.ncard_insert_le _ _).trans
        (Nat.succ_le_succ (Set.ncard_image_le (finite_subconcepts hT))))
  -- It has no more role expressions than `T`.
  have hroles : (roles (normalize T)).ncard ≤ (roles T).ncard :=
    Set.ncard_le_ncard (roles_normalize_subset T) (finite_roles hT)
  -- The bound is monotone in both numbers.
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hbasics 2) (Nat.succ_le_succ hroles)

end EL

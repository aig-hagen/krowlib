/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.ALC.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Lattice

/-!
# Types for ALC

A type is a set of concepts from a fixed finite set `S` that could be exactly the concepts of `S`
that some element of a model belongs to. Satisfiability with respect to a TBox is the existence of a
set of types in which every required successor has a witness. This characterization gives the finite
model property (`ALC/FiniteModel.lean`) and a decision procedure (`ALC/Decidability.lean`).
Baader, Horrocks, Lutz, Sattler (2017), Chapters 3 and 5.

## Main definitions

* `ALC.Concept.subconcepts C`, `ALC.subconcepts T`: the subconcepts of a concept and of a TBox.
* `ALC.IsClosed S`: `S` contains the subconcepts of its members.
* `ALC.IsType T S t`: `t` is a type over `S` for the TBox `T`.
* `ALC.Compatible S r t t'`: an element of type `t'` can be an `r`-successor of one of type `t`.
* `ALC.IsWitnessed S 𝒯 t`: the successors that the type `t` requires have types in `𝒯`.
* `ALC.IsWitnessedSet T S 𝒯`: `𝒯` consists of types all of which are witnessed in `𝒯`.
* `ALC.typeModel S 𝒯`: the interpretation whose elements are the types in `𝒯`.
* `ALC.typeOf I S x`: the type of the element `x` of `I`.

## Main results

* `ALC.mem_ext_typeModel`: in the model of a witnessed set, the type `t` is in the extension of
  `D ∈ S` iff `D ∈ t`.
* `ALC.satisfiableWrt_iff_exists_isWitnessedSet`: `C` is satisfiable with respect to `T` iff `C` is
  in some type of a witnessed set.

## Implementation notes

* Types contain all constructors of ALC directly; concepts are not brought into negation normal
  form. Therefore a type `t` requires a successor for each `∃r.D ∈ t` and for each `∀r.D ∉ t`.
* The set `S` is a parameter with the assumptions that it is closed and contains the concepts of
  interest, so that it can be computed in `ALC/Decidability.lean`.

## References

* F. Baader, I. Horrocks, C. Lutz, U. Sattler, *An Introduction to Description Logic*, Cambridge
  University Press (2017), Chapters 3 and 5.
-/

@[expose] public section

namespace ALC

open DL

universe u₁ u₂ u₃ v w

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {R : Type v} {Δ : Type w}

/-! ### Subconcepts -/

/-- The subconcepts of a concept, including the concept itself.
Baader et al. (2017), Chapter 3. -/
def Concept.subconcepts : Concept NC R NI → Set (Concept NC R NI)
  | .atom A => {.atom A}
  | .top => {⊤}
  | .bot => {⊥}
  | .not C => insert (∼C) C.subconcepts
  | .inf C D => insert (C ⊓ D) (C.subconcepts ∪ D.subconcepts)
  | .sup C D => insert (C ⊔ D) (C.subconcepts ∪ D.subconcepts)
  | .ex r C => insert (∃[r] C) C.subconcepts
  | .all r C => insert (∀[r] C) C.subconcepts

/-- The subconcepts of a TBox: those of the two sides of its axioms. -/
def subconcepts (T : TBox (Concept NC R NI)) : Set (Concept NC R NI) :=
  ⋃ g ∈ T, g.lhs.subconcepts ∪ g.rhs.subconcepts

/-- A concept is a subconcept of itself. -/
theorem Concept.self_mem_subconcepts (C : Concept NC R NI) : C ∈ C.subconcepts := by
  -- In each case of the definition, the concept itself is listed first.
  cases C with
  | atom | top | bot => exact Set.mem_singleton _
  | neg | inf | sup | ex | all => exact Set.mem_insert _ _

/-- The subconcepts of a subconcept of `C` are subconcepts of `C`. -/
theorem Concept.subconcepts_subset {C D : Concept NC R NI} (h : D ∈ C.subconcepts) :
    D.subconcepts ⊆ C.subconcepts := by
  -- Induction on `C`.
  induction C with
  -- A concept name, `⊤` or `⊥` is its only subconcept.
  | atom | top | bot => rw [Set.mem_singleton_iff.1 h]
  | neg C ih | ex r C ih | all r C ih =>
    -- With one part `C`: a subconcept is the concept itself or a subconcept of `C`.
    rcases h with rfl | h
    exacts [subset_rfl, (ih h).trans (Set.subset_insert _ _)]
  | inf C₁ C₂ ih₁ ih₂ | sup C₁ C₂ ih₁ ih₂ =>
    -- With two parts: a subconcept is the concept itself or a subconcept of one of the parts.
    rcases h with rfl | h | h
    exacts [subset_rfl, (ih₁ h).trans (Set.subset_union_left.trans (Set.subset_insert _ _)),
      (ih₂ h).trans (Set.subset_union_right.trans (Set.subset_insert _ _))]

/-- A concept has finitely many subconcepts. -/
theorem Concept.finite_subconcepts (C : Concept NC R NI) : C.subconcepts.Finite := by
  -- Induction on `C`: each constructor adds one subconcept to those of its parts.
  induction C with
  | atom | top | bot => exact Set.finite_singleton _
  | neg C ih | ex r C ih | all r C ih => exact ih.insert _
  | inf C D ihC ihD | sup C D ihC ihD => exact (ihC.union ihD).insert _

/-- A finite TBox has finitely many subconcepts. -/
theorem finite_subconcepts {T : TBox (Concept NC R NI)} (hT : T.Finite) : (subconcepts T).Finite :=
  -- Each of the finitely many axioms contributes finitely many.
  Set.Finite.biUnion hT fun g _ ↦ g.lhs.finite_subconcepts.union g.rhs.finite_subconcepts

/-- `S` is closed under subconcepts. -/
def IsClosed (S : Finset (Concept NC R NI)) : Prop := ∀ D ∈ S, D.subconcepts ⊆ S

/-- `S` contains both sides of every axiom of `T`. -/
def ContainsSides (T : TBox (Concept NC R NI)) (S : Finset (Concept NC R NI)) : Prop :=
  ∀ g ∈ T, g.lhs ∈ S ∧ g.rhs ∈ S

/-- The subconcepts of a concept `C` and a TBox `T` form a closed set. -/
theorem isClosed_of_coe_eq {T : TBox (Concept NC R NI)} {C : Concept NC R NI}
    {S : Finset (Concept NC R NI)} (hS : (S : Set _) = C.subconcepts ∪ subconcepts T) :
    IsClosed S := by
  -- Let `D` be in `S`; it is a subconcept of `C` or of one side of an axiom of `T`.
  intro D hD
  rw [hS]
  rcases (hS ▸ hD : D ∈ C.subconcepts ∪ subconcepts T) with h | h
  · exact (Concept.subconcepts_subset h).trans Set.subset_union_left
  · obtain ⟨g, hg, h⟩ := Set.mem_iUnion₂.1 h
    -- The subconcepts of `D` are subconcepts of the same side.
    exact fun E hE ↦ .inr (Set.mem_biUnion hg
      (h.imp (Concept.subconcepts_subset · hE) (Concept.subconcepts_subset · hE)))

/-- The subconcepts of a concept `C` and a TBox `T` contain the sides of the axioms of `T`. -/
theorem containsSides_of_coe_eq {T : TBox (Concept NC R NI)} {C : Concept NC R NI}
    {S : Finset (Concept NC R NI)} (hS : (S : Set _) = C.subconcepts ∪ subconcepts T) :
    ContainsSides T S := by
  -- Each side of an axiom is a subconcept of itself.
  intro g hg
  constructor <;> rw [← Finset.mem_coe, hS]
  exacts [.inr (Set.mem_biUnion hg (.inl g.lhs.self_mem_subconcepts)),
    .inr (Set.mem_biUnion hg (.inr g.rhs.self_mem_subconcepts))]

/-! ### Types -/

/-- The condition on a type `t` for the outermost constructor of a concept, if it is Boolean: `t`
contains the concept iff the concept is true when the concepts in `t` are true and all others
false. There is no condition for concept names and for restrictions. -/
def Concept.IsRespectedBy (t : Finset (Concept NC R NI)) : Concept NC R NI → Prop
  | .top => ⊤ ∈ t
  | .bot => ⊥ ∉ t
  | .not C => ∼C ∈ t ↔ C ∉ t
  | .inf C D => C ⊓ D ∈ t ↔ C ∈ t ∧ D ∈ t
  | .sup C D => C ⊔ D ∈ t ↔ C ∈ t ∨ D ∈ t
  | .atom _ | .ex _ _ | .all _ _ => True

/-- `t` is a type over `S` for the TBox `T`: a subset of `S` that respects the Boolean constructors
and the axioms of `T`. Baader et al. (2017), Chapter 5. -/
structure IsType (T : TBox (Concept NC R NI)) (S t : Finset (Concept NC R NI)) : Prop where
  /-- A type contains only concepts from `S`. -/
  subset : t ⊆ S
  /-- A type respects the Boolean constructors. -/
  respects : ∀ D ∈ S, D.IsRespectedBy t
  /-- A type respects the axioms: with the left-hand side it contains the right-hand side. -/
  axioms : ∀ g ∈ T, g.lhs ∈ t → g.rhs ∈ t

/-- The condition of a concept on the types `t` of an element and `t'` of its `r`-successor: if
`D ∈ t'` then `∃r.D ∈ t`, and if `∀r.D ∈ t` then `D ∈ t'`. There is no condition for the other
concepts. -/
def Concept.Allows (r : R) (t t' : Finset (Concept NC R NI)) : Concept NC R NI → Prop
  | .ex s D => s = r → D ∈ t' → ∃[s] D ∈ t
  | .all s D => s = r → ∀[s] D ∈ t → D ∈ t'
  | _ => True

/-- An element of type `t'` can be an `r`-successor of an element of type `t`: no restriction in `S`
forbids it. Baader et al. (2017), Chapter 5. -/
def Compatible (S : Finset (Concept NC R NI)) (r : R) (t t' : Finset (Concept NC R NI)) : Prop :=
  ∀ D ∈ S, D.Allows r t t'

/-- The condition of a concept on the successors of an element of type `t`, with types from `𝒯`:
for `∃r.D ∈ t` there is a compatible type that contains `D`, and for `∀r.D ∉ t` there is one that
does not contain `D`. There is no condition for the other concepts. -/
def Concept.HasWitness (S : Finset (Concept NC R NI)) (𝒯 : Finset (Finset (Concept NC R NI)))
    (t : Finset (Concept NC R NI)) : Concept NC R NI → Prop
  | .ex r D => ∃[r] D ∈ t → ∃ t' ∈ 𝒯, Compatible S r t t' ∧ D ∈ t'
  | .all r D => ∀[r] D ∉ t → ∃ t' ∈ 𝒯, Compatible S r t t' ∧ D ∉ t'
  | _ => True

/-- The type `t` is witnessed in `𝒯`: all successors it requires have types in `𝒯`.
Baader et al. (2017), Chapter 5 (types that are not bad). -/
def IsWitnessed (S : Finset (Concept NC R NI)) (𝒯 : Finset (Finset (Concept NC R NI)))
    (t : Finset (Concept NC R NI)) : Prop :=
  ∀ D ∈ S, D.HasWitness S 𝒯 t

/-- `𝒯` is a witnessed set of types: its members are types, and each is witnessed in `𝒯`. -/
def IsWitnessedSet (T : TBox (Concept NC R NI)) (S : Finset (Concept NC R NI))
    (𝒯 : Finset (Finset (Concept NC R NI))) : Prop :=
  ∀ t ∈ 𝒯, IsType T S t ∧ IsWitnessed S 𝒯 t

/-- A type that is witnessed in `𝒯` is witnessed in every larger set. -/
theorem IsWitnessed.mono {S : Finset (Concept NC R NI)}
    {𝒯 𝒯' : Finset (Finset (Concept NC R NI))} {t : Finset (Concept NC R NI)} (h : 𝒯 ⊆ 𝒯')
    (ht : IsWitnessed S 𝒯 t) : IsWitnessed S 𝒯' t := by
  -- Consider the condition of a concept `D ∈ S`.
  intro D hD
  have hw := ht D hD
  cases D with
  | ex r D =>
    -- The witness for `∃r.D` is also in the larger set.
    intro hmem
    obtain ⟨t', ht', hcomp⟩ := hw hmem
    exact ⟨t', h ht', hcomp⟩
  | all r D =>
    -- The same for the witness against `∀r.D`.
    intro hmem
    obtain ⟨t', ht', hcomp⟩ := hw hmem
    exact ⟨t', h ht', hcomp⟩
  -- The other concepts impose no condition.
  | atom | top | bot | neg | inf | sup => trivial

/-! ### From a witnessed set of types to a model -/

/-- The interpretation whose elements are the types in `𝒯`: a type is in the extension of the
concept names it contains, and `t'` is an `r`-successor of `t` if this is compatible. All individual
names denote the type `t₀`. The types are lifted to the universe over which satisfiability
quantifies. Baader et al. (2017), Chapter 5. -/
def typeModel (S : Finset (Concept NC NR NI)) (𝒯 : Finset (Finset (Concept NC NR NI))) (t₀ : 𝒯) :
    Interpretation NC NR NI (ULift.{u₃} 𝒯) where
  concept A := {t | .atom A ∈ t.down.val}
  role r t t' := Compatible S r t.down.val t'.down.val
  ind _ := ⟨t₀⟩

/-- In the model of a witnessed set of types, the type `t` is in the extension of a concept `D ∈ S`
iff `D ∈ t`. Baader et al. (2017), Chapter 5. -/
theorem mem_ext_typeModel {T : TBox (Concept NC NR NI)} {S : Finset (Concept NC NR NI)}
    {𝒯 : Finset (Finset (Concept NC NR NI))} (hS : IsClosed S) (h𝒯 : IsWitnessedSet T S 𝒯)
    (t₀ : 𝒯) {D : Concept NC NR NI} (hD : D ∈ S) (t : ULift.{u₃} 𝒯) :
    t ∈ D.ext (typeModel S 𝒯 t₀) ↔ D ∈ t.down.val := by
  -- Induction on `D`, for all types `t`. The parts of `D` are in `S`, since `S` is closed.
  induction D generalizing t with
  -- A concept name: this is the definition of the model.
  | atom A => exact Iff.rfl
  -- `⊤` is in every type, and `⊥` in none.
  | top => exact iff_of_true trivial ((h𝒯 _ t.down.property).1.respects _ hD)
  | bot => exact iff_of_false id ((h𝒯 _ t.down.property).1.respects _ hD)
  | neg C ih =>
    -- Negation: the type contains `¬C` iff it does not contain `C`.
    have hC : C ∈ S := hS _ hD (.inr C.self_mem_subconcepts)
    exact (not_congr (ih hC t)).trans ((h𝒯 _ t.down.property).1.respects _ hD).symm
  | inf C₁ C₂ ih₁ ih₂ =>
    -- Conjunction: the type contains `C₁ ⊓ C₂` iff it contains both.
    have hC₁ : C₁ ∈ S := hS _ hD (.inr (.inl C₁.self_mem_subconcepts))
    have hC₂ : C₂ ∈ S := hS _ hD (.inr (.inr C₂.self_mem_subconcepts))
    exact (and_congr (ih₁ hC₁ t) (ih₂ hC₂ t)).trans
      ((h𝒯 _ t.down.property).1.respects _ hD).symm
  | sup C₁ C₂ ih₁ ih₂ =>
    -- Disjunction: the type contains `C₁ ⊔ C₂` iff it contains one of them.
    have hC₁ : C₁ ∈ S := hS _ hD (.inr (.inl C₁.self_mem_subconcepts))
    have hC₂ : C₂ ∈ S := hS _ hD (.inr (.inr C₂.self_mem_subconcepts))
    exact (or_congr (ih₁ hC₁ t) (ih₂ hC₂ t)).trans
      ((h𝒯 _ t.down.property).1.respects _ hD).symm
  | ex r C ih =>
    have hC : C ∈ S := hS _ hD (.inr C.self_mem_subconcepts)
    constructor
    · -- (→) A successor contains `C`; compatibility puts `∃r.C` into `t`.
      rintro ⟨t', hcomp, ht'⟩
      exact hcomp _ hD rfl ((ih hC t').1 ht')
    · -- (←) `t` is witnessed: some compatible type contains `C`.
      intro hmem
      obtain ⟨t', ht', hcomp, hCt'⟩ := (h𝒯 _ t.down.property).2 _ hD hmem
      exact ⟨⟨⟨t', ht'⟩⟩, hcomp, (ih hC _).2 hCt'⟩
  | all r C ih =>
    have hC : C ∈ S := hS _ hD (.inr C.self_mem_subconcepts)
    constructor
    · -- (→) If `∀r.C` is not in `t`, some compatible type does not contain `C`, so `t` has a
      -- successor outside of the extension of `C`.
      intro hall
      by_contra hmem
      obtain ⟨t', ht', hcomp, hCt'⟩ := (h𝒯 _ t.down.property).2 _ hD hmem
      exact hCt' ((ih hC ⟨⟨t', ht'⟩⟩).1 (hall _ hcomp))
    · -- (←) Compatibility puts `C` into every successor of `t`.
      intro hmem t' hcomp
      exact (ih hC t').2 (hcomp _ hD rfl hmem)

/-- The interpretation of a witnessed set of types is a model of the TBox.
Baader et al. (2017), Chapter 5. -/
theorem typeModel_satisfies {T : TBox (Concept NC NR NI)} {S : Finset (Concept NC NR NI)}
    {𝒯 : Finset (Finset (Concept NC NR NI))} (hS : IsClosed S) (hTS : ContainsSides T S)
    (h𝒯 : IsWitnessedSet T S 𝒯) (t₀ : 𝒯) : typeModel S 𝒯 t₀ ⊨ T := by
  -- Let `g` be an axiom of `T` and `t` a type in the extension of its left-hand side.
  intro g hg t ht
  -- Then `t` contains the left-hand side, hence also the right-hand side.
  exact (mem_ext_typeModel hS h𝒯 t₀ (hTS g hg).2 t).2
    ((h𝒯 _ t.down.property).1.axioms g hg ((mem_ext_typeModel hS h𝒯 t₀ (hTS g hg).1 t).1 ht))

/-! ### From a model to a witnessed set of types -/

open scoped Classical in
/-- The type of the element `x` of `I`: the concepts of `S` whose extension contains `x`.
Baader et al. (2017), Chapter 5. -/
noncomputable def typeOf (I : Interpretation NC NR NI Δ) (S : Finset (Concept NC NR NI)) (x : Δ) :
    Finset (Concept NC NR NI) :=
  {D ∈ S | x ∈ D.ext I}

/-- For `D ∈ S`, the type of `x` contains `D` iff `x ∈ D^I`. -/
theorem mem_typeOf {I : Interpretation NC NR NI Δ} {S : Finset (Concept NC NR NI)} {x : Δ}
    {D : Concept NC NR NI} (hD : D ∈ S) : D ∈ typeOf I S x ↔ x ∈ D.ext I := by
  classical
  -- The other condition, `D ∈ S`, holds by assumption.
  rw [typeOf, Finset.mem_filter]
  exact and_iff_right hD

/-- In a model of `T`, the type of every element is a type for `T`. -/
theorem isType_typeOf {T : TBox (Concept NC NR NI)} {S : Finset (Concept NC NR NI)}
    (hS : IsClosed S) (hTS : ContainsSides T S) {I : Interpretation NC NR NI Δ} (hI : I ⊨ T)
    (x : Δ) : IsType T S (typeOf I S x) where
  -- It contains only concepts from `S` by definition.
  subset := by classical exact Finset.filter_subset _ _
  respects D hD := by
    -- The parts of `D` are in `S`, so membership in the type is membership in the extension, and
    -- extensions respect the Boolean constructors.
    cases D with
    | atom | ex | all => trivial
    | top => exact (mem_typeOf hD).2 trivial
    | bot => exact fun h ↦ (mem_typeOf hD).1 h
    | neg C =>
      exact (mem_typeOf hD).trans
        (not_congr (mem_typeOf (hS _ hD (.inr C.self_mem_subconcepts)))).symm
    | inf C₁ C₂ =>
      exact (mem_typeOf hD).trans
        (and_congr (mem_typeOf (hS _ hD (.inr (.inl C₁.self_mem_subconcepts))))
          (mem_typeOf (hS _ hD (.inr (.inr C₂.self_mem_subconcepts))))).symm
    | sup C₁ C₂ =>
      exact (mem_typeOf hD).trans
        (or_congr (mem_typeOf (hS _ hD (.inr (.inl C₁.self_mem_subconcepts))))
          (mem_typeOf (hS _ hD (.inr (.inr C₂.self_mem_subconcepts))))).symm
  -- The axioms of `T` hold in the model `I`.
  axioms g hg h :=
    (mem_typeOf (hTS g hg).2).2 (hI g hg ((mem_typeOf (hTS g hg).1).1 h))

/-- The type of an `r`-successor of `x` is compatible with the type of `x`. -/
theorem compatible_typeOf {S : Finset (Concept NC NR NI)} (hS : IsClosed S)
    {I : Interpretation NC NR NI Δ} {r : NR} {x y : Δ} (hxy : I.role r x y) :
    Compatible S r (typeOf I S x) (typeOf I S y) := by
  -- Consider the condition of a concept `D ∈ S`.
  intro D hD
  cases D with
  | ex s C =>
    -- If `y ∈ C^I`, then `x ∈ (∃r.C)^I`.
    rintro rfl h
    exact (mem_typeOf hD).2 ⟨y, hxy, (mem_typeOf (hS _ hD (.inr C.self_mem_subconcepts))).1 h⟩
  | all s C =>
    -- If `x ∈ (∀r.C)^I`, then `y ∈ C^I`.
    rintro rfl h
    exact (mem_typeOf (hS _ hD (.inr C.self_mem_subconcepts))).2 ((mem_typeOf hD).1 h y hxy)
  -- The other concepts impose no condition.
  | atom | top | bot | neg | inf | sup => trivial

open scoped Classical in
/-- The types of the elements of a model. -/
noncomputable def typesOf (I : Interpretation NC NR NI Δ) (S : Finset (Concept NC NR NI)) :
    Finset (Finset (Concept NC NR NI)) :=
  {t ∈ S.powerset | ∃ x, typeOf I S x = t}

/-- The type of every element belongs to the types of the model. -/
theorem typeOf_mem_typesOf (I : Interpretation NC NR NI Δ) (S : Finset (Concept NC NR NI))
    (x : Δ) : typeOf I S x ∈ typesOf I S := by
  -- It is a subset of `S` and the type of `x`.
  classical
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), x, rfl⟩

/-- The types of the elements of a model of `T` form a witnessed set.
Baader et al. (2017), Chapter 5. -/
theorem isWitnessedSet_typesOf {T : TBox (Concept NC NR NI)} {S : Finset (Concept NC NR NI)}
    (hS : IsClosed S) (hTS : ContainsSides T S) {I : Interpretation NC NR NI Δ} (hI : I ⊨ T) :
    IsWitnessedSet T S (typesOf I S) := by
  classical
  -- Consider the type of an element `x`.
  intro t ht
  obtain ⟨-, x, rfl⟩ := Finset.mem_filter.1 ht
  refine ⟨isType_typeOf hS hTS hI x, fun D hD ↦ ?_⟩
  cases D with
  | ex r C =>
    -- `x ∈ (∃r.C)^I` has an `r`-successor `y ∈ C^I`, whose type is the witness.
    intro h
    obtain ⟨y, hxy, hy⟩ := (mem_typeOf hD).1 h
    exact ⟨_, typeOf_mem_typesOf I S y, compatible_typeOf hS hxy,
      (mem_typeOf (hS _ hD (.inr C.self_mem_subconcepts))).2 hy⟩
  | all r C =>
    -- `x ∉ (∀r.C)^I` has an `r`-successor `y ∉ C^I`, whose type is the witness.
    intro h
    rw [mem_typeOf hD, Concept.mem_ext_all] at h
    push Not at h
    obtain ⟨y, hxy, hy⟩ := h
    exact ⟨_, typeOf_mem_typesOf I S y, compatible_typeOf hS hxy,
      fun hC ↦ hy ((mem_typeOf (hS _ hD (.inr C.self_mem_subconcepts))).1 hC)⟩
  -- The other concepts impose no condition.
  | atom | top | bot | neg | inf | sup => trivial

/-- Satisfiability by types: for a closed finite set `S` that contains `C` and the sides of the
axioms of `T`, the concept `C` is satisfiable with respect to `T` iff some witnessed set of types
over `S` has a member that contains `C`. Baader et al. (2017), Chapter 5. -/
theorem satisfiableWrt_iff_exists_isWitnessedSet {T : TBox (Concept NC NR NI)}
    {S : Finset (Concept NC NR NI)} (hS : IsClosed S) (hTS : ContainsSides T S)
    {C : Concept NC NR NI} (hC : C ∈ S) :
    SatisfiableWrt T C ↔ ∃ 𝒯, IsWitnessedSet T S 𝒯 ∧ ∃ t ∈ 𝒯, C ∈ t := by
  constructor
  · -- (→) Take the types of the elements of a model; the type of an element of `C^I` contains `C`.
    rintro ⟨Δ, I, hI, x, hx⟩
    exact ⟨typesOf I S, isWitnessedSet_typesOf hS hTS hI, typeOf I S x, typeOf_mem_typesOf I S x,
      (mem_typeOf hC).2 hx⟩
  · -- (←) Take the model of the types; the type containing `C` is in the extension of `C`.
    rintro ⟨𝒯, h𝒯, t, ht, hCt⟩
    exact ⟨ULift.{u₃} 𝒯, typeModel S 𝒯 ⟨t, ht⟩, typeModel_satisfies hS hTS h𝒯 _, ⟨⟨t, ht⟩⟩,
      (mem_ext_typeModel hS h𝒯 _ hC _).2 hCt⟩

end ALC

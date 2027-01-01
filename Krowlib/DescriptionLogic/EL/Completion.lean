/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.DescriptionLogic.EL.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

/-!
# Completion rules for EL

The completion rules derive subsumptions from an EL TBox in normal form. They are sound and
complete for subsumptions between basic concepts (concept names and `⊤`), and they derive at most
polynomially many facts. This is the mathematical core of the polynomial-time classification of EL
TBoxes. Baader, Brandt, Lutz (2005), Section 3, restricted from EL⁺⁺ to EL.

## Main definitions

* `EL.Concept.IsBasic C`: `C` is a concept name or `⊤`.
* `EL.IsNormal g`: the GCI `g` is in normal form.
* `EL.Derives T g`: the completion rules derive `g` from the TBox `T`.
* `EL.completionModel T`: the model of `T` whose elements are the basic concepts.
* `EL.basics T`, `EL.roles T`: the basic concepts and the role expressions of `T`.

## Main results

* `EL.Derives.entails`: the completion rules are sound, for every TBox.
* `EL.derives_of_entails`: they are complete for TBoxes in normal form.
* `EL.derives_iff_entails`: both directions together.
* `EL.encard_derives_le`: from a finite TBox in normal form with `n` basic concepts and `m` role
  expressions, the rules derive at most `n² · (m + 1)` facts about its basic concepts.

## Implementation notes

* The algorithm is given by its rules as an inductive predicate, not as an executable function. A
  derived fact is a GCI `A ⊑ B` or `A ⊑ ∃r.B`; in the literature these are the entries `B ∈ S(A)`
  and `(A, B) ∈ R(r)` of the completion sets.
* The rule of the literature for an axiom `A' ⊑ ∃r.B` is an instance of `Derives.sub`, whose
  right-hand side `E` may be an existential restriction.
* Polynomial running time is not formalized. Informally, each rule application adds one of the at
  most `n² · (m + 1)` facts, and whether a rule applies can be checked in polynomial time.
* Arbitrary EL TBoxes are translated into normal form in `EL/Normalization.lean`.

## References

* F. Baader, S. Brandt, C. Lutz, *Pushing the EL envelope*, IJCAI 2005.
-/

@[expose] public section

namespace EL

open DL

universe u₁ u₂ u₃ v

variable {NC : Type u₁} {NR : Type u₂} {NI : Type u₃} {R : Type v}

/-! ### Normal form -/

/-- A basic concept: a concept name or `⊤`. Baader, Brandt, Lutz (2005), Section 3
(the set `BC`).

Deviation: the paper also counts nominals as basic concepts, which EL does not have. -/
def Concept.IsBasic : Concept NC R NI → Prop
  | .atom _ => True
  | .top => True
  -- Conjunctions and existential restrictions are not basic.
  | _ => False

/-- Concept names are basic. -/
@[simp] theorem Concept.isBasic_atom (A : NC) : (atom A : Concept NC R NI).IsBasic :=
  -- Holds by definition of `IsBasic`.
  trivial

/-- `⊤` is basic. -/
@[simp] theorem Concept.isBasic_top : (⊤ : Concept NC R NI).IsBasic :=
  -- Holds by definition of `IsBasic`.
  trivial

/-- The GCIs in normal form. Baader, Brandt, Lutz (2005), Section 3 (normal form, item 1).

Deviation: `⊥` is not allowed on the right-hand side, since EL does not have it. -/
inductive IsNormal : GCI (Concept NC R NI) → Prop where
  /-- `A ⊑ B` for basic concepts `A`, `B`. -/
  | basic {A B : Concept NC R NI} (hA : A.IsBasic) (hB : B.IsBasic) : IsNormal (A ⊑ B)
  /-- `A₁ ⊓ A₂ ⊑ B` for basic concepts `A₁`, `A₂`, `B`. -/
  | inf {A₁ A₂ B : Concept NC R NI} (hA₁ : A₁.IsBasic) (hA₂ : A₂.IsBasic) (hB : B.IsBasic) :
      IsNormal (A₁ ⊓ A₂ ⊑ B)
  /-- `A ⊑ ∃r.B` for basic concepts `A`, `B`. -/
  | exRight {A B : Concept NC R NI} (r : R) (hA : A.IsBasic) (hB : B.IsBasic) :
      IsNormal (A ⊑ ∃[r] B)
  /-- `∃r.A ⊑ B` for basic concepts `A`, `B`. -/
  | exLeft {A B : Concept NC R NI} (r : R) (hA : A.IsBasic) (hB : B.IsBasic) :
      IsNormal (∃[r] A ⊑ B)

/-! ### The completion rules -/

/-- The completion rules: `Derives T g` means that the GCI `g`, of the form `A ⊑ B` or `A ⊑ ∃r.B`,
is derivable from the TBox `T`. Baader, Brandt, Lutz (2005), Table 2: `refl` and `top` are the
initialization of `S`, `sub` is CR1 and CR3, `inf` is CR2, and `ex` is CR4. The other rules of the
table concern constructors that EL does not have.

Deviation: the rules are stated for arbitrary TBoxes; for TBoxes in normal form they derive only
GCIs of the two forms. -/
inductive Derives (T : TBox (Concept NC R NI)) : GCI (Concept NC R NI) → Prop where
  /-- Initialization: `A ⊑ A`. -/
  | refl {A : Concept NC R NI} (hA : A.IsBasic) : Derives T (A ⊑ A)
  /-- Initialization: `A ⊑ ⊤`. -/
  | top {A : Concept NC R NI} (hA : A.IsBasic) : Derives T (A ⊑ ⊤)
  /-- From `A ⊑ A'` and an axiom `A' ⊑ E`, with `E` basic or `∃r.B`, derive `A ⊑ E`. -/
  | sub {A A' E : Concept NC R NI} (h : Derives T (A ⊑ A')) (hT : A' ⊑ E ∈ T) : Derives T (A ⊑ E)
  /-- From `A ⊑ A₁`, `A ⊑ A₂` and an axiom `A₁ ⊓ A₂ ⊑ B` derive `A ⊑ B`. -/
  | inf {A A₁ A₂ B : Concept NC R NI} (h₁ : Derives T (A ⊑ A₁)) (h₂ : Derives T (A ⊑ A₂))
      (hT : A₁ ⊓ A₂ ⊑ B ∈ T) : Derives T (A ⊑ B)
  /-- From `A ⊑ ∃r.B`, `B ⊑ B'` and an axiom `∃r.B' ⊑ A'` derive `A ⊑ A'`. -/
  | ex {A B B' A' : Concept NC R NI} {r : R} (h₁ : Derives T (A ⊑ ∃[r] B))
      (h₂ : Derives T (B ⊑ B')) (hT : ∃[r] B' ⊑ A' ∈ T) : Derives T (A ⊑ A')

/-! ### Soundness -/

/-- Soundness: the completion rules derive only GCIs that the TBox entails.
Baader, Brandt, Lutz (2005), Lemma 3 (if-direction).

Deviation: for arbitrary TBoxes, and for all derived GCIs; these are the invariants (I1) and (I2) of
the source. -/
theorem Derives.entails [RoleLanguage R NR] {T : TBox (Concept NC R NI)}
    {g : GCI (Concept NC R NI)} (h : Derives T g) : T ⊫ g := by
  -- Induction on the derivation.
  induction h with
  -- Initialization: `A ⊑ A` and `A ⊑ ⊤` hold in every interpretation.
  | refl hA => exact entails_gci_refl T _
  | top hA => exact fun _ _ _ _ _ _ ↦ trivial
  -- Axiom `A' ⊑ E`: subsumption is transitive.
  | sub h hT ih => exact entails_gci_trans ih (Entails.of_mem hT)
  | inf h₁ h₂ hT ih₁ ih₂ =>
    -- Axiom `A₁ ⊓ A₂ ⊑ B`: an element of `A^I` is in `A₁^I` and in `A₂^I`, hence in `B^I`.
    intro Δ _ I hI x hx
    exact hI _ hT ⟨ih₁ Δ I hI hx, ih₂ Δ I hI hx⟩
  | ex h₁ h₂ hT ih₁ ih₂ =>
    -- Axiom `∃r.B' ⊑ A'`: an element of `A^I` has an `r`-successor `y` in `B^I`.
    intro Δ _ I hI x hx
    obtain ⟨y, hxy, hy⟩ := ih₁ Δ I hI hx
    -- Since `y` is also in `B'^I`, the axiom puts the element into `A'^I`.
    exact hI _ hT ⟨y, hxy, ih₂ Δ I hI hy⟩

/-! ### Completeness -/

/-- The model of `T` built from the derivable facts: its elements are the basic concepts, `A` is in
the concept name `X` iff `A ⊑ X` is derivable, and `B` is an `r`-successor of `A` iff `A ⊑ ∃r.B` is
derivable. Baader, Brandt, Lutz (2005), proof of Lemma 3.

Deviation: the elements are all basic concepts, not only those that occur in `T` and are reachable
from the left-hand side of the subsumption in question. They are lifted to
the universe over which entailment quantifies. Individual names do not occur in TBoxes; they all
denote `⊤`. -/
def completionModel (T : TBox (Concept NC NR NI)) :
    Interpretation NC NR NI (ULift.{u₃} {A : Concept NC NR NI // A.IsBasic}) where
  concept X := {A | Derives T (A.down.val ⊑ .atom X)}
  role r A B := Derives T (A.down.val ⊑ ∃[r] B.down.val)
  ind _ := ⟨⟨⊤, trivial⟩⟩

/-- In the completion model, `A` is in the extension of a basic concept `B` iff `A ⊑ B` is
derivable. -/
theorem mem_ext_completionModel {T : TBox (Concept NC NR NI)} {B : Concept NC NR NI}
    (hB : B.IsBasic) (A : ULift.{u₃} {A : Concept NC NR NI // A.IsBasic}) :
    A ∈ B.ext (completionModel T) ↔ Derives T (A.down.val ⊑ B) := by
  -- Distinguish the form of `B`.
  cases B with
  -- A concept name: this is the definition of the model.
  | atom X => exact Iff.rfl
  -- `⊤`: every element is in `⊤^I`, and `A ⊑ ⊤` is derivable by initialization.
  | top => exact iff_of_true trivial (.top A.down.property)
  -- Conjunctions and existential restrictions are not basic.
  | inf | ex => exact hB.elim

/-- The completion model of a TBox in normal form is a model of the TBox.
Baader, Brandt, Lutz (2005), proof of Lemma 3. -/
theorem completionModel_satisfies {T : TBox (Concept NC NR NI)} (hT : ∀ g ∈ T, IsNormal g) :
    completionModel T ⊨ T := by
  -- Let `g` be an axiom of `T` and `x` an element in the extension of its left-hand side.
  intro g hg x hx
  -- Distinguish the normal form of `g`.
  cases hT g hg with
  | basic hA hB =>
    -- `A ⊑ B`: `x ⊑ A` is derivable, and the axiom gives `x ⊑ B`.
    exact (mem_ext_completionModel hB x).2 (.sub ((mem_ext_completionModel hA x).1 hx) hg)
  | inf hA₁ hA₂ hB =>
    -- `A₁ ⊓ A₂ ⊑ B`: `x ⊑ A₁` and `x ⊑ A₂` are derivable, and the axiom gives `x ⊑ B`.
    exact (mem_ext_completionModel hB x).2
      (.inf ((mem_ext_completionModel hA₁ x).1 hx.1) ((mem_ext_completionModel hA₂ x).1 hx.2) hg)
  | @exRight A B r hA hB =>
    -- `A ⊑ ∃r.B`: the axiom gives `x ⊑ ∃r.B`, so the element `B` is an `r`-successor of `x`. It is
    -- in the extension of `B`, since `B ⊑ B` is derivable.
    exact ⟨⟨⟨B, hB⟩⟩, .sub ((mem_ext_completionModel hA x).1 hx) hg,
      (mem_ext_completionModel hB _).2 (.refl hB)⟩
  | exLeft r hA hB =>
    -- `∃r.A ⊑ B`: `x` has an `r`-successor `y` in the extension of `A`, so `x ⊑ ∃r.y` and `y ⊑ A`
    -- are derivable, and the axiom gives `x ⊑ B`.
    obtain ⟨y, hxy, hy⟩ := hx
    exact (mem_ext_completionModel hB x).2 (.ex hxy ((mem_ext_completionModel hA y).1 hy) hg)

/-- Completeness: if a TBox in normal form entails `A ⊑ B` for basic concepts `A`, `B`, then the
completion rules derive it. Baader, Brandt, Lutz (2005), Lemma 3 (only-if-direction).

Deviation: `A` and `B` may be `⊤` and need not occur in `T`, and `T` may be infinite. The source
shows the contrapositive; here the same model is used directly. -/
theorem derives_of_entails {T : TBox (Concept NC NR NI)} (hT : ∀ g ∈ T, IsNormal g)
    {A B : Concept NC NR NI} (hA : A.IsBasic) (hB : B.IsBasic) (h : T ⊫ A ⊑ B) :
    Derives T (A ⊑ B) := by
  -- The domain of the completion model is nonempty: it contains `A`.
  have : Nonempty (ULift.{u₃} {A : Concept NC NR NI // A.IsBasic}) := ⟨⟨⟨A, hA⟩⟩⟩
  -- The element `A` is in the extension of `A`, since `A ⊑ A` is derivable.
  have hmem : ⟨⟨A, hA⟩⟩ ∈ A.ext (completionModel T) := (mem_ext_completionModel hA _).2 (.refl hA)
  -- The completion model is a model of `T`, so the element `A` is also in the extension of `B`,
  -- which means that `A ⊑ B` is derivable.
  exact (mem_ext_completionModel hB _).1 (h _ _ (completionModel_satisfies hT) hmem)

/-- For TBoxes in normal form, the completion rules derive exactly the entailed subsumptions
between basic concepts. Baader, Brandt, Lutz (2005), Lemma 3.

Deviation: see `derives_of_entails`. The cases of the lemma for `⊥` and nominals do not arise. -/
theorem derives_iff_entails {T : TBox (Concept NC NR NI)} (hT : ∀ g ∈ T, IsNormal g)
    {A B : Concept NC NR NI} (hA : A.IsBasic) (hB : B.IsBasic) :
    Derives T (A ⊑ B) ↔ T ⊫ A ⊑ B :=
  -- The two directions are soundness and completeness.
  ⟨Derives.entails, derives_of_entails hT hA hB⟩

/-! ### The size of the completion -/

/-- The concept names occurring in a concept. -/
def Concept.conceptNames : Concept NC R NI → Set NC
  | .atom A => {A}
  | .top => ∅
  | .inf C D => C.conceptNames ∪ D.conceptNames
  | .ex _ C => C.conceptNames

/-- The role expressions occurring in a concept. -/
def Concept.roles : Concept NC R NI → Set R
  | .atom _ => ∅
  | .top => ∅
  | .inf C D => C.roles ∪ D.roles
  | .ex r C => insert r C.roles

/-- A concept contains finitely many concept names. -/
theorem Concept.finite_conceptNames (C : Concept NC R NI) : C.conceptNames.Finite := by
  -- Induction on `C`.
  induction C with
  -- A concept name contains itself only, and `⊤` contains none.
  | atom A => exact Set.finite_singleton A
  | top => exact Set.finite_empty
  -- Conjunction: the union of two finite sets is finite.
  | inf C D ihC ihD => exact ihC.union ihD
  -- Existential restriction: the concept names are those of `C`.
  | ex r C ih => exact ih

/-- A concept contains finitely many role expressions. -/
theorem Concept.finite_roles (C : Concept NC R NI) : C.roles.Finite := by
  -- Induction on `C`.
  induction C with
  -- Basic concepts contain no role expression.
  | atom | top => exact Set.finite_empty
  -- Conjunction: the union of two finite sets is finite.
  | inf C D ihC ihD => exact ihC.union ihD
  -- Existential restriction: one more role expression than in `C`.
  | ex r C ih => exact ih.insert r

/-- The basic concepts of a TBox: `⊤` and the concept names occurring in it.
Baader, Brandt, Lutz (2005), Section 3 (the set `BC`). -/
def basics (T : TBox (Concept NC R NI)) : Set (Concept NC R NI) :=
  insert ⊤ (Concept.atom '' ⋃ g ∈ T, g.lhs.conceptNames ∪ g.rhs.conceptNames)

/-- The role expressions occurring in a TBox. -/
def roles (T : TBox (Concept NC R NI)) : Set R := ⋃ g ∈ T, g.lhs.roles ∪ g.rhs.roles

/-- A finite TBox has finitely many basic concepts. -/
theorem finite_basics {T : TBox (Concept NC R NI)} (hT : T.Finite) : (basics T).Finite :=
  -- They are `⊤` and the names from the finitely many axioms, each of which contains finitely many.
  ((Set.Finite.biUnion hT fun g _ ↦
    g.lhs.finite_conceptNames.union g.rhs.finite_conceptNames).image _).insert _

/-- A finite TBox contains finitely many role expressions. -/
theorem finite_roles {T : TBox (Concept NC R NI)} (hT : T.Finite) : (roles T).Finite :=
  -- Each of the finitely many axioms contains finitely many.
  Set.Finite.biUnion hT fun g _ ↦ g.lhs.finite_roles.union g.rhs.finite_roles

/-- The possible right-hand sides of the facts derived from `T`: a basic concept `B` of `T`, or
`∃r.B` for a role expression `r` and a basic concept `B` of `T`. -/
def consequents (T : TBox (Concept NC R NI)) : Set (Concept NC R NI) :=
  basics T ∪ (fun p : R × Concept NC R NI ↦ ∃[p.1] p.2) '' (roles T ×ˢ basics T)

/-- A basic concept whose names occur on the right-hand side of an axiom of `T` is a basic concept
of `T`. -/
theorem mem_basics_of_rhs {T : TBox (Concept NC R NI)} {g : GCI (Concept NC R NI)} (hg : g ∈ T)
    {B : Concept NC R NI} (hB : B.IsBasic) (hBg : B.conceptNames ⊆ g.rhs.conceptNames) :
    B ∈ basics T := by
  -- Distinguish the form of `B`.
  cases B with
  -- A concept name: it occurs in the axiom `g`.
  | atom X => exact .inr ⟨X, Set.mem_biUnion hg (.inr (hBg rfl)), rfl⟩
  -- `⊤` is a basic concept of every TBox.
  | top => exact .inl rfl
  -- Conjunctions and existential restrictions are not basic.
  | inf | ex => exact hB.elim

/-- The right-hand side of an axiom in normal form is among the `consequents` of the TBox. -/
theorem rhs_mem_consequents {T : TBox (Concept NC R NI)} (hT : ∀ g ∈ T, IsNormal g)
    {g : GCI (Concept NC R NI)} (hg : g ∈ T) : g.rhs ∈ consequents T := by
  -- Distinguish the normal form of `g`.
  cases hT g hg with
  -- In three of the forms, the right-hand side is a basic concept `B`.
  | basic _ hB | inf _ _ hB | exLeft _ _ hB => exact .inl (mem_basics_of_rhs hg hB subset_rfl)
  -- `A ⊑ ∃r.B`: the role expression `r` and the basic concept `B` both occur in `T`.
  | @exRight A B r _ hB =>
    exact .inr ⟨(r, B), ⟨Set.mem_biUnion hg (.inr (Set.mem_insert _ _)),
      mem_basics_of_rhs hg hB subset_rfl⟩, rfl⟩

/-- Every fact derived from a TBox in normal form about one of its basic concepts has its right-hand
side among the `consequents` of the TBox. -/
theorem Derives.rhs_mem_consequents {T : TBox (Concept NC R NI)} (hT : ∀ g ∈ T, IsNormal g)
    {g : GCI (Concept NC R NI)} (h : Derives T g) (hg : g.lhs ∈ basics T) :
    g.rhs ∈ consequents T := by
  -- Distinguish the last rule of the derivation.
  cases h with
  -- `A ⊑ A`: the right-hand side is the left-hand side, a basic concept of `T`.
  | refl => exact .inl hg
  -- `A ⊑ ⊤`: `⊤` is a basic concept of every TBox.
  | top => exact .inl (.inl rfl)
  -- The other rules take the right-hand side from an axiom of `T`.
  | sub _ hax | inf _ _ hax | ex _ _ hax => exact (EL.rhs_mem_consequents hT hax :)

/-- For `n` basic concepts and `m` role expressions, there are at most `n + m · n` possible
right-hand sides. -/
theorem ncard_consequents_le {T : TBox (Concept NC R NI)} (hfin : T.Finite) :
    (consequents T).ncard ≤ (basics T).ncard + (roles T).ncard * (basics T).ncard := by
  -- The two parts are the `n` basic concepts and the existential restrictions.
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  -- There are at most as many existential restrictions as pairs `(r, B)`, which are `m · n`.
  exact (Set.ncard_image_le ((finite_roles hfin).prod (finite_basics hfin))).trans Set.ncard_prod.le

/-- The polynomial bound: from a finite TBox in normal form with `n` basic concepts and `m` role
expressions, the completion rules derive at most `n² · (m + 1)` facts about the basic concepts of
the TBox. Baader, Brandt, Lutz (2005), Lemma 2.

Deviation: the source states that the rules can be applied only polynomially often and that each
application takes polynomial time. Here the number of derived facts is bounded, explicitly; running
time is not formalized. -/
theorem encard_derives_le {T : TBox (Concept NC R NI)} (hfin : T.Finite)
    (hT : ∀ g ∈ T, IsNormal g) :
    {g | Derives T g ∧ g.lhs ∈ basics T}.encard ≤
      (((basics T).ncard ^ 2 * ((roles T).ncard + 1) : ℕ) : ℕ∞) := by
  -- There are finitely many possible right-hand sides.
  have hcons : (consequents T).Finite :=
    (finite_basics hfin).union (((finite_roles hfin).prod (finite_basics hfin)).image _)
  -- So there are finitely many pairs of a basic concept of `T` and a possible right-hand side.
  have hprod := (finite_basics hfin).prod hcons
  -- Every fact `A ⊑ E` counted here comes from such a pair `(A, E)`.
  have hsub : {g | Derives T g ∧ g.lhs ∈ basics T} ⊆
      (fun p : Concept NC R NI × Concept NC R NI ↦ p.1 ⊑ p.2) '' (basics T ×ˢ consequents T) :=
    fun g ⟨hg, hlhs⟩ ↦ ⟨(g.lhs, g.rhs), ⟨hlhs, hg.rhs_mem_consequents hT hlhs⟩, rfl⟩
  -- Pass from the facts to the pairs, whose number is finite.
  refine (Set.encard_le_encard hsub).trans ?_
  rw [← (hprod.image _).cast_ncard_eq, Nat.cast_le]
  -- There are `n` left-hand sides and at most `n + m · n` right-hand sides.
  calc _ ≤ (basics T ×ˢ consequents T).ncard := Set.ncard_image_le hprod
    _ = (basics T).ncard * (consequents T).ncard := Set.ncard_prod
    _ ≤ (basics T).ncard * ((basics T).ncard + (roles T).ncard * (basics T).ncard) :=
      Nat.mul_le_mul_left _ (ncard_consequents_le hfin)
    -- The product is `n · (n + m · n) = n² · (m + 1)`.
    _ = _ := by ring

end EL

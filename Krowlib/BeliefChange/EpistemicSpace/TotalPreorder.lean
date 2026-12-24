/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Insert

/-!
# Total preorders and their minimal elements

Total preorders on interpretations represent how plausible an agent considers them. This file
collects what the representation theorems for belief change operators need about them.

## Main definitions

* `TotalPreorder Ω`: a total and transitive relation on `Ω`.
* `TotalPreorder.min r N`: the elements of `N` that are minimal with respect to `r`.
* `TotalPreorder.ofChoice`: the total preorder determined by a choice function.

## Main results

* `TotalPreorder.min_ofChoice`: a choice function that is successful and coherent selects the
  minimal elements of a total preorder. This is the combinatorial core of the representation
  theorems for revision and contraction.

## Implementation notes

* `TotalPreorder` bundles the relation, instead of using Mathlib's class `Preorder` on `Ω`, since a
  faithful assignment has a different preorder on the same set `Ω` for each epistemic state.

## References

* H. Katsuno, A. O. Mendelzon, *Propositional knowledge base revision and minimal change*,
  Artificial Intelligence 52 (1991).
* A. Darwiche, J. Pearl, *On the logic of iterated belief revision*, Artificial Intelligence 89
  (1997).
-/

@[expose] public section

/-- A total preorder on `Ω`. Reflexivity follows from totality. -/
structure TotalPreorder (Ω : Type*) where
  /-- `r.le a b`: `a` is at least as plausible as `b`, written `a ≤ b`. -/
  le : Ω → Ω → Prop
  /-- Any two elements are comparable. -/
  total : ∀ a b, le a b ∨ le b a
  /-- The relation is transitive. -/
  trans : ∀ {a b c}, le a b → le b c → le a c

namespace TotalPreorder

variable {Ω : Type*} (r : TotalPreorder Ω) {N N' : Set Ω} {a b : Ω}

/-- The strict part of the preorder: `a < b` if `a ≤ b` and not `b ≤ a`. -/
def lt (a b : Ω) : Prop := r.le a b ∧ ¬r.le b a

/-- The minimal elements of `N`, written `min(N, ≤)`: those to which no element of `N` is strictly
smaller. -/
def min (N : Set Ω) : Set Ω := {a | a ∈ N ∧ ¬∃ b ∈ N, r.lt b a}

variable {r}

/-- In a total preorder, `a < b` iff not `b ≤ a`. -/
theorem lt_iff_not_le : r.lt a b ↔ ¬r.le b a :=
  -- By totality, `a ≤ b` follows if `b ≤ a` fails.
  ⟨And.right, fun h ↦ ⟨(r.total a b).resolve_right h, h⟩⟩

/-- A total preorder is reflexive. -/
theorem le_refl (a : Ω) : r.le a a :=
  -- Compare `a` with itself.
  (r.total a a).elim id id

/-- In a total preorder, an element of `N` is minimal iff it is below all elements of `N`. -/
theorem mem_min : a ∈ r.min N ↔ a ∈ N ∧ ∀ b ∈ N, r.le a b := by
  -- "No `b` is strictly smaller" means `a ≤ b` for all `b`, by totality.
  simp only [min, Set.mem_ofPred_eq, lt_iff_not_le, not_exists, not_and, not_not]

/-- Minimal elements of `N` are elements of `N`. -/
theorem min_subset : r.min N ⊆ N :=
  -- By definition of `min`.
  fun _ h ↦ h.1

/-- `a` is minimal in `{a, b}` iff `a ≤ b`. Used to recover the preorder from its minimal
elements. -/
theorem mem_min_pair : a ∈ r.min {a, b} ↔ r.le a b := by
  -- `a` is an element of `{a, b}`, and `a ≤ a` holds by reflexivity.
  simp [mem_min, le_refl]

/-- The minimal elements of `N` only depend on the preorder within `N`. -/
theorem min_congr {r' : TotalPreorder Ω} (h : ∀ a ∈ N, ∀ b ∈ N, r.le a b ↔ r'.le a b) :
    r.min N = r'.min N := by
  -- Minimality compares elements of `N` only.
  ext a
  rw [mem_min, mem_min]
  exact and_congr_right fun ha ↦ forall₂_congr fun b hb ↦ h a ha b hb

/-- An element of `N'` that is minimal in a larger set `N` is minimal in `N'`. -/
theorem mem_min_of_subset (h : N' ⊆ N) (ha : a ∈ r.min N) (ha' : a ∈ N') : a ∈ r.min N' :=
  -- `a` is below all elements of `N`, in particular those of `N'`.
  mem_min.2 ⟨ha', fun b hb ↦ (mem_min.1 ha).2 b (h hb)⟩

/-- If some element of `N' ⊆ N` is minimal in `N`, then all minimal elements of `N'` are. -/
theorem min_subset_min (h : N' ⊆ N) (ha : a ∈ r.min N) (ha' : a ∈ N') : r.min N' ⊆ r.min N :=
  -- A minimal `b` in `N'` satisfies `b ≤ a`, and `a` is below all elements of `N`.
  fun _ hb ↦ mem_min.2 ⟨h hb.1, fun c hc ↦
    r.trans ((mem_min.1 hb).2 a ha') ((mem_min.1 ha).2 c hc)⟩

/-- A nonempty subset of a finite set has minimal elements. -/
theorem min_nonempty [Finite Ω] (hN : N.Nonempty) : (r.min N).Nonempty := by
  -- Induction on the finite set `N`.
  induction N, N.toFinite using Set.Finite.induction_on with
  -- The empty set is excluded by assumption.
  | empty => exact absurd hN Set.not_nonempty_empty
  | @insert a N _ _ ih =>
    rcases N.eq_empty_or_nonempty with rfl | hne
    · -- `N = {a}`: then `a` is minimal.
      exact ⟨a, by simp [mem_min, le_refl]⟩
    -- Otherwise let `b` be minimal in `N`, and compare it with the new element `a`.
    obtain ⟨b, hb⟩ := ih hne
    rcases r.total a b with hab | hba
    · -- `a ≤ b`: then `a` is below `b` and hence below all elements of `N`.
      refine ⟨a, mem_min.2 ⟨Set.mem_insert a N, ?_⟩⟩
      rintro c (rfl | hc)
      · exact le_refl c
      · exact r.trans hab ((mem_min.1 hb).2 c hc)
    · -- `b ≤ a`: then `b` stays minimal.
      refine ⟨b, mem_min.2 ⟨Set.mem_insert_of_mem a hb.1, ?_⟩⟩
      rintro c (rfl | hc)
      · exact hba
      · exact (mem_min.1 hb).2 c hc

/-! ### Total preorders from choice functions -/

/-- The total preorder of a choice function `f`, which selects elements `f N ⊆ N` from each set
`N`: `a ≤ b` iff `a` is selected from `{a, b}`. The assumptions say that something is selected from
every nonempty set, and that the choices from a set `N` and from a subset `N'` agree if something in
`N'` is selected from `N`. The construction and the proof of transitivity are those in Katsuno,
Mendelzon (1991), Theorem 3.3, and Darwiche, Pearl (1997), Theorem 9.

Deviation: there, `f N` is the set of models after a revision by a formula with the models `N`. The
argument is separated from revision here, since it also applies to contraction. -/
def ofChoice (f : Set Ω → Set Ω) (hsub : ∀ N, f N ⊆ N)
    (hne : ∀ N, N.Nonempty → (f N).Nonempty)
    (hinter : ∀ N N', N' ⊆ N → (f N ∩ N').Nonempty → f N' = f N ∩ N') : TotalPreorder Ω where
  le a b := a ∈ f {a, b}
  total a b := by
    -- Something is selected from `{a, b}`, and it is `a` or `b`.
    obtain ⟨c, hc⟩ := hne {a, b} (Set.insert_nonempty a {b})
    rcases hsub _ hc with rfl | rfl
    · exact .inl hc
    · exact .inr (Set.pair_comm a c ▸ hc)
  trans {a b c} hab hbc := by
    -- The choice from a two-element subset of `{a, b, c}` that contains a selected element.
    have key : ∀ x ∈ f {a, b, c}, ∀ N' ⊆ {a, b, c}, x ∈ N' → f N' = f {a, b, c} ∩ N' :=
      fun x hx N' hN' hxN' ↦ hinter _ _ hN' ⟨x, hx, hxN'⟩
    -- If `b` is selected from `{a, b, c}`, then so is `a`, since it is selected from `{a, b}`.
    have hba : b ∈ f {a, b, c} → a ∈ f {a, b, c} := fun hb ↦ by
      rw [key b hb {a, b} (by grind) (by simp)] at hab
      exact hab.1
    -- If `c` is selected from `{a, b, c}`, then so is `b`, since it is selected from `{b, c}`.
    have hcb : c ∈ f {a, b, c} → b ∈ f {a, b, c} := fun hc ↦ by
      rw [key c hc {b, c} (by grind) (by simp)] at hbc
      exact hbc.1
    -- Something is selected from `{a, b, c}`, so in all cases `a` is.
    have ha : a ∈ f {a, b, c} := by
      obtain ⟨d, hd⟩ := hne {a, b, c} (Set.insert_nonempty a _)
      rcases hsub _ hd with rfl | rfl | rfl
      · exact hd
      · exact hba hd
      · exact hba (hcb hd)
    -- Hence `a` is selected from `{a, c}`.
    rw [key a ha {a, c} (by grind) (by simp)]
    exact ⟨ha, by simp⟩

/-- The choice function selects the minimal elements of its total preorder. -/
theorem min_ofChoice {f : Set Ω → Set Ω} (hsub : ∀ N, f N ⊆ N)
    (hne : ∀ N, N.Nonempty → (f N).Nonempty)
    (hinter : ∀ N N', N' ⊆ N → (f N ∩ N').Nonempty → f N' = f N ∩ N') (N : Set Ω) :
    (ofChoice f hsub hne hinter).min N = f N := by
  ext a
  rw [mem_min]
  constructor
  · -- "⊆": let `a` be selected from `{a, b}` for all `b ∈ N`. Take a `b` selected from `N`. The
    -- choices from `N` and `{a, b}` agree, so `a` is selected from `N`.
    rintro ⟨haN, hle⟩
    obtain ⟨b, hb⟩ := hne N ⟨a, haN⟩
    have hab : a ∈ f {a, b} := hle b (hsub N hb)
    rw [hinter N {a, b} (Set.insert_subset haN (Set.singleton_subset_iff.2 (hsub N hb)))
      ⟨b, hb, by simp⟩] at hab
    exact hab.1
  · -- "⊇": if `a` is selected from `N`, then also from each `{a, b}` with `b ∈ N`.
    refine fun ha ↦ ⟨hsub N ha, fun b hb ↦ ?_⟩
    change a ∈ f {a, b}
    rw [hinter N {a, b} (Set.insert_subset (hsub N ha) (Set.singleton_subset_iff.2 hb))
      ⟨a, ha, by simp⟩]
    exact ⟨ha, by simp⟩

end TotalPreorder

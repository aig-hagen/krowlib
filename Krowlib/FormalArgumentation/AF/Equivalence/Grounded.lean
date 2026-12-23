/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Equivalence.Standard
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Strong equivalence under grounded semantics and for strongly admissible sets

An attack from `a` to a different, self-attacking argument `b` never matters for the grounded
extension if `a` attacks itself or is attacked by `b`, no matter how the framework is extended.
Removing these attacks gives the g-kernel, and two frameworks are strongly equivalent under grounded
semantics or for strongly admissible sets iff their g-kernels are equal.

## Main definitions

* `AF.groundedKernel F`: the g-kernel of `F`. Oikarinen, Woltran (2011), Definition 5.

## Main results

* `AF.isStronglyAdmissible_groundedKernel_iff`: `F` and its g-kernel have the same strongly
  admissible sets. Baumann, Linsbichler, Woltran (2016), Lemma 1.
* `AF.isGrounded_groundedKernel_iff`: `F` and its g-kernel have the same grounded extension.
  Oikarinen, Woltran (2011), Lemma 6, via `AF.Equivalent.grounded_of_stronglyAdmissible`.
* `AF.groundedKernel_sup_eq_of_groundedKernel_eq`: equality of g-kernels is preserved when both
  frameworks are extended by the same framework. Oikarinen, Woltran (2011), Lemma 7.
* `AF.stronglyEquivalent_of_groundedKernel_eq`: frameworks with the same g-kernel are strongly
  equivalent under grounded semantics and for strongly admissible sets, without assuming fresh
  arguments.
* `AF.attacks_iff_of_stronglyEquivalent_grounded`: with one fresh argument, strong equivalence under
  grounded semantics determines the arguments, the self-attacks and all attacks on arguments that do
  not attack themselves.
* `AF.groundedKernel_tfae`: two frameworks have the same g-kernel iff they are strongly equivalent
  under grounded semantics, iff they are strongly equivalent for strongly admissible sets.
  Oikarinen, Woltran (2011), Theorem 3, and Baumann, Linsbichler, Woltran (2016), Theorem 3.
  `AF.groundedKernel_eq_iff_stronglyEquivalent` is the same result for one of the two semantics.

## Implementation notes

* The proof of Oikarinen, Woltran (2011), Lemma 6, shows that `Γ` agrees on all iterates `Γⁱ(∅)`.
  For infinite AFs their union may be smaller than the grounded extension. Here the strongly
  admissible sets are shown to agree first, by induction on strong defense, and the grounded
  extension is the greatest of them. Baumann, Linsbichler, Woltran (2016) prove Lemma 1 the other
  way round, from Lemma 6.
* Oikarinen, Woltran (2011) prove Lemma 7 by reversing all attacks, which turns g-kernels into
  a-kernels, and applying Lemma 5. Here it is proved directly.
* For the converse of Oikarinen, Woltran (2011), Theorem 3, each framework `H` of the paper is
  stated as revealing a property of every `K` with the given arguments, as for the a-kernel. The
  paper shows that certain arguments are not in the grounded extension of `F ⊔ H` by computing it.
  Here such an argument could only be defended by itself, which strong defense excludes, since the
  grounded extension is strongly admissible.

## References

* E. Oikarinen, S. Woltran, *Characterizing strong equivalence for argumentation frameworks*,
  Artificial Intelligence 175 (2011).
* R. Baumann, T. Linsbichler, S. Woltran, *Verifiability of argumentation semantics*, COMMA 2016.
* R. Baumann, C. Spanring, *A study of unrestricted abstract argumentation frameworks*, IJCAI 2017.
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {G : AF U} {S E : Set U} {a b c e : U} {σ : Semantics U}

/-! ### The g-kernel -/

/-- The g-kernel of `F`: an attack from `a` to a different, self-attacking argument `b` is removed
if `a` attacks itself or `b` attacks `a`. Oikarinen, Woltran (2011), Definition 5. -/
def groundedKernel : AF U where
  args := F.args
  att := F.att \ {(a, b) : U × U | a ≠ b ∧ (b, b) ∈ F.att ∧ ((a, a) ∈ F.att ∨ (b, a) ∈ F.att)}
  att_subset := sdiff_subset.trans F.att_subset

variable {F}

/-- The g-kernel has the same arguments as `F`. -/
@[simp] theorem groundedKernel_args : F.groundedKernel.args = F.args := rfl

/-- `a` attacks `b` in the g-kernel iff it does so in `F` and the attack is not removed: `a = b`, or
`b` does not attack itself, or neither `a` nor `b` attacks `a`. -/
theorem groundedKernel_attacks :
    F.groundedKernel.Attacks a b ↔
      F.Attacks a b ∧ (a = b ∨ ¬F.Attacks b b ∨ (¬F.Attacks a a ∧ ¬F.Attacks b a)) := by
  -- Unfold the removed attacks and push the negation inside.
  simp only [groundedKernel, attacks_iff, mem_sdiff, mem_ofPred_eq]
  tauto

/-- The g-kernel keeps all self-attacks. -/
@[simp] theorem groundedKernel_attacks_self :
    F.groundedKernel.Attacks a a ↔ F.Attacks a a := by
  -- Only attacks between different arguments are removed.
  simp [groundedKernel_attacks]

/-! ### The g-kernel has the same strongly admissible sets and grounded extension -/

/-- `F` and its g-kernel have the same strongly admissible sets.
Baumann, Linsbichler, Woltran (2016), Lemma 1. -/
theorem isStronglyAdmissible_groundedKernel_iff :
    F.groundedKernel.IsStronglyAdmissible S ↔ F.IsStronglyAdmissible S := by
  -- If no member of `S` attacks itself, then `S` strongly defends a member `a` in the g-kernel iff
  -- it does so in `F`.
  have key : ∀ {S : Set U} {a : U}, (∀ x ∈ S, ¬F.Attacks x x) → a ∈ S →
      (F.groundedKernel.StronglyDefends S a ↔ F.StronglyDefends S a) := by
    intro S a hS ha
    constructor
    · -- "⇒": the same defenders work in `F`, by induction on strong defense.
      intro h
      induction h with
      | @intro S a T hT hdef _ ih =>
        refine ⟨T, hT, fun b hba ↦ ?_, fun c hc ↦ ih c hc (fun x hx ↦ hS x hx.1) (hT hc)⟩
        -- The attack `(b, a)` is kept in the g-kernel, since `a` does not attack itself.
        have hba' := groundedKernel_attacks.2 ⟨hba, Or.inr (Or.inl (hS a ha))⟩
        obtain ⟨c, hc, hcb⟩ := hdef b hba'
        exact ⟨c, hc, (groundedKernel_attacks.1 hcb).1⟩
    · -- "⇐": by induction on strong defense in `F`, in the wording of `AF.stronglyDefends_iff`.
      intro h
      induction h with
      | @intro S a T hT hdef _ ih =>
        rw [stronglyDefends_iff]
        intro b hba
        -- An attacker `b` of `a` in the g-kernel is attacked in `F` by some `c ∈ T`, which is
        -- strongly defended in the g-kernel by the induction hypothesis.
        obtain ⟨c, hc, hcb⟩ := hdef b (groundedKernel_attacks.1 hba).1
        have hcS : c ∈ S \ {a} := hT hc
        have hsd := ih c hc (fun x hx ↦ hS x hx.1) hcS
        by_cases hcb' : F.groundedKernel.Attacks c b
        · -- If the g-kernel keeps `(c, b)`, then `c` is the required defender.
          exact ⟨c, hcS, hcb', hsd⟩
        · -- Otherwise `b` attacks `c`, since `c` does not attack itself, and the g-kernel keeps
          -- `(b, c)`. A defender `d` of `c` against `b` is strongly defended by `S \ {a}`.
          have hc' := hS c hcS.1
          have hbc : F.Attacks b c := by
            rw [groundedKernel_attacks] at hcb'
            tauto
          have hbc' := groundedKernel_attacks.2 ⟨hbc, Or.inr (Or.inl hc')⟩
          obtain ⟨d, hd, hdb, hsd'⟩ := stronglyDefends_iff.1 hsd b hbc'
          exact ⟨d, hd.1, hdb, hsd'.mono sdiff_subset⟩
  -- In both cases no member of `S` attacks itself, since `S` is conflict-free; the g-kernel keeps
  -- all self-attacks.
  constructor
  · intro h
    have hS : ∀ x ∈ S, ¬F.Attacks x x := fun x hx hxx ↦
      h.isAdmissible.isConflictFree.not_attacks x hx x hx (groundedKernel_attacks_self.2 hxx)
    exact ⟨h.subset_args, fun a ha ↦ (key hS ha).1 (h.stronglyDefends a ha)⟩
  · intro h
    have hS : ∀ x ∈ S, ¬F.Attacks x x := fun x hx ↦
      h.isAdmissible.isConflictFree.not_attacks x hx x hx
    exact ⟨h.subset_args, fun a ha ↦ (key hS ha).2 (h.stronglyDefends a ha)⟩

/-- `F` and its g-kernel have the same grounded extension. Oikarinen, Woltran (2011), Lemma 6. -/
theorem isGrounded_groundedKernel_iff : F.groundedKernel.IsGrounded E ↔ F.IsGrounded E :=
  -- Both have the same strongly admissible sets.
  Set.ext_iff.1 (Equivalent.grounded_of_stronglyAdmissible (F := F.groundedKernel) (G := F)
    (Set.ext fun _ ↦ isStronglyAdmissible_groundedKernel_iff)) E

/-! ### Equal g-kernels imply strong equivalence -/

/-- If `F` and `G` have the same g-kernel, then so do `F ⊔ H` and `G ⊔ H`.
Oikarinen, Woltran (2011), Lemma 7. -/
theorem groundedKernel_sup_eq_of_groundedKernel_eq (h : F.groundedKernel = G.groundedKernel)
    (H : AF U) : (F ⊔ H).groundedKernel = (G ⊔ H).groundedKernel := by
  -- `F` and `G` have the same arguments.
  have hargs : F.args = G.args := by rw [← groundedKernel_args, h, groundedKernel_args]
  -- Every attack of the g-kernel of `F ⊔ H` is one of the g-kernel of `G ⊔ H`. This is stated for
  -- arbitrary `F` and `G`, since the other direction is symmetric.
  have hsub {F G : AF U} (h : F.groundedKernel = G.groundedKernel) {a b : U}
      (hab : (F ⊔ H).groundedKernel.Attacks a b) : (G ⊔ H).groundedKernel.Attacks a b := by
    -- The g-kernels of `F` and `G` have the same attacks.
    have hker (x y : U) :
        F.groundedKernel.Attacks x y ↔ G.groundedKernel.Attacks x y := by rw [h]
    -- `F` and `G` have the same self-attacks, since the g-kernel keeps them.
    have hself (x : U) : F.Attacks x x ↔ G.Attacks x x := by simpa using hker x x
    obtain ⟨hab, hcond⟩ := groundedKernel_attacks.1 hab
    simp only [sup_attacks, not_or] at hab hcond
    refine groundedKernel_attacks.2 ⟨sup_attacks.2 (hab.imp_left fun habF ↦ ?_), ?_⟩
    · -- An attack `(a, b)` of `F` is kept in its g-kernel, so it is also an attack of `G`.
      have habK : F.groundedKernel.Attacks a b := groundedKernel_attacks.2 ⟨habF, by tauto⟩
      exact (groundedKernel_attacks.1 ((hker a b).1 habK)).1
    · -- The condition for keeping `(a, b)` carries over. For the last case, `b` does not attack
      -- `a` in `G`: the g-kernel of `G` would keep this attack, as `a` does not attack itself,
      -- but `b` does not attack `a` in `F`.
      simp only [sup_attacks, not_or, ← hself]
      rcases hcond with rfl | hbb | ⟨⟨haa, haaH⟩, hba, hbaH⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hbb)
      · refine Or.inr (Or.inr ⟨⟨haa, haaH⟩, fun hbaG ↦ hba ?_, hbaH⟩)
        have hbaK : G.groundedKernel.Attacks b a :=
          groundedKernel_attacks.2 ⟨hbaG, Or.inr (Or.inl ((hself a).not.1 haa))⟩
        exact (groundedKernel_attacks.1 ((hker b a).2 hbaK)).1
  ext p
  · -- The arguments of both unions agree.
    simp [hargs]
  · -- The attacks agree by applying the claim in both directions.
    exact ⟨hsub h, hsub h.symm⟩

/-- Frameworks with the same g-kernel are strongly equivalent under grounded semantics and for
strongly admissible sets. Oikarinen, Woltran (2011), Theorem 3, "only if", and Baumann, Linsbichler,
Woltran (2016), Theorem 3, "⇐". -/
theorem stronglyEquivalent_of_groundedKernel_eq
    (hσ : σ ∈ ({.grounded, .stronglyAdmissible} : Set (Semantics U)))
    (h : F.groundedKernel = G.groundedKernel) : F.StronglyEquivalent σ G := by
  have hsa : F.StronglyEquivalent Semantics.stronglyAdmissible G := by
    intro H
    ext E
    -- Go from `F ⊔ H` to its g-kernel, which is the one of `G ⊔ H`, and back to `G ⊔ H`.
    rw [Semantics.mem_stronglyAdmissible, Semantics.mem_stronglyAdmissible,
      ← isStronglyAdmissible_groundedKernel_iff, groundedKernel_sup_eq_of_groundedKernel_eq h H,
      isStronglyAdmissible_groundedKernel_iff]
  rcases hσ with rfl | rfl
  · -- The same strongly admissible sets give the same grounded extension.
    exact fun H ↦ Equivalent.grounded_of_stronglyAdmissible (hsa H)
  · exact hsa

/-! ### Strong equivalence implies equal g-kernels -/

/-- For `a ∈ A` and a fresh argument `c`, there is a framework `H` that reveals whether `a` attacks
itself: for every framework `K` with the arguments `A`, `a` is in the grounded extension of `K ⊔ H`
iff it does not attack itself in `K`. This covers the case `a = b` in the proof of
Oikarinen, Woltran (2011), Theorem 3. -/
theorem exists_mem_isGrounded_sup_iff_attacks_self {A : Set U} (hc : c ∉ A) (ha : a ∈ A) :
    ∃ H : AF U, ∀ K : AF U, K.args = A → ∀ E, (K ⊔ H).IsGrounded E →
      (a ∈ E ↔ ¬K.Attacks a a) := by
  -- In `H`, `c` attacks all arguments of `A` except `a`.
  let B : Set U := A \ {a}
  let H : AF U := AF(B ∪ {c}, {(c, x) | x ∈ B})
  -- The attacks of `H`, written as a condition.
  have hH (x y : U) : H.Attacks x y ↔ x = c ∧ y ∈ B := by simp [H]; grind
  refine ⟨H, fun K hK E hE ↦ ⟨fun haE haa ↦ ?_, fun haa ↦ ?_⟩⟩
  · -- "⇒": `E` is conflict-free.
    exact hE.isComplete.isAdmissible.isConflictFree.not_attacks a haE a haE (Or.inl haa)
  · -- "⇐": `c` is not attacked, so it is in `E`.
    have hcE : c ∈ E := hE.isComplete.mem_of_defends c (Or.inr (Or.inr rfl)) fun y hy ↦ by
      rcases hy with hy | hy
      · exact (hc (hK ▸ (K.att_subset hy).2)).elim
      · exact (hc ((hH y c).1 hy).2.1).elim
    -- Every attacker of `a` is in `B`, so `c` attacks it.
    refine hE.isComplete.mem_of_defends a (Or.inl (hK ▸ ha)) fun y hy ↦ ?_
    rcases hy with hy | hy
    · have hy' : y ∈ B := ⟨hK ▸ (K.att_subset hy).1, fun hya ↦ haa (hya ▸ hy)⟩
      exact ⟨c, hcE, Or.inr ((hH c y).2 ⟨rfl, hy'⟩)⟩
    · exact (((hH y a).1 hy).2.2 rfl).elim

/-- For different `a, b ∈ A` and a fresh argument `c`, there is a framework `H` that reveals whether
`a` attacks `b`: for every framework `K` with the arguments `A` in which `b` does not attack itself,
`b` is in the grounded extension of `K ⊔ H` iff `a` does not attack `b` in `K`. This covers the case
`a ≠ b`, `(b, b) ∉ R(F)` in the proof of Oikarinen, Woltran (2011), Theorem 3. -/
theorem exists_mem_isGrounded_sup_iff_attacks {A : Set U} (hc : c ∉ A) (ha : a ∈ A)
    (hb : b ∈ A) (hab : a ≠ b) :
    ∃ H : AF U, ∀ K : AF U, K.args = A → ¬K.Attacks b b → ∀ E, (K ⊔ H).IsGrounded E →
      (b ∈ E ↔ ¬K.Attacks a b) := by
  -- In `H`, `c` attacks all arguments of `A` except `a` and `b`, `a` attacks itself and `b`
  -- attacks `a`.
  let B : Set U := A \ {a, b}
  have hB (x : U) (hx : x ∈ A) : x = a ∨ x = b ∨ x ∈ B := by
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr (Or.inl hxb)
    exact Or.inr (Or.inr ⟨hx, by simp [hxa, hxb]⟩)
  let H : AF U := AF(A ∪ {c}, {(a, a), (b, a)} ∪ {(c, x) | x ∈ B})
  -- The attacks of `H`, written as a condition.
  have hH (x y : U) :
      H.Attacks x y ↔ (x = a ∧ y = a) ∨ (x = b ∧ y = a) ∨ (x = c ∧ y ∈ B) := by
    simp [H]; grind
  refine ⟨H, fun K hK hbb E hE ↦ ?_⟩
  -- `c` is not attacked, so it is in `E`.
  have hcE : c ∈ E := hE.isComplete.mem_of_defends c (Or.inr (Or.inr rfl)) fun y hy ↦ by
    rcases hy with hy | hy
    · exact (hc (hK ▸ (K.att_subset hy).2)).elim
    · rcases (hH y c).1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, hcB⟩
      · exact (hc ha).elim
      · exact (hc ha).elim
      · exact (hc hcB.1).elim
  constructor
  · -- "⇒": if `a` attacks `b`, then `E` strongly defends `b` against `a`, so some member `d ≠ b` of
    -- `E` attacks `a`. But `a` attacks itself, and `c` attacks the arguments in `B`.
    intro hbE hab'
    have hcf := hE.isComplete.isAdmissible.isConflictFree
    obtain ⟨d, ⟨hdE, hdb⟩, hda, -⟩ :=
      stronglyDefends_iff.1 (hE.isStronglyAdmissible.stronglyDefends b hbE) a (Or.inl hab')
    have haa : (K ⊔ H).Attacks a a := Or.inr ((hH a a).2 (Or.inl ⟨rfl, rfl⟩))
    rcases hda with hda | hda
    · rcases hB d (by rw [← hK]; exact (K.att_subset hda).1) with rfl | rfl | hdB
      · exact hcf.not_attacks d hdE d hdE haa
      · exact hdb rfl
      · exact hcf.not_attacks c hcE d hdE (Or.inr ((hH c d).2 (Or.inr (Or.inr ⟨rfl, hdB⟩))))
    · rcases (hH d a).1 hda with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, haB⟩
      · exact hcf.not_attacks d hdE d hdE haa
      · exact hdb rfl
      · exact haB.2 (Or.inl rfl)
  · -- "⇐": every attacker of `b` is in `B`, so `c` attacks it.
    intro hab'
    refine hE.isComplete.mem_of_defends b (Or.inl (hK ▸ hb)) fun y hy ↦ ?_
    rcases hy with hy | hy
    · rcases hB y (by rw [← hK]; exact (K.att_subset hy).1) with rfl | rfl | hyB
      · exact (hab' hy).elim
      · exact (hbb hy).elim
      · exact ⟨c, hcE, Or.inr ((hH c y).2 (Or.inr (Or.inr ⟨rfl, hyB⟩)))⟩
    · rcases (hH y b).1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, hbB⟩
      · exact (hab rfl).elim
      · exact (hab rfl).elim
      · exact (hbB.2 (Or.inr rfl)).elim

/-- For different `a, b ∈ A` and fresh arguments `c ≠ e`, there is a framework `H` that reveals
whether `a` attacks `b` but `b` does not attack `a`: for every framework `K` with the arguments `A`
in which `b` attacks itself and `a` does not, `e` is in the grounded extension of `K ⊔ H` iff this
is the case in `K`. This covers the case `a ≠ b`, `(b, b) ∈ R(F)` in the proof of
Oikarinen, Woltran (2011), Theorem 3. -/
theorem exists_mem_isGrounded_sup_iff_attacks_of_attacks_self {A : Set U} (hc : c ∉ A)
    (he : e ∉ A) (hce : c ≠ e) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    ∃ H : AF U, ∀ K : AF U, K.args = A → K.Attacks b b → ¬K.Attacks a a →
      ∀ E, (K ⊔ H).IsGrounded E → (e ∈ E ↔ K.Attacks a b ∧ ¬K.Attacks b a) := by
  -- In `H`, `c` attacks all arguments of `A` except `a` and `b`, and `b` attacks `e`.
  let B : Set U := A \ {a, b}
  have hB (x : U) (hx : x ∈ A) : x = a ∨ x = b ∨ x ∈ B := by
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr (Or.inl hxb)
    exact Or.inr (Or.inr ⟨hx, by simp [hxa, hxb]⟩)
  let H : AF U := AF(A ∪ {c, e}, {(b, e)} ∪ {(c, x) | x ∈ B})
  -- The attacks of `H`, written as a condition.
  have hH (x y : U) : H.Attacks x y ↔ (x = b ∧ y = e) ∨ (x = c ∧ y ∈ B) := by
    simp [H]; grind
  refine ⟨H, fun K hK hbb haa E hE ↦ ?_⟩
  -- `c` is not attacked, so it is in `E`.
  have hcE : c ∈ E := hE.isComplete.mem_of_defends c (Or.inr (Or.inr (Or.inl rfl))) fun y hy ↦ by
    rcases hy with hy | hy
    · exact (hc (hK ▸ (K.att_subset hy).2)).elim
    · rcases (hH y c).1 hy with ⟨-, rfl⟩ | ⟨-, hcB⟩
      · exact (hce rfl).elim
      · exact (hc hcB.1).elim
  constructor
  · -- "⇒": the only member of `E` that can attack `b` is `a`: `b` attacks itself, and `c` attacks
    -- the arguments in `B`.
    intro heE
    have hcf := hE.isComplete.isAdmissible.isConflictFree
    have hatt : ∀ z ∈ E, (K ⊔ H).Attacks z b → z = a := by
      intro z hz hzb
      rcases hzb with hzb | hzb
      · rcases hB z (by rw [← hK]; exact (K.att_subset hzb).1) with rfl | rfl | hzB
        · rfl
        · exact (hcf.not_attacks z hz z hz (Or.inl hzb)).elim
        · exact (hcf.not_attacks c hcE z hz (Or.inr ((hH c z).2 (Or.inr ⟨rfl, hzB⟩)))).elim
      · rcases (hH z b).1 hzb with ⟨-, rfl⟩ | ⟨-, hbB⟩
        · exact (he hb).elim
        · exact (hbB.2 (Or.inr rfl)).elim
    -- `E` strongly defends `e` against `b`, so `a` attacks `b` and is strongly defended without
    -- `e`. If `b` attacked `a`, some member of `E` other than `a` would attack `b`.
    obtain ⟨d, ⟨hdE, -⟩, hdb, hsd⟩ := stronglyDefends_iff.1
      (hE.isStronglyAdmissible.stronglyDefends e heE) b (Or.inr ((hH b e).2 (Or.inl ⟨rfl, rfl⟩)))
    obtain rfl := hatt d hdE hdb
    refine ⟨?_, fun hba ↦ ?_⟩
    · rcases hdb with hdb | hdb
      · exact hdb
      · rcases (hH d b).1 hdb with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact (hab rfl).elim
        · exact (hc ha).elim
    · obtain ⟨d', ⟨⟨hd'E, -⟩, hd'a⟩, hd'b, -⟩ := stronglyDefends_iff.1 hsd b (Or.inl hba)
      exact hd'a (hatt d' hd'E hd'b)
  · -- "⇐": every attacker of `a` is in `B`, so `c` attacks it, and `a ∈ E`.
    rintro ⟨hab', hba⟩
    have haE : a ∈ E := hE.isComplete.mem_of_defends a (Or.inl (hK ▸ ha)) fun y hy ↦ by
      rcases hy with hy | hy
      · rcases hB y (by rw [← hK]; exact (K.att_subset hy).1) with rfl | rfl | hyB
        · exact (haa hy).elim
        · exact (hba hy).elim
        · exact ⟨c, hcE, Or.inr ((hH c y).2 (Or.inr ⟨rfl, hyB⟩))⟩
      · rcases (hH y a).1 hy with ⟨-, rfl⟩ | ⟨-, haB⟩
        · exact (he ha).elim
        · exact (haB.2 (Or.inl rfl)).elim
    -- The only attacker `b` of `e` is attacked by `a`, so `e ∈ E`.
    refine hE.isComplete.mem_of_defends e (Or.inr (Or.inr (Or.inr rfl))) fun y hy ↦ ?_
    rcases hy with hy | hy
    · exact (he (hK ▸ (K.att_subset hy).2)).elim
    · rcases (hH y e).1 hy with ⟨rfl, -⟩ | ⟨-, heB⟩
      · exact ⟨a, haE, Or.inl hab'⟩
      · exact (he heB.1).elim

/-- What strong equivalence under grounded semantics implies if there is one fresh argument: `F` and
`G` have the same arguments and self-attacks, and the same attacks on arguments that do not attack
themselves. This is the part of the proof of Oikarinen, Woltran (2011), Theorem 3, that needs only
one fresh argument. It is also used for complete semantics. -/
theorem attacks_iff_of_stronglyEquivalent_grounded (hfresh : ∃ c, c ∉ F.args ∧ c ∉ G.args)
    (h : F.StronglyEquivalent Semantics.grounded G) :
    F.args = G.args ∧ (∀ a, F.Attacks a a ↔ G.Attacks a a) ∧
      ∀ a b, ¬F.Attacks b b → (F.Attacks a b ↔ G.Attacks a b) := by
  obtain ⟨c, hcF, -⟩ := hfresh
  -- If all arguments except `x` attack themselves and nothing attacks `x`, then `{x}` is the
  -- grounded extension.
  have hσ (K : AF U) (x : U) (hx : x ∈ K.args) (hself : ∀ c ∈ K.args, c ≠ x → K.Attacks c c)
      (hnot : ∀ c, ¬K.Attacks c x) : {x} ∈ Semantics.grounded K := by
    obtain ⟨E, hE⟩ := K.exists_isGrounded
    have hcf := hE.isComplete.isAdmissible.isConflictFree
    have hxE : x ∈ E := hE.isComplete.mem_of_defends x hx fun y hy ↦ (hnot y hy).elim
    have hEx : E ⊆ {x} := fun y hy ↦ by
      by_contra hyx
      exact hcf.not_attacks y hy y hy (hself y (hcf.subset_args hy) hyx)
    exact hEx.antisymm (singleton_subset_iff.2 hxE) ▸ hE
  -- So `F` and `G` have the same arguments.
  have hargs : F.args = G.args :=
    (args_subset_of_stronglyEquivalent hσ h).antisymm
      (args_subset_of_stronglyEquivalent hσ ((stronglyEquivalent_equivalence _).symm h))
  -- For every `H`, `F ⊔ H` and `G ⊔ H` have the same grounded extension.
  have hgr (H : AF U) : ∃ E, (F ⊔ H).IsGrounded E ∧ (G ⊔ H).IsGrounded E := by
    obtain ⟨E, hE⟩ := (F ⊔ H).exists_isGrounded
    refine ⟨E, hE, ?_⟩
    change E ∈ Semantics.grounded (G ⊔ H)
    rw [← h H]
    exact hE
  -- `F` and `G` have the same self-attacks.
  have hself (x : U) : F.Attacks x x ↔ G.Attacks x x := by
    by_cases hx : x ∈ F.args
    swap
    · -- Only arguments attack themselves.
      exact iff_of_false (fun hF ↦ hx (F.att_subset hF).1)
        (fun hG ↦ hx (hargs ▸ (G.att_subset hG).1))
    obtain ⟨H, hH⟩ := exists_mem_isGrounded_sup_iff_attacks_self hcF hx
    obtain ⟨E, hEF, hEG⟩ := hgr H
    exact not_iff_not.1 ((hH F rfl E hEF).symm.trans (hH G hargs.symm E hEG))
  refine ⟨hargs, hself, fun a b hbb ↦ ?_⟩
  by_cases hmem : a ∈ F.args ∧ b ∈ F.args
  · rcases eq_or_ne a b with rfl | hab
    · -- Self-attacks agree.
      exact hself a
    · -- Use the framework revealing whether `a` attacks `b`.
      obtain ⟨H, hH⟩ := exists_mem_isGrounded_sup_iff_attacks hcF hmem.1 hmem.2 hab
      obtain ⟨E, hEF, hEG⟩ := hgr H
      exact not_iff_not.1 ((hH F rfl hbb E hEF).symm.trans
        (hH G hargs.symm ((hself b).not.1 hbb) E hEG))
  · -- Only arguments attack each other.
    exact iff_of_false (fun hF ↦ hmem (F.att_subset hF))
      (fun hG ↦ hmem (hargs ▸ G.att_subset hG))

/-! ### The characterization of strong equivalence -/

/-- Two frameworks have the same g-kernel iff they are strongly equivalent under grounded semantics,
iff they are strongly equivalent for strongly admissible sets, if there are two fresh arguments.
Oikarinen, Woltran (2011), Theorem 3, and Baumann, Linsbichler, Woltran (2016), Theorem 3.

Note: the papers only consider finite frameworks, for which fresh arguments can always be chosen.
Here, the theorem assumes that two elements of `U` are arguments of neither `F` nor `G`.
Baumann, Spanring (2017), Theorem 4(4), states the theorem with one, without proof; the proof here
needs two. -/
theorem groundedKernel_tfae
    (hfresh : ∃ c e, c ≠ e ∧ c ∉ F.args ∧ c ∉ G.args ∧ e ∉ F.args ∧ e ∉ G.args) : List.TFAE [
    F.groundedKernel = G.groundedKernel,
    F.StronglyEquivalent Semantics.grounded G,
    F.StronglyEquivalent Semantics.stronglyAdmissible G] := by
  tfae_have 1 → 3 := stronglyEquivalent_of_groundedKernel_eq (.inr rfl)
  tfae_have 3 → 2 :=
    -- The same strongly admissible sets give the same grounded extension.
    fun h H ↦ Equivalent.grounded_of_stronglyAdmissible (h H)
  tfae_have 2 → 1 := by
    intro h
    obtain ⟨c, e, hce, hcF, hcG, heF, -⟩ := hfresh
    -- `F` and `G` have the same arguments and self-attacks, and the same attacks on arguments that
    -- do not attack themselves.
    obtain ⟨hargs, hself, hatt⟩ := attacks_iff_of_stronglyEquivalent_grounded ⟨c, hcF, hcG⟩ h
    ext p
    · -- The arguments agree.
      simp [hargs]
    · obtain ⟨a, b⟩ := p
      change F.groundedKernel.Attacks a b ↔ G.groundedKernel.Attacks a b
      by_cases hmem : a ∈ F.args ∧ b ∈ F.args
      · obtain ⟨ha, hb⟩ := hmem
        rw [groundedKernel_attacks, groundedKernel_attacks]
        rcases eq_or_ne a b with rfl | hab
        · -- Self-attacks agree.
          simp [hself a]
        have hbb := hself b
        have haa := hself a
        by_cases hbbF : F.Attacks b b
        · by_cases haaF : F.Attacks a a
          · -- If `a` and `b` attack themselves, `(a, b)` is removed in both g-kernels.
            simp [hab, hbbF, haaF, hbb.1 hbbF, haa.1 haaF]
          · -- Otherwise use the framework revealing whether `a` attacks `b` and `b` not `a`.
            obtain ⟨H, hH⟩ :=
              exists_mem_isGrounded_sup_iff_attacks_of_attacks_self hcF heF hce ha hb hab
            -- `F ⊔ H` and `G ⊔ H` have the same grounded extension.
            obtain ⟨E, hEF⟩ := (F ⊔ H).exists_isGrounded
            have hEG : (G ⊔ H).IsGrounded E := (Set.ext_iff.1 (h H) E).1 hEF
            have hrev := (hH F rfl hbbF haaF E hEF).symm.trans
              (hH G hargs.symm (hbb.1 hbbF) (haa.not.1 haaF) E hEG)
            simpa [hab, hbbF, haaF, hbb.1 hbbF, haa.not.1 haaF] using hrev
        · -- If `b` does not attack itself, both g-kernels keep `(a, b)`.
          simpa [hbbF, hbb.not.1 hbbF] using hatt a b hbbF
      · -- Only arguments attack each other.
        exact iff_of_false (fun hF ↦ hmem (F.groundedKernel.att_subset hF))
          (fun hG ↦ hmem (hargs ▸ G.groundedKernel.att_subset hG))
  tfae_finish

/-- Two frameworks have the same g-kernel iff they are strongly equivalent under `σ`, where `σ` is
grounded semantics or strongly admissible sets, if there are two fresh arguments. Oikarinen, Woltran
(2011), Theorem 3, and Baumann, Linsbichler, Woltran (2016), Theorem 3. -/
theorem groundedKernel_eq_iff_stronglyEquivalent
    (hσ : σ ∈ ({.grounded, .stronglyAdmissible} : Set (Semantics U)))
    (hfresh : ∃ c e, c ≠ e ∧ c ∉ F.args ∧ c ∉ G.args ∧ e ∉ F.args ∧ e ∉ G.args) :
    F.groundedKernel = G.groundedKernel ↔ F.StronglyEquivalent σ G := by
  -- Both semantics are among the statements of the previous theorem.
  rcases hσ with rfl | rfl
  · exact (groundedKernel_tfae hfresh).out 1 2
  · exact (groundedKernel_tfae hfresh).out 1 3

end AF

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.FromPropositional
public import Krowlib.NonmonotonicReasoning.KLM.RationalClosure
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.WithBot

/-!
# A knowledge base without rational closure

An infinite knowledge base whose models contain infinite descending chains of states. It has no
rational closure, which is shown by the invariance of rational closure under renaming of atoms. It
also gives a preferential relation that is defined by no well-founded model. Lehmann, Magidor
(1992), Sections 2.3 and 5.4.

## Main definitions

* `KLM.renameRelation f R`: the relation `R` with the atoms renamed along the bijection `f`.
* `KLM.chainKB`: the knowledge base with the assertions `pₙ |~ pₙ₊₂` and `pₙ |~ ∼pₙ₋₂` for all
  integers `n`.
* `KLM.chainModel`: a preferential model of `chainKB` with an infinite descending chain of states.

## Main results

* `KLM.IsPreferableTo.rename`, `KLM.IsRationalClosure.rename`: invariance of preference and of
  rational closure under renaming. Lehmann, Magidor (1992), Lemma 5.10.
* `KLM.not_exists_isRationalClosure_chainKB`: `chainKB` has no rational closure. Lehmann, Magidor
  (1992), Example 5.8 and Lemma 5.11.
* `KLM.not_wellFounded_of_infers_eq`: no well-founded preferential model defines the same relation
  as `chainModel`. Lehmann, Magidor (1992), Lemma 2.7.

## Implementation notes

* The paper renames knowledge bases and relations forwards, by `f`. Here `renameRelation f R`
  contains `α |~ β` iff `R` contains the renamed assertion, i.e. relations are renamed backwards.
  This is the same with the inverse of `f`.

## References

* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

/-- Renaming the atoms of a formula along `f` and then along `g` is renaming them along `g ∘ f`.
Used to undo renamings. -/
theorem PL.Formula.map_map {U V W : Type*} (f : U → V) (g : V → W) (φ : PL.Formula U) :
    (φ.map f).map g = φ.map (g ∘ f) := by
  -- Induction on `φ`; renaming commutes with the connectives.
  induction φ with
  | atom p => rfl
  | bot | top => rfl
  | not φ ih => exact congrArg PL.Formula.not ih
  | and φ ψ ihφ ihψ => exact congrArg₂ PL.Formula.and ihφ ihψ
  | or φ ψ ihφ ihψ => exact congrArg₂ PL.Formula.or ihφ ihψ
  | imp φ ψ ihφ ihψ => exact congrArg₂ PL.Formula.imp ihφ ihψ

/-- Renaming along the identity changes nothing. Used to undo renamings. -/
theorem PL.Formula.map_id {U : Type*} (φ : PL.Formula U) : φ.map id = φ := by
  -- Induction on `φ`; renaming commutes with the connectives.
  induction φ with
  | atom p => rfl
  | bot | top => rfl
  | not φ ih => exact congrArg PL.Formula.not ih
  | and φ ψ ihφ ihψ => exact congrArg₂ PL.Formula.and ihφ ihψ
  | or φ ψ ihφ ihψ => exact congrArg₂ PL.Formula.or ihφ ihψ
  | imp φ ψ ihφ ihψ => exact congrArg₂ PL.Formula.imp ihφ ihψ

namespace KLM

open Tarskian PL ConsequenceSystem

/-! ### Renaming -/

section Rename

variable {U : Type*} (f : U ≃ U) {R R₀ R₁ : Formula U → Formula U → Prop}
  {K K' : Set (Formula U × Formula U)}

/-- The relation that contains `α |~ β` iff `R` contains the assertion with the atoms renamed along
`f`. Lehmann, Magidor (1992), Definition 5.9. -/
def renameRelation (R : Formula U → Formula U → Prop) (α β : Formula U) : Prop :=
  R (α.map f) (β.map f)

/-- Renaming can be undone. -/
theorem map_symm_map (φ : Formula U) : (φ.map f.symm).map f = φ := by
  -- The composition of both renamings is the identity.
  rw [Formula.map_map, f.self_comp_symm, Formula.map_id]

/-- Undoing a renaming of a relation gives the relation back. -/
theorem renameRelation_symm :
    renameRelation f (renameRelation f.symm R) = R := by
  -- Both formulas are renamed back.
  have h : ∀ φ : Formula U, (φ.map f).map f.symm = φ := map_symm_map f.symm
  funext α β
  simp only [renameRelation, h]

/-- Renaming the atoms of a tautology gives a tautology. -/
theorem map_mem_empty {φ : Formula U}
    (h : φ ∈ (satisfactionSystem U).toConsequenceSystem ∅) :
    φ.map f ∈ (satisfactionSystem U).toConsequenceSystem ∅ :=
  -- An interpretation satisfies the renamed formula iff its preimage satisfies the original one.
  fun _ _ ↦ (Formula.satisfies_map f).2 (h _ (by simp))

/-- A renamed rational relation is rational. -/
theorem IsRational.rename (h : IsRational (satisfactionSystem U).toConsequenceSystem R) :
    IsRational (satisfactionSystem U).toConsequenceSystem (renameRelation f R) where
  -- Renaming commutes with the connectives and preserves tautologies, so each rule is an instance
  -- of the rule for `R`.
  reflexivity _ := h.reflexivity _
  leftLogicalEquivalence _ _ _ hαβ hγ := h.leftLogicalEquivalence _ _ _ (map_mem_empty f hαβ) hγ
  rightWeakening _ _ _ hαβ hα := h.rightWeakening _ _ _ (map_mem_empty f hαβ) hα
  cut _ _ _ hγ hβ := h.cut _ _ _ hγ hβ
  cautiousMonotonicity _ _ _ hβ hγ := h.cautiousMonotonicity _ _ _ hβ hγ
  or _ _ _ hα hβ := h.or _ _ _ hα hβ
  rationalMonotonicity _ _ _ hn hβ hγ := h.rationalMonotonicity _ _ _ hn hβ hγ

/-- Preference is invariant under renaming. Lehmann, Magidor (1992), Lemma 5.10(1). -/
theorem IsPreferableTo.rename (h : IsPreferableTo R₀ R₁) :
    IsPreferableTo (renameRelation f R₀) (renameRelation f R₁) := by
  constructor
  · -- Rename the assertion of the first condition back.
    obtain ⟨α, β, h₁, h₀, hagree⟩ := h.exists_attack
    refine ⟨α.map f.symm, β.map f.symm, ?_, ?_, fun γ hγ δ hδ ↦ hagree _ ?_ _ hδ⟩
    · rwa [renameRelation, map_symm_map, map_symm_map]
    · rwa [renameRelation, map_symm_map, map_symm_map]
    · have hγ' : MoreNormal R₀ (γ.map f) ((α.map f.symm).map f) := hγ
      rwa [map_symm_map] at hγ'
  · -- Rename the assertion of the second condition back.
    intro γ δ hγ hγ'
    obtain ⟨ε, ζ, h₁, h₀, hlt⟩ := h.exists_defense _ _ hγ hγ'
    refine ⟨ε.map f.symm, ζ.map f.symm, ?_, ?_, ?_⟩
    · rwa [renameRelation, map_symm_map, map_symm_map]
    · rwa [renameRelation, map_symm_map, map_symm_map]
    · change MoreNormal R₁ ((ε.map f.symm).map f) (γ.map f)
      rwa [map_symm_map]

/-- Rational closure is invariant under renaming. Lehmann, Magidor (1992), Lemma 5.10(2). -/
theorem IsRationalClosure.rename
    (h : IsRationalClosure (satisfactionSystem U).toConsequenceSystem K R)
    (hK : ∀ p, p ∈ K' ↔ (p.1.map f, p.2.map f) ∈ K) :
    IsRationalClosure (satisfactionSystem U).toConsequenceSystem K' (renameRelation f R) where
  isRational := h.isRational.rename f
  satisfies p hp := h.satisfies _ ((hK p).1 hp)
  isPreferableTo R' hR' hRK hne := by
    -- Rename the other rational extension back; it extends `K`, and it is not `R`.
    have hsat : Satisfies (renameRelation f.symm R') K := fun p hp ↦
      hRK (p.1.map f.symm, p.2.map f.symm)
        ((hK _).2 (by rw [map_symm_map, map_symm_map]; exact hp))
    have hne' : renameRelation f.symm R' ≠ R := fun heq ↦
      hne (heq ▸ (renameRelation_symm f).symm)
    -- So `R` is preferable to it. Rename again.
    have hpref := (h.isPreferableTo _ (hR'.rename f.symm) hsat hne').rename f
    rwa [renameRelation_symm] at hpref

/-- If a knowledge base is invariant under a renaming, then so is its rational closure. Lehmann,
Magidor (1992), Lemma 5.10(3). -/
theorem IsRationalClosure.renameRelation_eq
    (h : IsRationalClosure (satisfactionSystem U).toConsequenceSystem K R)
    (hK : ∀ p, p ∈ K ↔ (p.1.map f, p.2.map f) ∈ K) : renameRelation f R = R :=
  -- Both are the rational closure of `K`.
  (h.rename f hK).unique h

end Rename

/-! ### The knowledge base -/

/-- The knowledge base with the assertions `pₙ |~ pₙ₊₂` and `pₙ |~ ∼pₙ₋₂` for all integers `n`.
Lehmann, Magidor (1992), Example 5.8. -/
def chainKB : Set (Formula ℤ × Formula ℤ) :=
  {p | ∃ n : ℤ, p = (.atom n, .atom (n + 2)) ∨ p = (.atom n, ∼(.atom (n - 2)))}

/-- A preferential model of `chainKB`. The states are the integers and an additional state `⊤`, and
larger states are preferred. In the state `n` the atoms `pₘ` with `n ≤ m` are true, and in the state
`⊤` no atom is. The construction is that of Lehmann, Magidor (1992), Lemma 2.7. -/
def chainModel : PreferentialModel (satisfactionSystem ℤ) (WithTop ℤ) where
  label s := {m | s ≤ (m : WithTop ℤ)}
  prec s t := t < s
  isStrictOrder := { irrefl := fun s ↦ lt_irrefl s, trans := fun _ _ _ h₁ h₂ ↦ h₂.trans h₁ }
  smooth α := by
    intro s hs
    by_cases htop : (satisfactionSystem ℤ).Sat {m | (⊤ : WithTop ℤ) ≤ (m : WithTop ℤ)} α
    · -- If the state `⊤` satisfies `α`, then it is the minimum.
      have hmin : IsMinimalIn (fun s t : WithTop ℤ ↦ t < s)
          {s | (satisfactionSystem ℤ).Sat {m | s ≤ (m : WithTop ℤ)} α} ⊤ :=
        ⟨htop, fun _ _ ↦ not_top_lt⟩
      rcases eq_or_ne s ⊤ with rfl | hne
      · exact .inl hmin
      · exact .inr ⟨⊤, hmin, lt_top_iff_ne_top.2 hne⟩
    -- Otherwise let `b` be an upper bound of the atoms of `α`. For `n > b`, the state `n` agrees
    -- with `⊤` on these atoms, so it does not satisfy `α`.
    obtain ⟨b, hb⟩ := α.atoms_finite.bddAbove
    have hbound : ∀ n : ℤ, (satisfactionSystem ℤ).Sat {m | (n : WithTop ℤ) ≤ m} α → n ≤ b := by
      intro n hn
      by_contra hlt
      refine htop ((Formula.satisfies_congr fun m hm ↦ ?_).1 hn)
      exact iff_of_false (fun h ↦ hlt ((WithTop.coe_le_coe.1 h).trans (hb hm)))
        (WithTop.not_top_le_coe m)
    -- So among the integers that satisfy `α` there is a largest one.
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : WithTop ℤ) = s :=
      WithTop.ne_top_iff_exists.1 fun heq ↦ htop (heq ▸ hs)
    obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd ⟨b, hbound⟩ ⟨n, hs⟩
    have hmin : IsMinimalIn (fun s t : WithTop ℤ ↦ t < s)
        {s | (satisfactionSystem ℤ).Sat {m | s ≤ (m : WithTop ℤ)} α} k := by
      refine ⟨hk, fun t ht hlt ↦ ?_⟩
      obtain ⟨l, rfl⟩ := WithTop.ne_top_iff_exists.1 fun heq : t = ⊤ ↦ htop (heq ▸ ht)
      exact (WithTop.coe_lt_coe.1 hlt).not_ge (hmax l ht)
    rcases (hmax n hs).eq_or_lt with rfl | hlt
    · exact .inl hmin
    · exact .inr ⟨k, hmin, WithTop.coe_lt_coe.2 hlt⟩

/-- The minimal state for `pₙ` in `chainModel` is `n`. -/
theorem eq_of_isMinimalIn_chainModel {n : ℤ} {s : WithTop ℤ} (hs : IsMinimalIn chainModel.prec
    {s | (satisfactionSystem ℤ).Sat (chainModel.label s) (.atom n)} s) : s = n := by
  -- `s ≤ n`, since `s` satisfies `pₙ`. The state `n` satisfies `pₙ`, so it is not preferred to `s`.
  have hle : s ≤ n := hs.1
  exact hle.antisymm (not_lt.1 (hs.2 n (le_refl (n : WithTop ℤ))))

/-- `chainModel` is a model of `chainKB`. -/
theorem satisfies_chainModel : Satisfies chainModel.Infers chainKB := by
  rintro _ ⟨n, rfl | rfl⟩ s hs <;> obtain rfl := eq_of_isMinimalIn_chainModel hs
  · -- `n ≤ n + 2`.
    exact WithTop.coe_le_coe.2 (by lia)
  · -- Not `n ≤ n - 2`.
    exact fun h ↦ absurd (WithTop.coe_le_coe.1 h) (by lia)

/-- `chainKB` does not entail that some `pₙ` is inconsistent. Lehmann, Magidor (1992), proof of
Lemma 5.11. -/
theorem not_preferentialClosure_chainKB (n : ℤ) :
    ¬PreferentialClosure (satisfactionSystem ℤ).toConsequenceSystem chainKB (.atom n) ⊥ := by
  -- In `chainModel` the state `n` satisfies `pₙ`.
  intro h
  exact PreferentialModel.infers_bot_iff.1
    (h _ chainModel.isPreferential_infers satisfies_chainModel) (n : WithTop ℤ)
    (show (n : WithTop ℤ) ≤ n from le_rfl)

/-- `chainKB` is invariant under all renamings that commute with adding two. -/
theorem mem_chainKB_iff_map {f : ℤ ≃ ℤ} (hf : ∀ n, f (n + 2) = f n + 2)
    (p : Formula ℤ × Formula ℤ) : p ∈ chainKB ↔ (p.1.map f, p.2.map f) ∈ chainKB := by
  -- One direction, for all such renamings.
  have key : ∀ {f : ℤ ≃ ℤ}, (∀ n, f (n + 2) = f n + 2) → ∀ p ∈ chainKB,
      (p.1.map f, p.2.map f) ∈ chainKB := by
    rintro f hf _ ⟨n, rfl | rfl⟩
    · exact ⟨f n, .inl (by simp [Formula.map, Formula.subst, hf])⟩
    · have h := hf (n - 2)
      rw [sub_add_cancel] at h
      exact ⟨f n, .inr (by simp [Formula.map, Formula.subst, h])⟩
  refine ⟨key hf p, fun h ↦ ?_⟩
  -- The inverse renaming also commutes with adding two. Rename back.
  have hsymm : ∀ n, f.symm (n + 2) = f.symm n + 2 := fun n ↦ by
    rw [f.symm_apply_eq, hf, f.apply_symm_apply]
  have h' := key hsymm _ h
  have hback : ∀ φ : Formula ℤ, (φ.map f).map f.symm = φ := map_symm_map f.symm
  simpa only [hback] using h'

/-- The renaming that adds two to the even integers and keeps the odd ones. Lehmann, Magidor (1992),
proof of Lemma 5.11. -/
def shiftEven : ℤ ≃ ℤ where
  toFun n := if Even n then n + 2 else n
  invFun n := if Even n then n - 2 else n
  left_inv n := by
    -- Adding two does not change whether an integer is even.
    by_cases h : Even n <;> simp [h]
  right_inv n := by
    -- Neither does subtracting two.
    by_cases h : Even n <;> simp [h]

/-- **A knowledge base without rational closure**. Lehmann, Magidor (1992), Example 5.8 and
Lemma 5.11.

Deviation: the paper distinguishes four cases, according to how the even and the odd atoms are
ordered. Here it suffices to compare `p₀` and `p₁`. -/
theorem not_exists_isRationalClosure_chainKB :
    ¬∃ R, IsRationalClosure (satisfactionSystem ℤ).toConsequenceSystem chainKB R := by
  rintro ⟨R, h⟩
  have hR := h.isRational
  let lt : ℤ → ℤ → Prop := fun m n ↦ MoreNormal R (Formula.atom m) (Formula.atom n)
  -- The order of the atoms is invariant under renamings that commute with adding two.
  have hinv : ∀ {f : ℤ ≃ ℤ}, (∀ n, f (n + 2) = f n + 2) → ∀ m n, lt (f m) (f n) ↔ lt m n := by
    intro f hf m n
    have heq := h.renameRelation_eq f (mem_chainKB_iff_map hf)
    exact iff_of_eq (congrFun₂ heq (.atom m ⊔ .atom n) (∼(.atom n : Formula ℤ)))
  have hshift : ∀ m n, lt (m + 1) (n + 1) ↔ lt m n :=
    hinv (f := Equiv.addRight 1) fun n ↦ by simp; lia
  have heven : lt 2 1 ↔ lt 0 1 := by
    have := hinv (f := shiftEven) (fun n ↦ by
      by_cases h : Even n <;> simp [shiftEven, h]) 0 1
    simpa [shiftEven] using this
  -- `pₙ₊₂` is more normal than `pₙ`.
  have hlt : lt 2 0 := by
    have h₁ : R (.atom 0) (.atom 2) := h.satisfies _ ⟨0, .inl rfl⟩
    have h₂ : R (.atom 2) (∼(.atom 0)) := h.satisfies _ ⟨2, .inr rfl⟩
    -- `p₂ ⊔ p₀` has the consequence `p₂`, hence also `∼p₀`.
    exact hR.or_of_or_left (hR.or _ _ _ (hR.reflexivity _) h₁) h₂
  by_cases h₀₁ : lt 0 1
  · -- If `p₀ < p₁`, then `p₁ < p₂` and `p₂ < p₁` by renaming. So `p₁` is inconsistent.
    have h₁₂ : lt 1 2 := (hshift 0 1).2 h₀₁
    have hself : lt 1 1 := hR.moreNormal_trans h₁₂ (heven.2 h₀₁)
    exact not_preferentialClosure_chainKB 1 (h.bot_iff.1 (hR.of_moreNormal_self hself ⊥))
  · -- Otherwise neither `p₂ < p₁` nor `p₁ < p₀`, by renaming. But `p₂ < p₀`, and `<` is modular.
    have h₂₁ : ¬lt 2 1 := mt heven.1 h₀₁
    have h₁₀ : ¬lt 1 0 := fun h' ↦ h₂₁ ((hshift 1 0).2 h')
    exact (hR.moreNormal_or hlt (.atom 1)).elim h₂₁ h₁₀

/-! ### A relation without well-founded models -/

/-- The relation defined by `chainModel` is defined by no preferential model with a well-founded
preference relation. Lehmann, Magidor (1992), Lemma 2.7.

Deviation: the paper uses a similar model with the natural numbers as states. -/
theorem not_wellFounded_of_infers_eq {St : Type*} (W : PreferentialModel (satisfactionSystem ℤ) St)
    (hW : W.Infers = chainModel.Infers) : ¬WellFounded W.prec := by
  intro hwf
  -- `W` is a model of `chainKB`, and `p₀` is satisfied in some state, so there is a minimal one.
  have hsat : Satisfies W.Infers chainKB := hW ▸ satisfies_chainModel
  obtain ⟨s, hs⟩ : ∃ s, IsMinimalIn W.prec
      {s | (satisfactionSystem ℤ).Sat (W.label s) (.atom 0)} s := by
    have hne : ¬W.Infers (.atom 0) ⊥ := by
      rw [hW]
      exact fun h ↦ PreferentialModel.infers_bot_iff.1 h ((0 : ℤ) : WithTop ℤ)
        (show ((0 : ℤ) : WithTop ℤ) ≤ (0 : ℤ) from le_rfl)
    simp only [PreferentialModel.infers_bot_iff, not_forall, not_not] at hne
    obtain ⟨s, hs⟩ := hne
    exact (W.smooth (.atom 0) s hs).elim (⟨s, ·⟩) fun ⟨t, ht, _⟩ ↦ ⟨t, ht⟩
  -- Among the states that are minimal for some `pₙ`, take a minimal one, for `pₙ` say.
  obtain ⟨t, ⟨n, ht⟩, hmin⟩ := hwf.has_min {t | ∃ n : ℤ, IsMinimalIn W.prec
    {s | (satisfactionSystem ℤ).Sat (W.label s) (.atom n)} t} ⟨s, 0, hs⟩
  -- It satisfies `pₙ₊₂`. But it is not minimal for `pₙ₊₂`, since such states do not satisfy `pₙ`.
  have ht₂ := hsat _ ⟨n, .inl rfl⟩ t ht
  rcases W.smooth (.atom (n + 2)) t ht₂ with h | ⟨u, hu, hut⟩
  · have hnot := hsat _ ⟨n + 2, .inr rfl⟩ t h
    rw [add_sub_cancel_right] at hnot
    exact hnot ht.1
  · -- So some state that is minimal for `pₙ₊₂` is preferred to it, a contradiction.
    exact hmin u ⟨n + 2, hu⟩ hut

end KLM

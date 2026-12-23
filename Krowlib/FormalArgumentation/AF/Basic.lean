/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel, Jonas Klein
-/
module

public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Abstract argumentation frameworks

An abstract argumentation framework (AF) `F = (A, R)` consists of a set of arguments `A` and an
attack relation `R ⊆ A × A` (Dung 1995).

## Main definitions

* `AF U`: an argumentation framework with arguments `args : Set U` and attacks
  `att : Set (U × U)`, where `att ⊆ args ×ˢ args`.
* Scoped notation `AF(A, R)`: the framework with arguments `A` and attacks `R`, as `F = (A, R)` in
  papers.
* `AF.Attacks F a b`: `a` attacks `b` in `F`.
* `AF.attacked F S` (`S⁺_F`): the arguments attacked by `S`; "S attacks a" is `a ∈ S⁺_F`.
* `AF.attackers F S` (`S⁻_F`): the arguments attacking `S`; "a attacks S" is `a ∈ S⁻_F`.
* `AF.range F S` (`S⊕_F`): the range `S ∪ S⁺_F` of `S`.
* Scoped notation, available inside `namespace AF` or after `open AF`: `S⁺_F`, `S⁻_F`, `S⊕_F` and
  `F ↓ S` (restriction).
* `AF.restrict F S` (`F ↓ S`): the restriction of `F` to the arguments in `S`.
* The partial order on AFs: `F ≤ G` iff `F` has a subset of `G`'s arguments and of its attacks.
  With union and intersection it forms a lattice; the empty framework is its least element.

## Conventions

* Frameworks `F`, `G`, `H`; arguments `a`, `b`, `c`; sets of arguments `S`, `T`; `E` for a set
  known to be an extension; labellings `L`; semantics `σ`, `τ`.
* Hypotheses: `hab : F.Attacks a b` (attacker first; `hba` for `b → a`), `hS : S ⊆ F.args`,
  `haS : a ∈ S`, `hE : E ∈ σ F`, `hdef` for defense; semantics by their ICCMA abbreviations
  (`hcf`, `hadm`, `hco`, `hgr`, `hpr`, `hst`, `hss` for semi-stable).

## Implementation notes

* Arguments are a set `args : Set U` in a fixed universe `U`, so restrictions, reducts and
  expansions are again `AF U` and all extensions live in one `Set U`.
* Attacks are a set `att : Set (U × U)`, so changes to AFs are set operations; `Attacks` reads
  them as a relation for Mathlib's relation library.
* `AF(A, R)` proves `R ⊆ A × A` itself. This works if `R` lists its attacks, as in
  `AF({a, b}, {(a, b)})`, or describes them by simple rules, as in
  `AF(B ∪ {c}, {(c, x) | x ∈ B})`. Otherwise use the constructor `AF.mk` and give the proof.
* The order has no top element: an AF on all of `U` with every attack has no argumentative
  meaning.
* AFs may be infinite. Finite AFs (`F.IsFinite`) over an infinite universe (`[Infinite U]`), the
  setting of most papers, are a special case; a theorem assumes `F.IsFinite` only if the paper's
  proof needs it in an essential way.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
-/

@[expose] public section

open Set

/-- An abstract argumentation framework over the universe `U`: a set of arguments and an attack
relation between them. Dung (1995), Definition 2. -/
@[ext]
structure AF (U : Type*) where
  /-- The arguments of the framework. -/
  args : Set U
  /-- The attack relation: `(a, b) ∈ att` means that `a` attacks `b`. -/
  att : Set (U × U)
  /-- Attacks only hold between arguments of the framework. -/
  att_subset : att ⊆ args ×ˢ args

namespace AF

variable {U : Type*} (F : AF U) {S T : Set U} {a b : U}

/-! ### Frameworks as pairs `(A, R)` -/

/-- `AF(A, R)`: the framework with arguments `A` and attacks `R`, for example
`AF({a, b, c}, {(a, b), (b, c)})`. That attacks only hold between arguments is proved
automatically. -/
scoped macro "AF(" A:term ", " R:term ")" : term =>
  -- First treat `R` as a list of attacks, then take an arbitrary attack in `R`.
  `(AF.mk $A $R (by first
    | (simp [Set.insert_subset_iff]; done)
    | (rintro ⟨x, y⟩ h; simp at h ⊢ <;> grind)
    | fail "AF(A, R): could not prove R ⊆ A × A. Does every attack in R only use arguments in A?"))

/-! ### Attacks -/

/-- `a` attacks `b` in `F`. Dung (1995), Remark 4. -/
def Attacks (a b : U) : Prop := (a, b) ∈ F.att

/-- `S⁺_F`: the arguments attacked by `S`, i.e. by some member of `S`. "S attacks a" is
`a ∈ S⁺_F`. -/
def attacked (S : Set U) : Set U := {a | ∃ b ∈ S, F.Attacks b a}

/-- `S⁻_F`: the arguments attacking `S`, i.e. some member of `S`. "a attacks S" is
`a ∈ S⁻_F`. -/
def attackers (S : Set U) : Set U := {a | ∃ b ∈ S, F.Attacks a b}

/-- `S⁺_F`: the arguments attacked by `S` in `F`. -/
scoped notation:max S:max "⁺_" F:max => AF.attacked F S

/-- `S⁻_F`: the arguments attacking `S` in `F`. -/
scoped notation:max S:max "⁻_" F:max => AF.attackers F S

/-- The range `S ∪ S⁺_F` of `S`: the arguments in `S` or attacked by `S`. -/
def range (S : Set U) : Set U := S ∪ S⁺_F

/-- `S⊕_F`: the range of `S` in `F`. -/
scoped notation:max S:max "⊕_" F:max => AF.range F S

variable {F}

/-- `a` attacks `b` iff the pair `(a, b)` is in the attack relation. -/
theorem attacks_iff : F.Attacks a b ↔ (a, b) ∈ F.att := Iff.rfl

/-- `a` attacks `b` in `(A, R)` iff the pair `(a, b)` is in `R`. -/
@[simp] theorem mk_attacks {A : Set U} {R : Set (U × U)} {h : R ⊆ A ×ˢ A} :
    (AF.mk A R h).Attacks a b ↔ (a, b) ∈ R := Iff.rfl

/-- `a` is attacked by `S` iff some member of `S` attacks `a`. -/
@[simp] theorem mem_attacked : a ∈ S⁺_F ↔ ∃ b ∈ S, F.Attacks b a := Iff.rfl

/-- `a` attacks `S` iff `a` attacks some member of `S`. -/
@[simp] theorem mem_attackers : a ∈ S⁻_F ↔ ∃ b ∈ S, F.Attacks a b := Iff.rfl

/-- `a` is in the range of `S` iff `a` is in `S` or some member of `S` attacks `a`. -/
@[simp] theorem mem_range : a ∈ S⊕_F ↔ a ∈ S ∨ ∃ b ∈ S, F.Attacks b a := Iff.rfl

/-- A larger set attacks more arguments. -/
theorem attacked_mono (h : S ⊆ T) : S⁺_F ⊆ T⁺_F :=
  fun _ ⟨b, hb, hba⟩ ↦ ⟨b, h hb, hba⟩

/-- The range is monotone: a larger set has a larger range. -/
theorem range_mono (h : S ⊆ T) : S⊕_F ⊆ T⊕_F := by
  -- Take an arbitrary `a` in the range of `S` and show that it is in the range of `T`.
  intro a ha
  -- The range of `S` is `S ∪ S⁺`, so `a ∈ S` or `a` is attacked by `S`.
  unfold AF.range at ha
  rw [Set.mem_union] at ha
  unfold AF.range
  rw [Set.mem_union]
  cases ha with
  | inl haS =>
    -- Case `a ∈ S`: then `a ∈ T`, since `S ⊆ T`.
    have haT : a ∈ T := h haS
    exact Or.inl haT
  | inr haAtt =>
    -- Case `a ∈ S⁺`: then `a ∈ T⁺`, since a larger set attacks more.
    have hmono : S⁺_F ⊆ T⁺_F := attacked_mono h
    have haAttT : a ∈ T⁺_F := hmono haAtt
    exact Or.inr haAttT

/-- The range of a set of arguments consists of arguments only. -/
theorem range_subset_args (hS : S ⊆ F.args) : S⊕_F ⊆ F.args := by
  -- Take an arbitrary `a` in the range of `S` and show that `a` is an argument.
  intro a ha
  -- The range of `S` is `S ∪ S⁺`, so `a ∈ S` or `a` is attacked by `S`.
  unfold AF.range at ha
  rw [Set.mem_union] at ha
  cases ha with
  | inl haS =>
    -- Case `a ∈ S`: `S` is a subset of the arguments.
    exact hS haS
  | inr haAtt =>
    -- Case `a ∈ S⁺`: some `b ∈ S` attacks `a`.
    rw [mem_attacked] at haAtt
    obtain ⟨b, hbS, hba⟩ := haAtt
    -- `b` attacks `a` means `(b, a) ∈ F.att`.
    have hatt : (b, a) ∈ F.att := hba
    -- Attacks only hold between arguments: `F.att ⊆ F.args ×ˢ F.args`.
    have hpair : (b, a) ∈ F.args ×ˢ F.args := F.att_subset hatt
    -- The second component of the pair is `a`.
    exact hpair.2

/-! ### Restriction -/

variable (F) in
/-- The restriction `F ↓ S` of `F` to the arguments in `S`: the arguments of `F` in `S` and the
attacks between them. -/
def restrict (S : Set U) : AF U where
  args := F.args ∩ S
  att := F.att ∩ S ×ˢ S
  att_subset _ h := ⟨⟨(F.att_subset h.1).1, h.2.1⟩, ⟨(F.att_subset h.1).2, h.2.2⟩⟩

/-- `F ↓ S`: the restriction of `F` to `S`. It binds more loosely than set operations, so
`F ↓ S \ T` restricts to `S \ T` as in papers, and more tightly than `≤` and `=`. -/
scoped notation:51 F:51 " ↓ " S:52 => AF.restrict F S

/-- The arguments of `F ↓ S` are the arguments of `F` in `S`. -/
@[simp] theorem restrict_args : (F ↓ S).args = F.args ∩ S := rfl

/-- The attacks of `F ↓ S` are the attacks of `F` between members of `S`. -/
@[simp] theorem restrict_att : (F ↓ S).att = F.att ∩ S ×ˢ S := rfl

/-- `a` attacks `b` in `F ↓ S` iff `a` attacks `b` in `F` and both are in `S`. -/
@[simp] theorem restrict_attacks :
    (F ↓ S).Attacks a b ↔ F.Attacks a b ∧ a ∈ S ∧ b ∈ S := Iff.rfl

/-! ### The order on frameworks -/

/-- `F ≤ G` iff every argument and every attack of `F` is one of `G`. -/
instance : PartialOrder (AF U) where
  le F G := F.args ⊆ G.args ∧ F.att ⊆ G.att
  le_refl F := ⟨subset_rfl, subset_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := AF.ext (h₁.1.antisymm h₂.1) (h₁.2.antisymm h₂.2)

/-- The union of two frameworks: all arguments and attacks of either. -/
instance : Max (AF U) where
  max F G :=
    { args := F.args ∪ G.args
      att := F.att ∪ G.att
      att_subset := union_subset
        (F.att_subset.trans (prod_mono subset_union_left subset_union_left))
        (G.att_subset.trans (prod_mono subset_union_right subset_union_right)) }

/-- The intersection of two frameworks: the common arguments and attacks. -/
instance : Min (AF U) where
  min F G :=
    { args := F.args ∩ G.args
      att := F.att ∩ G.att
      att_subset _ h :=
        ⟨⟨(F.att_subset h.1).1, (G.att_subset h.2).1⟩,
          ⟨(F.att_subset h.1).2, (G.att_subset h.2).2⟩⟩ }

/-- The arguments of the union are the arguments of either framework. -/
@[simp] theorem sup_args {G : AF U} : (F ⊔ G).args = F.args ∪ G.args := rfl

/-- The attacks of the union are the attacks of either framework. -/
@[simp] theorem sup_att {G : AF U} : (F ⊔ G).att = F.att ∪ G.att := rfl

/-- `a` attacks `b` in the union of two frameworks iff it does so in one of them. -/
@[simp] theorem sup_attacks {G : AF U} :
    (F ⊔ G).Attacks a b ↔ F.Attacks a b ∨ G.Attacks a b := Iff.rfl

/-- The arguments of the intersection are the common arguments. -/
@[simp] theorem inf_args {G : AF U} : (F ⊓ G).args = F.args ∩ G.args := rfl

/-- The attacks of the intersection are the common attacks. -/
@[simp] theorem inf_att {G : AF U} : (F ⊓ G).att = F.att ∩ G.att := rfl

/-- With union and intersection, the frameworks form a lattice. -/
instance : Lattice (AF U) where
  sup := max
  inf := min
  le_sup_left _ _ := ⟨subset_union_left, subset_union_left⟩
  le_sup_right _ _ := ⟨subset_union_right, subset_union_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨union_subset h₁.1 h₂.1, union_subset h₁.2 h₂.2⟩
  inf_le_left _ _ := ⟨inter_subset_left, inter_subset_left⟩
  inf_le_right _ _ := ⟨inter_subset_right, inter_subset_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨subset_inter h₁.1 h₂.1, subset_inter h₁.2 h₂.2⟩

/-- The least framework has no arguments and no attacks. -/
instance : OrderBot (AF U) where
  bot := ⟨∅, ∅, empty_subset _⟩
  bot_le _ := ⟨empty_subset _, empty_subset _⟩

/-- The least framework has no arguments. -/
@[simp] theorem bot_args : (⊥ : AF U).args = ∅ := rfl

/-- The least framework has no attacks. -/
@[simp] theorem bot_att : (⊥ : AF U).att = ∅ := rfl

/-- The restriction of `F` to `S` is contained in `F`. -/
theorem restrict_le (S : Set U) : F ↓ S ≤ F := ⟨inter_subset_left, inter_subset_left⟩

end AF

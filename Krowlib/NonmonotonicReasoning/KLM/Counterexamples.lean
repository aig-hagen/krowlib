/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.FromPropositional
public import Krowlib.NonmonotonicReasoning.KLM.Monotonic
public import Krowlib.NonmonotonicReasoning.KLM.Rational
public import Mathlib.Data.Fin.VecNotation

/-!
# Separating the systems

Finite models which show that no two of the systems C, CL, CM, P, R and M are the same, and that the
three rationality rules have different strength. All examples are in propositional logic with
finitely many atoms.

## Main results

* `KLM.exists_isCumulative_not_loop`: Loop is not a derived rule of C. Kraus, Lehmann, Magidor
  (1990), Lemma 4.5.
* `KLM.exists_isCumulativeMonotonic_not_or`: Or is not a derived rule of CM. Kraus, Lehmann, Magidor
  (1990), Section 6.2.
* `KLM.exists_isRational_not_monotonicity`: monotonicity is not a derived rule of R, and so not of
  P. Kraus, Lehmann, Magidor (1990), Section 6.1.
* `KLM.exists_isPreferential_not_negationRationality`: negation rationality is not a derived rule of
  P. Lehmann, Magidor (1992), Lemma 3.1.
* `KLM.exists_negationRationality_not_disjunctiveRationality`: with the rules of P, negation
  rationality does not imply disjunctive rationality. Lehmann, Magidor (1992), Lemma 3.3.
* `KLM.exists_disjunctiveRationality_not_rationalMonotonicity`: with the rules of P, disjunctive
  rationality does not imply rational monotonicity. Lehmann, Magidor (1992), Lemma 3.6.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990).
* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

namespace KLM

open Tarskian PL ConsequenceSystem SatisfactionSystem

/-! ### Cumulative models -/

/-- The cumulative model of the counterexample to Loop. The states are `none` and `some i` for
`i = 0, 1, 2`. In `some i` those interpretations are possible in which the atoms `i` and `i + 1` are
true, and in `none` those in which at least two atoms are true. The state `none` is preferred to all
others, and `some (i + 1)` is preferred to `some i`, where addition is modulo `3`. Kraus, Lehmann,
Magidor (1990), proof of Lemma 4.5. -/
def loopModel : CumulativeModel (satisfactionSystem (Fin 3)) (Option (Fin 3)) where
  label
    | none => {I | ∃ i : Fin 3, i ∈ I ∧ i + 1 ∈ I}
    | some i => {I | i ∈ I ∧ i + 1 ∈ I}
  label_nonempty
    | none => ⟨Set.univ, 0, trivial, trivial⟩
    | some _ => ⟨Set.univ, trivial, trivial⟩
  prec s t := ∃ i, t = some i ∧ (s = none ∨ s = some (i + 1))
  smooth α s hs := by
    let V : Set (Option (Fin 3)) := {s | ∀ m ∈ (match s with
      | none => {I | ∃ i : Fin 3, i ∈ I ∧ i + 1 ∈ I}
      | some i => {I | i ∈ I ∧ i + 1 ∈ I} : Set (Set (Fin 3))),
        (satisfactionSystem (Fin 3)).Sat m α}
    let prec : Option (Fin 3) → Option (Fin 3) → Prop := fun s t ↦
      ∃ i, t = some i ∧ (s = none ∨ s = some (i + 1))
    change IsMinimalIn prec V s ∨ ∃ t, IsMinimalIn prec V t ∧ prec t s
    by_cases hnone : none ∈ V
    · -- If the state `none` satisfies `α`, then it is the minimum.
      have hmin : IsMinimalIn prec V none :=
        ⟨hnone, fun _ _ ⟨_, h, _⟩ ↦ Option.some_ne_none _ h.symm⟩
      cases s with
      | none => exact .inl hmin
      | some i => exact .inr ⟨none, hmin, i, rfl, .inl rfl⟩
    -- Otherwise not all three other states satisfy `α`, since they cover the interpretations of
    -- `none`.
    have hnot : ∃ i, some i ∉ V := by
      by_contra! hall
      exact hnone fun I ⟨i, hi⟩ ↦ hall i I hi
    -- So a state `some i` with `some (i + 1) ∉ V` is minimal.
    have hmin : ∀ i, some i ∈ V → some (i + 1) ∉ V → IsMinimalIn prec V (some i) := by
      intro i hi hi'
      refine ⟨hi, ?_⟩
      rintro t ht ⟨j, hj, rfl | rfl⟩
      · exact hnone ht
      · obtain rfl := Option.some_injective _ hj
        exact hi' ht
    cases s with
    | none => exact absurd hs hnone
    | some i =>
      by_cases h₁ : some (i + 1) ∈ V
      · -- If `some (i + 1)` satisfies `α`, then `some (i + 2)` does not, so `some (i + 1)` is
        -- minimal.
        refine .inr ⟨some (i + 1), hmin _ h₁ fun h₂ ↦ ?_, i, rfl, .inr rfl⟩
        obtain ⟨j, hj⟩ := hnot
        have hcases : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by decide
        rcases hcases i j with rfl | rfl | rfl
        exacts [hj hs, hj h₁, hj h₂]
      · exact .inl (hmin i hs h₁)

/-- In `loopModel`, each atom has the next one as a consequence. -/
theorem loopModel_infers (i : Fin 3) : loopModel.Infers (.atom i) (.atom (i + 1)) := by
  intro s hs
  cases s with
  | none =>
    -- In the state `none`, the atom `i` may be false, if the other two are true.
    refine absurd (hs.1 {i + 1, i + 1 + 1} ⟨i + 1, by simp, by simp⟩) ?_
    have : ∀ i : Fin 3, ¬(i = i + 1 ∨ i = i + 1 + 1) := by decide
    exact this i
  | some j =>
    by_cases hji : j = i
    · -- In the state `i` the atom `i + 1` is true.
      exact hji ▸ fun I hI ↦ hI.2
    · -- In a different state `j` that satisfies the atom `i`, this is the atom `j + 1`. Then the
      -- state `i` is preferred.
      have hij : i = j + 1 := by
        have h : i ∈ ({j, j + 1} : Set (Fin 3)) := hs.1 {j, j + 1} ⟨by simp, by simp⟩
        exact h.resolve_left fun h ↦ hji h.symm
      exact absurd ⟨j, rfl, .inr (hij ▸ rfl)⟩ (hs.2 (some i) fun I hI ↦ hI.1)

/-- Loop is not a derived rule of the system C. So CL is strictly stronger than C. Kraus, Lehmann,
Magidor (1990), Lemma 4.5. -/
theorem exists_isCumulative_not_loop : ∃ R : Formula (Fin 3) → Formula (Fin 3) → Prop,
    IsCumulative (satisfactionSystem (Fin 3)).toConsequenceSystem R ∧ ¬Rule.Loop R := by
  refine ⟨loopModel.Infers, loopModel.isCumulative_infers, fun h ↦ ?_⟩
  -- The atoms `0`, `1` and `2` form a circle of consequences. By Loop, `2` would be a consequence
  -- of `0`.
  have h₀₂ := h 2 (fun i ↦ .atom (Fin.ofNat 3 i)) (fun i _ ↦ by
    have := loopModel_infers (Fin.ofNat 3 i)
    simpa [Fin.ofNat, Fin.add_def] using this) (loopModel_infers 2)
  -- But the state `some 0` is minimal for the atom `0`, and the atom `2` may be false there.
  have hmin : IsMinimalIn loopModel.prec (loopModel.states (.atom 0)) (some 0) := by
    refine ⟨fun I hI ↦ hI.1, ?_⟩
    rintro t ht ⟨i, hi, rfl | rfl⟩
    · have h : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := ht {1, 2} ⟨1, by simp, by simp⟩
      simp at h
    · obtain rfl := Option.some_injective _ hi
      have h : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := ht {1, 2} ⟨by simp, by simp⟩
      simp at h
  have h : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h₀₂ _ hmin {0, 1} ⟨by simp, by simp⟩
  simp at h

/-- Or is not a derived rule of the system CM. So CM does not contain P, and M is strictly stronger
than CM. Kraus, Lehmann, Magidor (1990), Section 6.2. -/
theorem exists_isCumulativeMonotonic_not_or : ∃ R : Formula (Fin 2) → Formula (Fin 2) → Prop,
    IsCumulativeMonotonic (satisfactionSystem (Fin 2)).toConsequenceSystem R ∧ ¬Rule.Or R := by
  -- Take a single state in which the interpretations `{0}` and `{1}` are possible.
  let W : CumulativeModel (satisfactionSystem (Fin 2)) Unit :=
    { label := fun _ ↦ {{0}, {1}}
      label_nonempty := fun _ ↦ ⟨{0}, .inl rfl⟩
      prec := fun _ _ ↦ False
      smooth := fun _ _ hs ↦ .inl ((isMinimalIn_of_empty fun _ _ ↦ id).2 hs) }
  have hW : W.IsSimple := fun _ _ ↦ id
  refine ⟨W.Infers, hW.isCumulativeMonotonic_infers, fun h ↦ ?_⟩
  -- The state satisfies neither the atom `0` nor the atom `1`, so both have the consequence `⊥`.
  -- But it satisfies their disjunction.
  have h₀ : W.Infers (.atom 0) ⊥ := hW.infers_iff.2 fun s hs ↦ by
    have h : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hs {1} (.inr rfl)
    simp at h
  have h₁ : W.Infers (.atom 1) ⊥ := hW.infers_iff.2 fun s hs ↦ by
    have h : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hs {0} (.inl rfl)
    simp at h
  have hor : () ∈ W.states (.atom 0 ⊔ .atom 1) := by
    rintro I (rfl | rfl)
    · exact .inl rfl
    · exact .inr rfl
  exact hW.infers_iff.1 (h _ _ _ h₀ h₁) hor {0} (.inl rfl)

/-! ### Preferential models -/

/-- A preferential model with finitely many states; then the smoothness condition holds. -/
def finiteModel {n : ℕ} {St : Type*} [Finite St] (label : St → Set (Fin n))
    (prec : St → St → Prop) (h : IsStrictOrder St prec) :
    PreferentialModel (satisfactionSystem (Fin n)) St where
  label := label
  prec := prec
  isStrictOrder := h
  smooth _ := isSmooth_of_wellFounded (Finite.wellFounded_of_trans_of_irrefl prec)
    (fun h₁ h₂ ↦ h.trans _ _ _ h₁ h₂) _

/-- Monotonicity is not a derived rule of the system R. So R does not contain CM, and M is strictly
stronger than R. Kraus, Lehmann, Magidor (1990), Section 6.1, for the system P. -/
theorem exists_isRational_not_monotonicity : ∃ R : Formula (Fin 1) → Formula (Fin 1) → Prop,
    IsRational (satisfactionSystem (Fin 1)).toConsequenceSystem R ∧
      ¬Rule.Monotonicity R (satisfactionSystem (Fin 1)).toConsequenceSystem := by
  -- Take two states: the atom is true in the preferred one, and false in the other one.
  let W := finiteModel (n := 1) (St := Bool) (fun s ↦ if s then ∅ else {0})
    (fun s t ↦ s = false ∧ t = true) { irrefl := by decide, trans := by decide }
  have hranked : W.IsRanked := by
    intro s t u
    change (s = false ∧ t = true) → (u = false ∧ t = true) ∨ (s = false ∧ u = true)
    revert s t u
    decide
  refine ⟨W.Infers, hranked.isRational_infers, fun h ↦ ?_⟩
  -- `⊤ |~ 0`, but not `∼0 |~ 0`.
  have htop : W.Infers ⊤ (.atom 0) := by
    intro s hs
    cases s with
    | false => exact rfl
    | true => exact absurd ⟨rfl, rfl⟩ (hs.2 false trivial)
  have hnot := h (∼(.atom 0)) ⊤ _ (fun I _ _ ↦ trivial) htop true
    ⟨fun h ↦ h, fun t ht hts ↦ ht (by rw [hts.1]; exact rfl)⟩
  exact hnot

/-- Negation rationality is not a derived rule of the system P. Lehmann, Magidor (1992),
Lemma 3.1. -/
theorem exists_isPreferential_not_negationRationality :
    ∃ R : Formula (Fin 2) → Formula (Fin 2) → Prop,
      IsPreferential (satisfactionSystem (Fin 2)).toConsequenceSystem R ∧
        ¬Rule.NegationRationality R := by
  -- Four states with `0 ≺ 1` and `2 ≺ 3`. The atom `1` is true in the even states, and the atom `0`
  -- in the states `0` and `3`.
  let label : Fin 4 → Set (Fin 2) := ![{0, 1}, ∅, {1}, {0}]
  let W := finiteModel label (fun s t ↦ (s = 0 ∧ t = 1) ∨ (s = 2 ∧ t = 3))
    { irrefl := by decide, trans := by decide }
  refine ⟨W.Infers, W.isPreferential_infers, fun h ↦ h ⊤ (.atom 1) (.atom 0) ?_ ?_ ?_⟩
  · -- `⊤ ⊓ 0 |~ 1` fails in the state `3`, since the atom `0` is false in the state `2`.
    intro h'
    have h₃ : (1 : Fin 2) ∈ label 3 := h' 3 ⟨⟨trivial, show (0 : Fin 2) ∈ label 3 from rfl⟩, by
      rintro t ⟨-, ht⟩ (⟨-, h⟩ | ⟨rfl, -⟩)
      · exact absurd h (by decide)
      · have ht' : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := ht
        simp at ht'⟩
    have h₃' : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h₃
    simp at h₃'
  · -- `⊤ ⊓ ∼0 |~ 1` fails in the state `1`, since the atom `0` is true in the state `0`.
    intro h'
    have h₁ : (1 : Fin 2) ∈ label 1 := h' 1 ⟨⟨trivial, fun h ↦ (h : (0 : Fin 2) ∈ (∅ : Set _))⟩, by
      rintro t ⟨-, ht⟩ (⟨rfl, -⟩ | ⟨-, h⟩)
      · exact ht (show (0 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) by simp)
      · exact absurd h (by decide)⟩
    exact h₁
  · -- `⊤ |~ 1` holds, since the minimal states are the even ones.
    intro s hs
    have hcases : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
    rcases hcases s with rfl | rfl | rfl | rfl
    · exact show (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) by simp
    · exact absurd (.inl ⟨rfl, rfl⟩) (hs.2 0 trivial)
    · exact show (1 : Fin 2) ∈ ({1} : Set (Fin 2)) by simp
    · exact absurd (.inr ⟨rfl, rfl⟩) (hs.2 2 trivial)

/-- With the rules of the system P, negation rationality does not imply disjunctive rationality.
Lehmann, Magidor (1992), Lemma 3.3. -/
theorem exists_negationRationality_not_disjunctiveRationality :
    ∃ R : Formula (Fin 3) → Formula (Fin 3) → Prop,
      IsPreferential (satisfactionSystem (Fin 3)).toConsequenceSystem R ∧
        Rule.NegationRationality R ∧ ¬Rule.DisjunctiveRationality R := by
  -- The states are pairs `(x, i)`, where `(x, false)` is preferred to `(x, true)`. In both upper
  -- states `(x, true)` the atoms `0` and `1` are true. In the lower states the atom `2` is true,
  -- and one of the atoms `0` and `1`.
  let label : Bool × Bool → Set (Fin 3) := fun s ↦
    if s.2 then {0, 1} else if s.1 then {1, 2} else {0, 2}
  let W := finiteModel label (fun s t ↦ s.1 = t.1 ∧ s.2 = false ∧ t.2 = true)
    { irrefl := by decide, trans := by decide }
  have hprec : ∀ {s t : Bool × Bool}, W.prec s t → s = (t.1, false) ∧ t = (t.1, true) := by
    rintro ⟨x, i⟩ ⟨y, j⟩ ⟨h₁, h₂, h₃⟩
    exact ⟨Prod.ext h₁ h₂, Prod.ext rfl h₃⟩
  refine ⟨W.Infers, W.isPreferential_infers, fun α β γ hγ hnγ hβ ↦ ?_, fun h ↦ ?_⟩
  · -- Negation rationality: let `α |~ β`, and let `s` be a minimal state for `α ⊓ γ` that does not
    -- satisfy `β`. Then `s` is not minimal for `α`, so it is an upper state, and the lower state on
    -- the same side satisfies `α`.
    simp only [PreferentialModel.Infers, not_forall] at hγ
    obtain ⟨s, hs, hsβ⟩ := hγ
    have hs₁ : (satisfactionSystem (Fin 3)).Sat (W.label s) (α ⊓ γ) := hs.1
    obtain ⟨hsα, hsγ⟩ := (IsClassical.sat_and _ α γ).1 hs₁
    obtain ⟨t, ht, hts⟩ := (W.smooth α s hsα).resolve_left fun h ↦ hsβ (hβ s h)
    obtain ⟨-, hs₂⟩ := hprec hts
    -- Both upper states have the same label. So neither satisfies `β`, both satisfy `α` and `γ`,
    -- and both lower states satisfy `α`.
    have hlabel : ∀ x, W.label (x, true) = W.label s := fun x ↦ by rw [hs₂]; rfl
    have hlow : ∀ x, (satisfactionSystem (Fin 3)).Sat (W.label (x, false)) α := by
      intro x
      obtain ⟨u, hu, hux⟩ := (W.smooth α (x, true) (by
        change (satisfactionSystem (Fin 3)).Sat (W.label (x, true)) α
        rwa [hlabel])).resolve_left fun h ↦ hsβ (hlabel x ▸ hβ _ h)
      exact (hprec hux).1 ▸ hu.1
    -- So a state for `α ⊓ ∼γ` is a lower one. It is minimal for `α`, and satisfies `β`.
    refine hnγ fun r hr ↦ hβ r ?_
    have hr₁ : (satisfactionSystem (Fin 3)).Sat (W.label r) (α ⊓ ∼γ) := hr.1
    obtain ⟨hrα, hrγ⟩ := (IsClassical.sat_and _ α (∼γ)).1 hr₁
    refine ⟨hrα, fun u _ hur ↦ (IsClassical.sat_not _ γ).1 hrγ ?_⟩
    rw [(hprec hur).2, hlabel]
    exact hsγ
  · -- Disjunctive rationality fails: neither `0 |~ 2` nor `1 |~ 2`, because of the upper states.
    refine h (.atom 0) (.atom 1) (.atom 2) (fun h' ↦ ?_) (fun h' ↦ ?_) ?_
    · have h₂ : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
        h' (true, true) ⟨show (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) by simp, fun t ht hts ↦ by
          obtain ⟨rfl, -⟩ := hprec hts
          have ht' : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := ht
          simp at ht'⟩
      simp at h₂
    · have h₂ : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
        h' (false, true) ⟨show (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) by simp, fun t ht hts ↦ by
          obtain ⟨rfl, -⟩ := hprec hts
          have ht' : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := ht
          simp at ht'⟩
      simp at h₂
    · -- But `0 ⊔ 1 |~ 2`: the minimal states are the lower ones.
      rintro ⟨x, i⟩ hs
      cases i with
      | false =>
        cases x with
        | false => exact show (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) by simp
        | true => exact show (2 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) by simp
      | true =>
        refine absurd ⟨rfl, rfl, rfl⟩ (hs.2 (x, false) ?_)
        cases x with
        | false => exact .inl (show (0 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) by simp)
        | true => exact .inr (show (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) by simp)

/-- With the rules of the system P, disjunctive rationality does not imply rational monotonicity.
Lehmann, Magidor (1992), Lemma 3.6, there attributed to Makinson. -/
theorem exists_disjunctiveRationality_not_rationalMonotonicity :
    ∃ R : Formula (Fin 3) → Formula (Fin 3) → Prop,
      IsPreferential (satisfactionSystem (Fin 3)).toConsequenceSystem R ∧
        Rule.DisjunctiveRationality R ∧ ¬Rule.RationalMonotonicity R := by
  -- Three states; in the state `i` only the atom `i` is true, and `1 ≺ 2` is the only preference.
  let W := finiteModel (n := 3) (fun i : Fin 3 ↦ {i}) (fun s t ↦ s = 1 ∧ t = 2)
    { irrefl := by decide, trans := by decide }
  refine ⟨W.Infers, W.isPreferential_infers, fun α β γ hα hβ hγ ↦ ?_, fun h ↦ ?_⟩
  · -- Disjunctive rationality: let `α ⊔ β |~ γ`. A minimal state for `α` or for `β` that does not
    -- satisfy `γ` is not minimal for `α ⊔ β`, so it is the state `2`, and `1` satisfies `α ⊔ β`.
    have key : ∀ δ, (∀ s, (satisfactionSystem (Fin 3)).Sat (W.label s) δ →
        (satisfactionSystem (Fin 3)).Sat (W.label s) (α ⊔ β)) → ¬W.Infers δ γ →
        IsMinimalIn W.prec {s | (satisfactionSystem (Fin 3)).Sat (W.label s) δ} 2 ∧
          (satisfactionSystem (Fin 3)).Sat (W.label 1) (α ⊔ β) := by
      intro δ hδ hn
      simp only [PreferentialModel.Infers, not_forall] at hn
      obtain ⟨s, hs, hsγ⟩ := hn
      obtain ⟨t, ht, rfl, rfl⟩ := (W.smooth (α ⊔ β) s (hδ s hs.1)).resolve_left
        fun h ↦ hsγ (hγ s h)
      exact ⟨hs, ht.1⟩
    obtain ⟨hα₂, h₁⟩ := key α (fun s hs ↦ (IsClassical.sat_or _ α β).2 (.inl hs)) hα
    obtain ⟨hβ₂, -⟩ := key β (fun s hs ↦ (IsClassical.sat_or _ α β).2 (.inr hs)) hβ
    -- So the state `2` is minimal for `α` and for `β`, while `1` satisfies one of them.
    exact ((IsClassical.sat_or _ α β).1 h₁).elim (fun h ↦ hα₂.2 1 h ⟨rfl, rfl⟩)
      fun h ↦ hβ₂.2 1 h ⟨rfl, rfl⟩
  · -- Rational monotonicity fails for `α = 0 ⊔ 1 ⊔ 2`, `β = ∼1` and `γ = ∼2`.
    have hall : ∀ s : Fin 3, (satisfactionSystem (Fin 3)).Sat (W.label s)
        (.atom 0 ⊔ .atom 1 ⊔ .atom 2) := by
      intro s
      have hcases : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
      rcases hcases s with rfl | rfl | rfl
      exacts [.inl (.inl rfl), .inl (.inr rfl), .inr rfl]
    refine h (.atom 0 ⊔ .atom 1 ⊔ .atom 2) (∼(.atom 1)) (∼(.atom 2)) (fun h' ↦ ?_) (fun h' ↦ ?_) ?_
    · -- `α ⊓ ∼1 |~ ∼2` fails in the state `2`, since `1` does not satisfy `∼1`.
      exact h' 2 ⟨⟨hall 2, show ¬(1 : Fin 3) ∈ ({2} : Set (Fin 3)) by simp⟩,
        fun t ht hts ↦ ht.2 (by rw [hts.1]; exact rfl)⟩ rfl
    · -- `α |~ ∼∼1` fails in the state `0`.
      exact h' 0 ⟨hall 0, fun t _ hts ↦ absurd hts.2 (by decide)⟩
        (show ¬(1 : Fin 3) ∈ ({0} : Set (Fin 3)) by simp)
    · -- But `α |~ ∼2`, since the state `2` is not minimal.
      intro s hs hs₂
      have hs₂' : (2 : Fin 3) = s := hs₂
      exact hs.2 1 (hall 1) ⟨rfl, hs₂'.symm⟩

end KLM

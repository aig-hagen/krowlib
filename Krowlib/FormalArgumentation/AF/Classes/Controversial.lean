/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Classes.Coherent
public import Krowlib.FormalArgumentation.AF.Semantics.Reduct
public import Mathlib.Tactic.Choose

/-!
# Uncontroversial and limited controversial argumentation frameworks

An argument `b` indirectly attacks `a` if there is an attack path of odd length from `b` to `a`,
and indirectly defends `a` if there is one of even length. It is controversial with respect to
`a` if both hold. Frameworks without infinite chains of controversial arguments are coherent and
have stable extensions.

## Main definitions

* `AF.IndirectlyAttacks F b a`, `AF.IndirectlyDefends F b a`: `b` indirectly attacks or defends
  `a`, by an attack path of odd or even length.
* `AF.IsControversial F b a`: `b` is controversial with respect to `a`.
* `AF.IsUncontroversial F`: no argument is controversial. Dung (1995), Definition 32(1).
* `AF.IsLimitedControversial F`: there is no infinite sequence of arguments in which each one is
  controversial with respect to its predecessor. Dung (1995), Definition 32(2).

## Main results

* `AF.IsLimitedControversial.isCoherent`: every limited controversial AF is coherent.
  Dung (1995), Theorem 33(1).
* `AF.IsLimitedControversial.exists_isComplete_nonempty`: a limited controversial AF with at least
  one argument has a nonempty complete extension. Dung (1995), Lemma 34.
* `AF.IsLimitedControversial.exists_isStable`: every limited controversial AF has a stable
  extension. Dung (1995), Corollary 36.
* `AF.IsUncontroversial.isCoherent`: every uncontroversial AF is coherent.
  Dung (1995), Theorem 33(2).

## Implementation notes

* Indirect attack and defense are defined with sequences `f : ℕ → U`, of which only the first
  `2n + 2` or `2n + 1` members matter, as in the paper.
* Paths of length `0` count, so every argument indirectly defends itself. The paper does not say
  whether `n = 0` is allowed. Controversy is the same either way: if `a` indirectly attacks
  itself, going twice around that odd closed path gives an even one of positive length. Allowing
  `n = 0` puts `a` into the set of its indirect defenders, as the proof of Lemma 34 needs.
* The paper's `AR'`, the arguments neither in nor attacked by `E`, with the attacks between them,
  is the reduct `F ^ E`.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {a b c : U}

/-! ### Definitions -/

/-- `b` indirectly attacks `a`: there is a finite sequence `a₀, …, a₂ₙ₊₁` with `a = a₀` and
`b = a₂ₙ₊₁` such that `aᵢ₊₁` attacks `aᵢ` for each `0 ≤ i ≤ 2n`. Used in `AF.IsControversial`.
Dung (1995) defines this in the text of Section 2.3. -/
def IndirectlyAttacks (b a : U) : Prop :=
  ∃ n, ∃ f : ℕ → U, f 0 = a ∧ f (2 * n + 1) = b ∧ ∀ i ≤ 2 * n, F.Attacks (f (i + 1)) (f i)

/-- `b` indirectly defends `a`: there is a finite sequence `a₀, …, a₂ₙ` with `a = a₀` and
`b = a₂ₙ` such that `aᵢ₊₁` attacks `aᵢ` for each `0 ≤ i < 2n`. Used in `AF.IsControversial`.
Dung (1995) defines this in the text of Section 2.3. -/
def IndirectlyDefends (b a : U) : Prop :=
  ∃ n, ∃ f : ℕ → U, f 0 = a ∧ f (2 * n) = b ∧ ∀ i < 2 * n, F.Attacks (f (i + 1)) (f i)

/-- `b` is controversial with respect to `a`: `b` indirectly attacks and indirectly defends `a`.
Used in `AF.IsUncontroversial` and `AF.IsLimitedControversial`.
Dung (1995) defines this in the text of Section 2.3. -/
def IsControversial (b a : U) : Prop := F.IndirectlyAttacks b a ∧ F.IndirectlyDefends b a

/-- `F` is uncontroversial: none of its arguments is controversial (with respect to some
argument). Dung (1995), Definition 32(1). -/
def IsUncontroversial : Prop := ∀ b a, ¬F.IsControversial b a

/-- `F` is limited controversial: there exists no infinite sequence of arguments
`a₀, …, aₙ, …` such that `aᵢ₊₁` is controversial with respect to `aᵢ`.
Dung (1995), Definition 32(2). -/
def IsLimitedControversial : Prop := ¬∃ f : ℕ → U, ∀ i, F.IsControversial (f (i + 1)) (f i)

variable {F}

/-! ### Indirect attack and defense -/

/-- An attack sequence `f 0, …, f m` can be extended by an attacker `c` of its last member. Used for
`AF.IndirectlyDefends.indirectlyAttacks` and `AF.IndirectlyAttacks.indirectlyDefends`. -/
theorem exists_seq_snoc {f : ℕ → U} {m : ℕ} (hf : ∀ i < m, F.Attacks (f (i + 1)) (f i))
    (hc : F.Attacks c (f m)) :
    ∃ g : ℕ → U, g 0 = f 0 ∧ g (m + 1) = c ∧ ∀ i < m + 1, F.Attacks (g (i + 1)) (g i) := by
  -- Keep `f` up to position `m`, then continue with `c`.
  refine ⟨fun i ↦ if i ≤ m then f i else c, by simp, by simp, fun i hi ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · -- Case `i < m`: an attack of `f`.
    simp [Nat.succ_le_of_lt hi, hi.le, hf i hi]
  · -- Case `i = m`: `c` attacks `f m`.
    have h : ¬i + 1 ≤ i := by omega
    simpa [h] using hc

/-- If `b` indirectly defends `a` and `c` attacks `b`, then `c` indirectly attacks `a`. -/
theorem IndirectlyDefends.indirectlyAttacks (h : F.IndirectlyDefends b a)
    (hcb : F.Attacks c b) : F.IndirectlyAttacks c a := by
  -- Extend the path of length `2n` from `a` to `b` by `c`.
  obtain ⟨n, f, hf0, hfn, hf⟩ := h
  obtain ⟨g, hg0, hgc, hg⟩ := exists_seq_snoc hf (by rw [hfn]; exact hcb)
  exact ⟨n, g, hg0.trans hf0, hgc, fun i hi ↦ hg i (Nat.lt_succ_of_le hi)⟩

/-- If `b` indirectly attacks `a` and `c` attacks `b`, then `c` indirectly defends `a`. -/
theorem IndirectlyAttacks.indirectlyDefends (h : F.IndirectlyAttacks b a)
    (hcb : F.Attacks c b) : F.IndirectlyDefends c a := by
  -- Extend the path of length `2n + 1` from `a` to `b` by `c`.
  obtain ⟨n, f, hf0, hfn, hf⟩ := h
  obtain ⟨g, hg0, hgc, hg⟩ := exists_seq_snoc (m := 2 * n + 1)
    (fun i hi ↦ hf i (Nat.lt_succ_iff.1 hi)) (by rw [hfn]; exact hcb)
  -- The new path has length `2(n + 1)`.
  have hlen : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
  exact ⟨n + 1, g, hg0.trans hf0, hlen ▸ hgc, hlen ▸ hg⟩

/-! ### Limited controversial frameworks -/

/-- Let `F` be a limited controversial argumentation framework with at least one argument. Then
there exists at least a nonempty complete extension `E` of `F`. Dung (1995), Lemma 34.

Deviation: the paper does not assume that `F` has an argument, but the lemma fails for the empty
framework. -/
theorem IsLimitedControversial.exists_isComplete_nonempty (hlc : F.IsLimitedControversial)
    (hne : F.args.Nonempty) : ∃ E, F.IsComplete E ∧ E.Nonempty := by
  -- If the grounded extension is not empty, then the lemma is proved.
  obtain ⟨GE, hgr⟩ := F.exists_isGrounded
  by_cases hGE : GE.Nonempty
  · exact ⟨GE, hgr.isComplete, hGE⟩
  -- Otherwise each argument is attacked by some argument: an unattacked one is defended by `GE`,
  -- hence in `GE = Γ(GE)`.
  have hatt : ∀ b ∈ F.args, ∃ c, F.Attacks c b := by
    intro b hb
    by_contra hno
    push Not at hno
    have hbG : b ∈ GE := by
      rw [hgr.1]
      exact ⟨hb, fun c hcb ↦ absurd hcb (hno c)⟩
    exact hGE ⟨b, hbG⟩
  -- There is an argument `a` such that no `b` is controversial with respect to `a`: otherwise
  -- repeatedly choosing such a `b` gives an infinite sequence, against limited controversy.
  obtain ⟨a, ha, hnc⟩ : ∃ a ∈ F.args, ∀ b, ¬F.IsControversial b a := by
    by_contra hall
    push Not at hall
    have hstep : ∀ a : F.args, ∃ b : F.args, F.IsControversial b a := by
      rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := hall a ha
      -- `b` is an argument: it attacks the previous member of its path to `a`.
      obtain ⟨n, f, -, hfb, hf⟩ := hb.1
      exact ⟨⟨b, hfb ▸ (F.att_subset (hf (2 * n) le_rfl)).1⟩, hb⟩
    choose g hg using hstep
    obtain ⟨a₀, ha₀⟩ := hne
    refine hlc ⟨fun n ↦ (g^[n] ⟨a₀, ha₀⟩ : U), fun n ↦ ?_⟩
    -- The `(n + 1)`-th member is the chosen controversial argument for the `n`-th one.
    simp only [Function.iterate_succ_apply']
    exact hg _
  -- The set `S` of arguments that indirectly defend `a` is admissible and contains `a`.
  let S : Set U := {b | b ∈ F.args ∧ F.IndirectlyDefends b a}
  have hadm : F.IsAdmissible S := by
    refine ⟨⟨fun b hb ↦ hb.1, ?_⟩, ?_⟩
    · -- Conflict-free: if `b` attacks `b'`, both indirectly defending `a`, then `b` also
      -- indirectly attacks `a`, so it is controversial with respect to `a`.
      rintro b hb b' hb' hbb'
      exact hnc b ⟨hb'.2.indirectlyAttacks hbb', hb.2⟩
    · -- Defense: an attacker `t` of a member `b` is attacked by some `c`, which indirectly defends
      -- `a` via `t` and `b`.
      rintro b hb t htb
      obtain ⟨c, hct⟩ := hatt t (F.att_subset htb).1
      exact ⟨c, ⟨(F.att_subset hct).1, (hb.2.indirectlyAttacks htb).indirectlyDefends hct⟩, hct⟩
  -- Let `E` be the least complete extension containing `S`.
  obtain ⟨E, ⟨hco, hSE⟩, -⟩ := hadm.exists_isLeast_isComplete_superset
  -- `a ∈ S`, by the path `a₀ = a` of length `0`.
  exact ⟨E, hco, a, hSE ⟨ha, 0, fun _ ↦ a, rfl, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩⟩

/-- Every limited controversial argumentation framework is coherent. Dung (1995), Theorem 33(1). -/
theorem IsLimitedControversial.isCoherent (hlc : F.IsLimitedControversial) : F.IsCoherent := by
  -- Assume that `E` is a preferred extension which is not stable.
  intro E hpr
  by_contra hst
  have hadm := hpr.isAdmissible
  -- The set `AR'` of arguments neither in nor attacked by `E` is nonempty, since `E` is not stable.
  have hne : (F ^ E).args.Nonempty := by
    by_contra hemp
    refine hst ⟨hadm.isConflictFree, fun a ha haE ↦ ?_⟩
    by_contra haA
    exact hemp ⟨a, by rw [reduct_args]; exact ⟨ha, fun h ↦ (mem_range.1 h).elim haE haA⟩⟩
  -- `AF' = F ^ E` is limited controversial: its attack paths are attack paths of `F`, so a sequence
  -- of controversial arguments in it is one in `F`.
  have hlc' : (F ^ E).IsLimitedControversial := by
    rintro ⟨f, hf⟩
    refine hlc ⟨f, fun i ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨n, g, h0, hn, hg⟩ := (hf i).1
      exact ⟨n, g, h0, hn, fun j hj ↦ (reduct_le E).2 (hg j hj)⟩
    · obtain ⟨n, g, h0, hn, hg⟩ := (hf i).2
      exact ⟨n, g, h0, hn, fun j hj ↦ (reduct_le E).2 (hg j hj)⟩
  -- From Lemma 34, there exists a nonempty complete extension `E'` of `AF'`.
  obtain ⟨E', hco', b, hb⟩ := hlc'.exists_isComplete_nonempty hne
  -- `E ∪ E'` is again admissible in `F`, so it is contained in `E` by maximality.
  have hbE : b ∈ E :=
    hpr.2 (hadm.union_reduct hco'.isAdmissible) subset_union_left (subset_union_right hb)
  -- Contradiction: `b ∈ E'` is an argument of `F ^ E`, so `b ∉ E`.
  have hbR := hco'.isAdmissible.isConflictFree.subset_args hb
  rw [reduct_args] at hbR
  exact hbR.2 (mem_range.2 (.inl hbE))

/-- Every limited controversial argumentation framework possesses at least one stable extension.
Dung (1995), Corollary 36. -/
theorem IsLimitedControversial.exists_isStable (hlc : F.IsLimitedControversial) :
    ∃ E, F.IsStable E :=
  -- It is coherent by Theorem 33(1), and a coherent AF has a stable extension.
  hlc.isCoherent.exists_isStable

/-- Every uncontroversial argumentation framework is coherent. Dung (1995), Theorem 33(2), first
part. -/
theorem IsUncontroversial.isCoherent (hunc : F.IsUncontroversial) : F.IsCoherent :=
  -- It is limited controversial: the first member of such a sequence would be controversial.
  IsLimitedControversial.isCoherent fun ⟨_, hf⟩ ↦ hunc _ _ (hf 0)

end AF

/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Bengel
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Grounded
public import Krowlib.FormalArgumentation.AF.Semantics.Stable
public import Mathlib.Tactic.Choose

/-!
# Well-founded argumentation frameworks

## Main definitions

* `AF.IsWellFounded F`: there is no infinite sequence of arguments in which each one attacks its
  predecessor. Dung (1995), Definition 29.

## Main results

* `AF.IsWellFounded.exists_unique_isComplete`: a well-founded AF has exactly one complete
  extension, and it is grounded, preferred and stable. Dung (1995), Theorem 30.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U)

/-- `F` is well-founded: there exists no infinite sequence `a₀, a₁, …, aₙ, …` such that for each
`i`, `aᵢ₊₁` attacks `aᵢ`. Dung (1995), Definition 29.

A well-founded AF has no cycles, since going around a cycle forever gives such a sequence. For
finite AFs the converse holds as well; for infinite ones it does not (`n + 1 → n` on `ℕ`). -/
def IsWellFounded : Prop := ¬∃ f : ℕ → U, ∀ i, F.Attacks (f (i + 1)) (f i)

variable {F}

/-- Every well-founded argumentation framework has exactly one complete extension, which is
grounded, preferred and stable. Dung (1995), Theorem 30. -/
theorem IsWellFounded.exists_unique_isComplete (hwf : F.IsWellFounded) :
    ∃ E, (∀ E', F.IsComplete E' ↔ E' = E) ∧ F.IsGrounded E ∧ F.IsPreferred E ∧ F.IsStable E := by
  -- Take the grounded extension `G`.
  obtain ⟨G, hgr⟩ := F.exists_isGrounded
  -- The main step: the grounded extension `G` is stable.
  have hst : F.IsStable G := by
    -- `G` is conflict-free, since it is complete; let `a` be an argument outside `G`.
    refine ⟨hgr.isComplete.isAdmissible.isConflictFree, fun a ha haG ↦ ?_⟩
    -- Assume the contrary, i.e. the set `S` of arguments neither in `G` nor attacked by `G` is
    -- nonempty.
    by_contra haS
    let S : Set U := {a | a ∈ F.args ∧ a ∉ G ∧ a ∉ G⁺_F}
    -- Each `a ∈ S` is attacked by some `b ∈ S`: since `a ∉ G = Γ(G)`, some attacker `b` of `a`
    -- is not attacked by `G`, and `b ∉ G`, as otherwise `G` would attack `a`.
    have hstep : ∀ a : S, ∃ b : S, F.Attacks b a := by
      rintro ⟨a, ha, haG, haA⟩
      -- `a` is not acceptable with respect to `G`, since `G = Γ(G)` and `a ∉ G`.
      have hndef : ¬F.Defends G a := fun hdef ↦ haG (hgr.1 ▸ ⟨ha, hdef⟩)
      -- So some attacker `b` of `a` is not attacked by `G`.
      obtain ⟨b, hba, hbA⟩ : ∃ b, F.Attacks b a ∧ b ∉ G⁺_F := by
        simpa [Defends] using hndef
      -- `b` is an argument, and `b ∉ G`, as otherwise `G` would attack `a`.
      exact ⟨⟨b, (F.att_subset hba).1, fun hbG ↦ haA ⟨b, hbG, hba⟩, hbA⟩, hba⟩
    -- Thus there exists an infinite sequence in `S` in which each member attacks the previous one,
    -- obtained by repeatedly choosing an attacker. Contradiction!
    choose g hg using hstep
    refine hwf ⟨fun n ↦ (g^[n] ⟨a, ha, haG, haS⟩ : U), fun n ↦ ?_⟩
    -- The `(n + 1)`-th member is the chosen attacker of the `n`-th one.
    simp only [Function.iterate_succ_apply']
    exact hg _
  -- `G` is grounded, preferred (Lemma 15) and stable; it remains to show that it is the only
  -- complete extension.
  refine ⟨G, fun E' ↦ ⟨fun hco ↦ ?_, ?_⟩, hgr, hst.isPreferred, hst⟩
  · -- A complete `E'` contains `G` (Theorem 25(2)). A member of `E'` outside `G` would be
    -- attacked by `G ⊆ E'`, a conflict inside `E'`.
    have hGE := hgr.subset_of_isComplete hco
    refine Subset.antisymm (fun a haE ↦ ?_) hGE
    by_contra haG
    -- `E'` is conflict-free, and some `b ∈ G` attacks `a` since `G` is stable.
    have hcf := hco.isAdmissible.isConflictFree
    obtain ⟨b, hbG, hba⟩ := hst.mem_attacked a (hcf.subset_args haE) haG
    exact hcf.not_attacks b (hGE hbG) a haE hba
  · -- `G` itself is complete (Theorem 25(2)).
    rintro rfl
    exact hgr.isComplete

end AF

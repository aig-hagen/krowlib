/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Klein
-/
module

public import Krowlib.FormalArgumentation.AF.Semantics.Basic

/-!
# Credulous and skeptical acceptance

Given an extension-based semantics `σ`, an argument `a` is credulously accepted in `F` if it
belongs to at least one `σ`-extension of `F`, and skeptically accepted if it is an argument of `F`
and belongs to every `σ`-extension of `F`.

## Main definitions

* `AF.CredulouslyAccepted F σ a`: `a` belongs to some `σ`-extension of `F`.
* `AF.SkepticallyAccepted F σ a`: `a ∈ F.args` and `a` belongs to every `σ`-extension of `F`.
* `AF.credulous F σ`: the set of credulously accepted arguments of `F` under `σ`.
* `AF.skeptical F σ`: the set of skeptically accepted arguments of `F` under `σ`.

## Main results

* `AF.credulous_eq_sUnion`: `F.credulous σ = ⋃₀ (σ F)`.
* `AF.skeptical_eq_args_inter_sInter`: `F.skeptical σ = F.args ∩ ⋂₀ (σ F)`.
* `AF.SkepticallyAccepted.credulouslyAccepted`: if `σ F` is nonempty, skeptical acceptance implies
  credulous acceptance.
* `AF.CredulouslyAccepted.mono`: more extensions mean more credulously accepted arguments.
* `AF.credulouslyAccepted_preferred_iff_admissible`: credulous preferred acceptance coincides with
  credulous admissible acceptance.
* `AF.skepticallyAccepted_complete_iff_mem_grounded`: skeptical complete acceptance coincides with
  membership in the grounded extension.
* `AF.skepticallyAccepted_semiStable_of_mem_grounded`: members of the grounded extension are
  skeptically accepted under semi-stable semantics. Caminada (2006), Theorem 5(1).

## Implementation notes

If `σ F` is empty, every argument of `F` is skeptically accepted.

## References

* M. Caminada, *Semi-stable semantics*, COMMA 2006.
* W. Dvořák, P. E. Dunne, *Computational problems in formal argumentation and their
  complexity*, in: Handbook of Formal Argumentation, College Publications (2018).
* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
  reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995).
-/

@[expose] public section

open Set

namespace AF

variable {U : Type*} (F : AF U) {σ τ : Semantics U} {a : U}

/-! ### Definitions -/

/-- `a` is credulously accepted in `F` under semantics `σ`: there exists a `σ`-extension of `F`
containing `a`. Dvořák, Dunne (2018). -/
def CredulouslyAccepted (σ : Semantics U) (a : U) : Prop :=
  ∃ E ∈ σ F, a ∈ E

/-- `a` is skeptically accepted in `F` under semantics `σ`: `a` is an argument of `F` and belongs
to every `σ`-extension of `F`. Dvořák, Dunne (2018).

Convention: if `σ F` is empty, every argument `a ∈ F.args` is vacuously skeptically accepted,
while elements outside `F.args` are not. -/
def SkepticallyAccepted (σ : Semantics U) (a : U) : Prop :=
  a ∈ F.args ∧ ∀ E ∈ σ F, a ∈ E

/-- The set of all credulously accepted arguments of `F` under `σ`. -/
def credulous (σ : Semantics U) : Set U :=
  {a | F.CredulouslyAccepted σ a}

/-- The set of all skeptically accepted arguments of `F` under `σ`. -/
def skeptical (σ : Semantics U) : Set U :=
  {a | F.SkepticallyAccepted σ a}

variable {F}

/-! ### Basic characterizations -/

/-- `a` is in the set of credulously accepted arguments iff it is credulously accepted. -/
@[simp] theorem mem_credulous : a ∈ F.credulous σ ↔ F.CredulouslyAccepted σ a := Iff.rfl

/-- `a` is in the set of skeptically accepted arguments iff it is skeptically accepted. -/
@[simp] theorem mem_skeptical : a ∈ F.skeptical σ ↔ F.SkepticallyAccepted σ a := Iff.rfl

/-- Credulous acceptance is the union of all extensions. -/
theorem credulous_eq_sUnion : F.credulous σ = ⋃₀ (σ F) := by
  ext a
  simp [CredulouslyAccepted]

/-- Skeptical acceptance is the intersection of all extensions, restricted to `F.args`. -/
theorem skeptical_eq_args_inter_sInter : F.skeptical σ = F.args ∩ ⋂₀ (σ F) := by
  ext a
  simp [SkepticallyAccepted]

/-! ### General relationships -/

/-- If at least one `σ`-extension exists, skeptical acceptance implies credulous acceptance. -/
theorem SkepticallyAccepted.credulouslyAccepted
    (h : F.SkepticallyAccepted σ a) (hne : (σ F).Nonempty) :
    F.CredulouslyAccepted σ a := by
  obtain ⟨E, hE⟩ := hne
  exact ⟨E, hE, h.2 E hE⟩

/-- Credulous acceptance is monotone in the semantics: more extensions mean more credulously
accepted arguments. -/
theorem CredulouslyAccepted.mono
    (h : F.CredulouslyAccepted σ a) (hστ : σ F ⊆ τ F) :
    F.CredulouslyAccepted τ a := by
  obtain ⟨E, hE, haE⟩ := h
  exact ⟨E, hστ hE, haE⟩

/-! ### Concrete semantics -/

/-- Credulous acceptance under preferred semantics coincides with credulous acceptance under
admissible semantics. Follows from Dung (1995), Theorem 11(2). -/
theorem credulouslyAccepted_preferred_iff_admissible :
    F.CredulouslyAccepted Semantics.preferred a ↔ F.CredulouslyAccepted Semantics.admissible a := by
  constructor
  · intro h
    exact h.mono fun E hE ↦ hE.isAdmissible
  · rintro ⟨S, hS, haS⟩
    obtain ⟨E, hSE, hE⟩ := hS.exists_isPreferred_superset
    exact ⟨E, hE, hSE haS⟩

/-- Skeptical acceptance under complete semantics coincides with membership in the grounded
extension. Follows from Dung (1995), Theorem 25(2). -/
theorem skepticallyAccepted_complete_iff_mem_grounded {E : Set U} (hgr : F.IsGrounded E) :
    F.SkepticallyAccepted Semantics.complete a ↔ a ∈ E := by
  constructor
  · intro h
    exact h.2 E hgr.isComplete
  · intro haE
    exact ⟨hgr.isComplete.isAdmissible.isConflictFree.subset_args haE,
      fun E' hE' ↦ hgr.subset_of_isComplete hE' haE⟩

/-- If `a` is in the grounded extension, then `a` is in every semi-stable extension.
Caminada (2006), Theorem 5(1). -/
theorem skepticallyAccepted_semiStable_of_mem_grounded {E : Set U} (hgr : F.IsGrounded E)
    (haE : a ∈ E) : F.SkepticallyAccepted Semantics.semiStable a := by
  -- `a` is in every complete extension, since the grounded extension is a subset of each of them.
  have hco := (skepticallyAccepted_complete_iff_mem_grounded hgr).2 haE
  -- Each semi-stable extension is a complete extension.
  exact ⟨hco.1, fun E' hss ↦ hco.2 E' hss.isComplete⟩

end AF

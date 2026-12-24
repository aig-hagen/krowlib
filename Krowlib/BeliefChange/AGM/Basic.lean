/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.Classical

/-!
# AGM belief change: the postulates

The postulates for contraction and revision of belief sets by Alchourrón, Gärdenfors and Makinson,
over an arbitrary Tarskian logic.

## Main definitions

* `AGM.Contraction.Closure`, `Inclusion`, `Vacuity`, `Success`, `Recovery`, `Extensionality`: the
  basic postulates for contraction, (K⁻1)–(K⁻6).
* `AGM.Contraction.ConjunctiveOverlap`, `ConjunctiveInclusion`: the supplementary postulates for
  contraction, (K⁻7) and (K⁻8).
* `AGM.Revision.Closure`, `Success`, `Inclusion`, `Vacuity`, `Consistency`, `Extensionality`: the
  basic postulates for revision, (K*1)–(K*6).
* `AGM.Revision.Superexpansion`, `Subexpansion`: the supplementary postulates for revision, (K*7)
  and (K*8).
* `AGM.IsWithdrawal`, `AGM.IsBasicContraction`, `AGM.IsContraction`: the operations that satisfy the
  basic postulates without recovery, the basic postulates, and all postulates for contraction.
* `AGM.IsBasicRevision`, `AGM.IsRevision`: the same for revision.

## Conventions

* `C` is the consequence operator of the underlying logic; belief sets `K`, i.e. sets of formulas
  with `C.IsClosed K`; formulas `φ`, `ψ`; contractions `con` and revisions `rev` of `K`, so `con φ`
  stands for `K ÷ φ` and `rev φ` for `K ∗ φ`.
* The expansion `K + φ` is `C (insert φ K)`, i.e. `Cn(K ∪ {φ})`. Gärdenfors (1988), Theorem 3.1.

## Implementation notes

* **The belief set is fixed.** The postulates only ever relate changes of the same belief set, so an
  operation is a function `L → Set L` for a given `K`. An operation for all belief sets satisfies a
  postulate iff its restriction to each belief set does. That `K` is a belief set is a hypothesis of
  the theorems, not of the postulates.
* **One definition per postulate**, named as in Fermé, Hansson (2011), Table 1, since the numbering
  differs: Alchourrón, Gärdenfors, Makinson (1985) call recovery (÷6) and extensionality (÷5),
  Gärdenfors (1988) calls them (K⁻5) and (K⁻6). The docstrings give both numbers. The six revision
  postulates of the 1985 paper differ from the later ones, which are used here.
* **Few assumptions on the logic.** The definitions need connectives, but not that they behave
  classically. The theorems state which assumptions they need, up to those of Alchourrón,
  Gärdenfors, Makinson (1985), Section 1, which are `C.IsClassical` and `C.IsCompact`.

## References

* C. E. Alchourrón, P. Gärdenfors, D. Makinson, *On the logic of theory change: partial meet
  contraction and revision functions*, Journal of Symbolic Logic 50 (1985).
* E. Fermé, S. O. Hansson, *AGM 25 years: twenty-five years of research in belief change*, Journal
  of Philosophical Logic 40 (2011).
* P. Gärdenfors, *Knowledge in Flux: Modeling the Dynamics of Epistemic States*, MIT Press (1988).
-/

@[expose] public section

namespace AGM

open Tarskian

variable {L : Type*} (C : ConsequenceSystem L) (K : Set L)

/-! ### Postulates for contraction -/

namespace Contraction

variable (con : L → Set L)

/-- Closure: `K ÷ φ` is a belief set. Gärdenfors (1988), (K⁻1); Alchourrón, Gärdenfors, Makinson
(1985), (÷1). -/
def Closure : Prop := ∀ φ, C.IsClosed (con φ)

/-- Inclusion: `K ÷ φ ⊆ K`. Gärdenfors (1988), (K⁻2); Alchourrón, Gärdenfors, Makinson (1985),
(÷2). -/
def Inclusion : Prop := ∀ φ, con φ ⊆ K

/-- Vacuity: if `φ ∉ K`, then `K ÷ φ = K`. Gärdenfors (1988), (K⁻3); Alchourrón, Gärdenfors,
Makinson (1985), (÷3), with `φ ∉ Cn(K)`, which is the same for belief sets. -/
def Vacuity : Prop := ∀ φ, φ ∉ K → con φ = K

/-- Success: if `φ` is not a tautology, then `φ ∉ K ÷ φ`. Gärdenfors (1988), (K⁻4); Alchourrón,
Gärdenfors, Makinson (1985), (÷4), with `φ ∉ Cn(K ÷ φ)`, which is the same given closure. -/
def Success : Prop := ∀ φ, φ ∉ C ∅ → φ ∉ con φ

/-- Recovery: `K ⊆ (K ÷ φ) + φ`. Alchourrón, Gärdenfors, Makinson (1985), (÷6); Gärdenfors (1988),
(K⁻5), with the condition `φ ∈ K`, which vacuity makes superfluous. -/
def Recovery : Prop := ∀ φ, K ⊆ C (insert φ (con φ))

/-- Extensionality: if `φ` and `ψ` are equivalent, then `K ÷ φ = K ÷ ψ`. Alchourrón, Gärdenfors,
Makinson (1985), (÷5), there called preservation; Gärdenfors (1988), (K⁻6), where equivalence means
that `φ ⇔ ψ` is a tautology (see `ConsequenceSystem.singleton_eq_iff_iff_mem`). -/
def Extensionality : Prop := ∀ φ ψ, C {φ} = C {ψ} → con φ = con ψ

variable [Connectives L]

/-- Conjunctive overlap: `(K ÷ φ) ∩ (K ÷ ψ) ⊆ K ÷ (φ ⊓ ψ)`. Gärdenfors (1988), (K⁻7); Alchourrón,
Gärdenfors, Makinson (1985), (÷7). -/
def ConjunctiveOverlap : Prop := ∀ φ ψ, con φ ∩ con ψ ⊆ con (φ ⊓ ψ)

/-- Conjunctive inclusion: if `φ ∉ K ÷ (φ ⊓ ψ)`, then `K ÷ (φ ⊓ ψ) ⊆ K ÷ φ`. Gärdenfors (1988),
(K⁻8); Alchourrón, Gärdenfors, Makinson (1985), (÷8). -/
def ConjunctiveInclusion : Prop := ∀ φ ψ, φ ∉ con (φ ⊓ ψ) → con (φ ⊓ ψ) ⊆ con φ

end Contraction

/-- `con` is a withdrawal function for `K`: it satisfies the basic postulates for contraction except
recovery. Gärdenfors (1988), Section 3.6, following Makinson. -/
structure IsWithdrawal (con : L → Set L) : Prop where
  /-- `K ÷ φ` is a belief set. -/
  closure : Contraction.Closure C con
  /-- `K ÷ φ ⊆ K`. -/
  inclusion : Contraction.Inclusion K con
  /-- If `φ ∉ K`, then `K ÷ φ = K`. -/
  vacuity : Contraction.Vacuity K con
  /-- If `φ` is not a tautology, then `φ ∉ K ÷ φ`. -/
  success : Contraction.Success C con
  /-- Equivalent formulas lead to the same contraction. -/
  extensionality : Contraction.Extensionality C con

/-- `con` satisfies the basic postulates for contraction of `K`. Gärdenfors (1988), (K⁻1)–(K⁻6);
Alchourrón, Gärdenfors, Makinson (1985), (÷1)–(÷6). -/
structure IsBasicContraction (con : L → Set L) : Prop extends IsWithdrawal C K con where
  /-- `K ⊆ (K ÷ φ) + φ`. -/
  recovery : Contraction.Recovery C K con

/-- `con` satisfies the basic and the supplementary postulates for contraction of `K`.
Gärdenfors (1988), (K⁻1)–(K⁻8); Alchourrón, Gärdenfors, Makinson (1985), (÷1)–(÷8). -/
structure IsContraction [Connectives L] (con : L → Set L) : Prop
    extends IsBasicContraction C K con where
  /-- `(K ÷ φ) ∩ (K ÷ ψ) ⊆ K ÷ (φ ⊓ ψ)`. -/
  conjunctiveOverlap : Contraction.ConjunctiveOverlap con
  /-- If `φ ∉ K ÷ (φ ⊓ ψ)`, then `K ÷ (φ ⊓ ψ) ⊆ K ÷ φ`. -/
  conjunctiveInclusion : Contraction.ConjunctiveInclusion con

/-! ### Postulates for revision -/

namespace Revision

variable (rev : L → Set L)

/-- Closure: `K ∗ φ` is a belief set. Gärdenfors (1988), (K*1). -/
def Closure : Prop := ∀ φ, C.IsClosed (rev φ)

/-- Success: `φ ∈ K ∗ φ`. Gärdenfors (1988), (K*2). -/
def Success : Prop := ∀ φ, φ ∈ rev φ

/-- Inclusion: `K ∗ φ ⊆ K + φ`. Gärdenfors (1988), (K*3). -/
def Inclusion : Prop := ∀ φ, rev φ ⊆ C (insert φ K)

/-- Extensionality: if `φ` and `ψ` are equivalent, then `K ∗ φ = K ∗ ψ`. Gärdenfors (1988), (K*6),
where equivalence means that `φ ⇔ ψ` is a tautology (see
`ConsequenceSystem.singleton_eq_iff_iff_mem`). -/
def Extensionality : Prop := ∀ φ ψ, C {φ} = C {ψ} → rev φ = rev ψ

variable [Connectives L]

/-- Vacuity: if `∼φ ∉ K`, then `K + φ ⊆ K ∗ φ`. Gärdenfors (1988), (K*4). -/
def Vacuity : Prop := ∀ φ, ∼φ ∉ K → C (insert φ K) ⊆ rev φ

/-- Consistency: `K ∗ φ` is the inconsistent belief set iff `∼φ` is a tautology.
Gärdenfors (1988), (K*5). -/
def Consistency : Prop := ∀ φ, rev φ = Set.univ ↔ ∼φ ∈ C ∅

/-- Superexpansion: `K ∗ (φ ⊓ ψ) ⊆ (K ∗ φ) + ψ`. Gärdenfors (1988), (K*7). -/
def Superexpansion : Prop := ∀ φ ψ, rev (φ ⊓ ψ) ⊆ C (insert ψ (rev φ))

/-- Subexpansion: if `∼ψ ∉ K ∗ φ`, then `(K ∗ φ) + ψ ⊆ K ∗ (φ ⊓ ψ)`. Gärdenfors (1988), (K*8). -/
def Subexpansion : Prop := ∀ φ ψ, ∼ψ ∉ rev φ → C (insert ψ (rev φ)) ⊆ rev (φ ⊓ ψ)

end Revision

variable [Connectives L]

/-- `rev` satisfies the basic postulates for revision of `K`. Gärdenfors (1988), (K*1)–(K*6). -/
structure IsBasicRevision (rev : L → Set L) : Prop where
  /-- `K ∗ φ` is a belief set. -/
  closure : Revision.Closure C rev
  /-- `φ ∈ K ∗ φ`. -/
  success : Revision.Success rev
  /-- `K ∗ φ ⊆ K + φ`. -/
  inclusion : Revision.Inclusion C K rev
  /-- If `∼φ ∉ K`, then `K + φ ⊆ K ∗ φ`. -/
  vacuity : Revision.Vacuity C K rev
  /-- `K ∗ φ` is inconsistent iff `∼φ` is a tautology. -/
  consistency : Revision.Consistency C rev
  /-- Equivalent formulas lead to the same revision. -/
  extensionality : Revision.Extensionality C rev

/-- `rev` satisfies the basic and the supplementary postulates for revision of `K`.
Gärdenfors (1988), (K*1)–(K*8). -/
structure IsRevision (rev : L → Set L) : Prop extends IsBasicRevision C K rev where
  /-- `K ∗ (φ ⊓ ψ) ⊆ (K ∗ φ) + ψ`. -/
  superexpansion : Revision.Superexpansion C rev
  /-- If `∼ψ ∉ K ∗ φ`, then `(K ∗ φ) + ψ ⊆ K ∗ (φ ⊓ ψ)`. -/
  subexpansion : Revision.Subexpansion C rev

end AGM

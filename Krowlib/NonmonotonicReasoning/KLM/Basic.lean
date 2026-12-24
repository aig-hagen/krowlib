/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Krowlib.Logic.Tarskian.Classical

/-!
# Nonmonotonic consequence relations: rules and systems

The rules for nonmonotonic consequence relations of Kraus, Lehmann, Magidor (1990) and Lehmann,
Magidor (1992), and the systems C, CL, CM, P, M and R formed by them, over an arbitrary Tarskian
logic.

## Main definitions

* `KLM.Rule.Reflexivity`, `LeftLogicalEquivalence`, `RightWeakening`, `Cut`, `CautiousMonotonicity`,
  `Loop`, `Monotonicity`, `Or`, `Contraposition`, `RationalMonotonicity`: the rules that make up the
  systems.
* `KLM.Rule.Equivalence`, `And`, `MPC`, `S`, `D`, `EHD`, `Transitivity`, `NegationRationality`,
  `DisjunctiveRationality`: further rules.
* `KLM.IsCumulative`: the system C.
* `KLM.IsLoopCumulative`: the system CL.
* `KLM.IsCumulativeMonotonic`: the system CM.
* `KLM.IsPreferential`: the system P.
* `KLM.IsMonotonic`: the system M.
* `KLM.IsRational`: the system R, i.e. P with rational monotonicity.

## Conventions

* A consequence relation is a relation `R : L → L → Prop`; `R α β` stands for `α |~ β`, read as "if
  `α`, normally `β`". Formulas `α`, `β`, `γ`, `δ`, as in the literature.
* `C` is the consequence operator of the underlying logic. The literature fixes a set of worlds `𝓤`
  and writes `⊨ α` if all worlds in `𝓤` satisfy `α`; this is `α ∈ C ∅`, where `C` is the consequence
  operator of the satisfaction system with the models `𝓤`.

## Implementation notes

* **Rules are properties of relations.** Each rule is a definition of its own, which says that `R`
  is closed under the rule. The systems are structures that collect rules, so that theorems can also
  assume single rules.
* The rules only need a consequence operator, while the models in the files on representation
  theorems need a satisfaction system.

## References

* S. Kraus, D. Lehmann, M. Magidor, *Nonmonotonic reasoning, preferential models and cumulative
  logics*, Artificial Intelligence 44 (1990).
* D. Lehmann, M. Magidor, *What does a conditional knowledge base entail?*, Artificial Intelligence
  55 (1992).
-/

@[expose] public section

namespace KLM

open Tarskian

variable {L : Type*}

/-! ### Rules -/

namespace Rule

variable (R : L → L → Prop)

/-- Reflexivity: `α |~ α`. Kraus, Lehmann, Magidor (1990), (1). -/
def Reflexivity : Prop := ∀ α, R α α

/-- Transitivity: from `α |~ β` and `β |~ γ` infer `α |~ γ`. Kraus, Lehmann, Magidor (1990),
(12). -/
def Transitivity : Prop := ∀ α β γ, R α β → R β γ → R α γ

/-- Equivalence: from `α |~ β`, `β |~ α` and `α |~ γ` infer `β |~ γ`. Kraus, Lehmann, Magidor
(1990), (6). -/
def Equivalence : Prop := ∀ α β γ, R α β → R β α → R α γ → R β γ

/-- Loop: from `α₀ |~ α₁`, …, `αₖ₋₁ |~ αₖ` and `αₖ |~ α₀` infer `α₀ |~ αₖ`. Kraus, Lehmann, Magidor
(1990), (14). -/
def Loop : Prop := ∀ (k : ℕ) (α : ℕ → L), (∀ i < k, R (α i) (α (i + 1))) → R (α k) (α 0) →
  R (α 0) (α k)

variable [Connectives L] (C : ConsequenceSystem L)

/-- Left logical equivalence: from `⊨ α ⇔ β` and `α |~ γ` infer `β |~ γ`. Kraus, Lehmann, Magidor
(1990), (2). -/
def LeftLogicalEquivalence : Prop := ∀ α β γ, (α ⇔ β) ∈ C ∅ → R α γ → R β γ

/-- Right weakening: from `⊨ α ⟹ β` and `γ |~ α` infer `γ |~ β`. Kraus, Lehmann, Magidor (1990),
(3). -/
def RightWeakening : Prop := ∀ α β γ, (α ⟹ β) ∈ C ∅ → R γ α → R γ β

/-- Cut: from `α ⊓ β |~ γ` and `α |~ β` infer `α |~ γ`. Kraus, Lehmann, Magidor (1990), (4). -/
def Cut : Prop := ∀ α β γ, R (α ⊓ β) γ → R α β → R α γ

/-- Cautious monotonicity: from `α |~ β` and `α |~ γ` infer `α ⊓ β |~ γ`. Kraus, Lehmann, Magidor
(1990), (5). -/
def CautiousMonotonicity : Prop := ∀ α β γ, R α β → R α γ → R (α ⊓ β) γ

/-- And: from `α |~ β` and `α |~ γ` infer `α |~ β ⊓ γ`. Kraus, Lehmann, Magidor (1990), (7). -/
def And : Prop := ∀ α β γ, R α β → R α γ → R α (β ⊓ γ)

/-- Modus ponens in the consequent: from `α |~ β ⟹ γ` and `α |~ β` infer `α |~ γ`. Kraus, Lehmann,
Magidor (1990), (8). -/
def MPC : Prop := ∀ α β γ, R α (β ⟹ γ) → R α β → R α γ

/-- Monotonicity: from `⊨ α ⟹ β` and `β |~ γ` infer `α |~ γ`. Kraus, Lehmann, Magidor (1990),
(10). -/
def Monotonicity : Prop := ∀ α β γ, (α ⟹ β) ∈ C ∅ → R β γ → R α γ

/-- The easy half of the deduction theorem: from `α |~ β ⟹ γ` infer `α ⊓ β |~ γ`. Kraus, Lehmann,
Magidor (1990), (11). -/
def EHD : Prop := ∀ α β γ, R α (β ⟹ γ) → R (α ⊓ β) γ

/-- Contraposition: from `α |~ β` infer `∼β |~ ∼α`. Kraus, Lehmann, Magidor (1990), (13). -/
def Contraposition : Prop := ∀ α β, R α β → R (∼β) (∼α)

/-- Or: from `α |~ γ` and `β |~ γ` infer `α ⊔ β |~ γ`. Kraus, Lehmann, Magidor (1990), (16). -/
def Or : Prop := ∀ α β γ, R α γ → R β γ → R (α ⊔ β) γ

/-- The hard half of the deduction theorem: from `α ⊓ β |~ γ` infer `α |~ β ⟹ γ`. Kraus, Lehmann,
Magidor (1990), (17). -/
def S : Prop := ∀ α β γ, R (α ⊓ β) γ → R α (β ⟹ γ)

/-- Proof by cases: from `α ⊓ ∼β |~ γ` and `α ⊓ β |~ γ` infer `α |~ γ`. Kraus, Lehmann, Magidor
(1990), (18). -/
def D : Prop := ∀ α β γ, R (α ⊓ ∼β) γ → R (α ⊓ β) γ → R α γ

/-- Negation rationality: if neither `α ⊓ γ |~ β` nor `α ⊓ ∼γ |~ β`, then not `α |~ β`. Kraus,
Lehmann, Magidor (1990), (23); Lehmann, Magidor (1992), (10). -/
def NegationRationality : Prop := ∀ α β γ, ¬R (α ⊓ γ) β → ¬R (α ⊓ ∼γ) β → ¬R α β

/-- Disjunctive rationality: if neither `α |~ γ` nor `β |~ γ`, then not `α ⊔ β |~ γ`. Kraus,
Lehmann, Magidor (1990), (24); Lehmann, Magidor (1992), (11). -/
def DisjunctiveRationality : Prop := ∀ α β γ, ¬R α γ → ¬R β γ → ¬R (α ⊔ β) γ

/-- Rational monotonicity: if neither `α ⊓ β |~ γ` nor `α |~ ∼β`, then not `α |~ γ`. Kraus,
Lehmann, Magidor (1990), (25); Lehmann, Magidor (1992), (12). -/
def RationalMonotonicity : Prop := ∀ α β γ, ¬R (α ⊓ β) γ → ¬R α (∼β) → ¬R α γ

end Rule

/-! ### Systems -/

variable [Connectives L] (C : ConsequenceSystem L) (R : L → L → Prop)

/-- `R` is a cumulative consequence relation: it satisfies the rules of the system C. Kraus,
Lehmann, Magidor (1990), Definition 3.1. -/
structure IsCumulative : Prop where
  /-- `α |~ α`. -/
  reflexivity : Rule.Reflexivity R
  /-- Equivalent formulas have the same consequences. -/
  leftLogicalEquivalence : Rule.LeftLogicalEquivalence R C
  /-- Logical consequences of consequences are consequences. -/
  rightWeakening : Rule.RightWeakening R C
  /-- Consequences can be used as further premises. -/
  cut : Rule.Cut R
  /-- Adding consequences to the premises preserves the other consequences. -/
  cautiousMonotonicity : Rule.CautiousMonotonicity R

/-- `R` is a loop-cumulative consequence relation: it satisfies the rules of the system CL. Kraus,
Lehmann, Magidor (1990), Definition 4.2. -/
structure IsLoopCumulative : Prop extends IsCumulative C R where
  /-- Formulas that imply each other in a circle are equivalent. -/
  loop : Rule.Loop R

/-- `R` is a cumulative monotonic consequence relation: it satisfies the rules of the system CM.
Kraus, Lehmann, Magidor (1990), Definition 6.1. -/
structure IsCumulativeMonotonic : Prop extends IsCumulative C R where
  /-- Consequences are preserved when the premise is strengthened. -/
  monotonicity : Rule.Monotonicity R C

/-- `R` is a preferential consequence relation: it satisfies the rules of the system P. Kraus,
Lehmann, Magidor (1990), Definition 5.1. -/
structure IsPreferential : Prop extends IsCumulative C R where
  /-- Common consequences of two formulas are consequences of their disjunction. -/
  or : Rule.Or R

/-- `R` is a monotonic consequence relation: it satisfies the rules of the system M. Kraus, Lehmann,
Magidor (1990), Definition 7.1. -/
structure IsMonotonic : Prop extends IsCumulative C R where
  /-- If `β` is a consequence of `α`, then `∼α` is one of `∼β`. -/
  contraposition : Rule.Contraposition R

/-- `R` is a rational consequence relation: it is preferential and satisfies rational monotonicity.
Lehmann, Magidor (1992), Definition 3.4. -/
structure IsRational : Prop extends IsPreferential C R where
  /-- Consequences are preserved when a formula is added whose negation is not a consequence. -/
  rationalMonotonicity : Rule.RationalMonotonicity R

end KLM

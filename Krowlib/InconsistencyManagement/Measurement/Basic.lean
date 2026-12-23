/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Thimm
-/
module

public import Mathlib.Basic.ENNReal.Basic
public import Krowlib.InconsistencyManagement.Conflicts

/-!
# Inconsistency measures

An inconsistency measure assigns to each knowledge base a value that is meant to be larger the more
severe its inconsistency is.

The other files of this folder are:

* `Postulates/`: rationality postulates for inconsistency measures, one file per postulate, with its
  relations to other postulates. A postulate is a property that a measure may or may not satisfy. It
  is formalized as a predicate on `Measure α`, so "`I` satisfies normalization" is
  `I.Normalization`.
* `Measures/`: concrete measures, one file per measure, with the postulates that it satisfies and
  violates.

## Main definitions

* `Inconsistency.Measure α`: an inconsistency measure for knowledge bases over the formulas `α`, a
  function into the non-negative reals with `∞`. Thimm (2018), Definition 2.

## Conventions

* Measures `I`; knowledge bases `K`, `K'`; formulas `φ`; consistency predicates `Con`, as in
  `InconsistencyManagement/Conflicts.lean`.
* The concrete measures take the consistency predicate as an argument: `Measure.mi PL.Satisfiable`
  is the MI-inconsistency measure for propositional logic.

## Implementation notes

* Every function is an inconsistency measure, as in Thimm (2018). That exactly the consistent
  knowledge bases have the value `0` is the consistency postulate, `Measure.Consistency`, since some
  measures of the literature violate it.
* Thimm (2018) considers propositional logic. Measures and postulates that use only the consistency
  of sets of formulas are stated for an arbitrary consistency predicate here. Results that hold in
  monotonic logics only have the hypothesis `Antitone Con`.
* The values are in `ℝ≥0∞`. A measure defined as a minimum is then `∞` if there is nothing to
  minimize over.

## References

* M. Thimm, *On the evaluation of inconsistency measures*, in: Measuring Inconsistency in
  Information, College Publications (2018).
-/

@[expose] public section

open scoped ENNReal

namespace Inconsistency

/-- An inconsistency measure for knowledge bases over the formulas `α`. Thimm (2018), Definition 2.

Deviation: Thimm (2018) considers propositional formulas only. -/
abbrev Measure (α : Type*) := Finset α → ℝ≥0∞

end Inconsistency

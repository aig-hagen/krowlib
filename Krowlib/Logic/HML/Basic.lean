/-
Copyright (c) 2026 The krowlib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Sauerwald
-/
module

public import Cslib.Logics.HML.Basic

/-!
# Hennessy–Milner logic

krowlib uses CSLib's formalization of Hennessy–Milner logic (`Cslib.Logics.HML`), the modal logic
with one diamond `⟨μ⟩` for each label `μ` (multi-modal K), and does not define its own. This file
fixes how krowlib uses it; the other files in `Logic/HML/` add translations into it.

## CSLib's definitions used in krowlib

* `Cslib.LTS State Label`: a labelled transition system, with transitions `lts.Tr s μ s'`.
* `Cslib.Logic.Modal.HML.Proposition Label Atom`: the propositions, an instance of CSLib's general
  modal propositions `Modal.Proposition`. The primitives are atoms, `⊥`, `¬`, `∨` and the
  diamonds; `⊤`, `∧` and the boxes are defined from them.
* `Cslib.Logic.Modal.HML.Model State Label Atom`: a transition system `lts` with a valuation `v`
  of the atoms at the states.
* `Cslib.Logic.Modal.Satisfies m.toModal s φ` (CSLib's notation `⇓HML[m,s ⊨ φ]`): the state `s`
  of the model `m` satisfies `φ`.
* `Cslib.LTS.IsBisimulation lts₁ lts₂ Z`: `Z` is a bisimulation between two transition systems.
  It does not mention atoms.

Results available in CSLib include invariance under bisimulation
(`Cslib.Logic.Modal.isBisimulation_satisfies_iff`), which asks separately that the valuations
agree on related states, and its converse for image-finite systems
(`Cslib.Logic.Modal.theoryEq_eq_bisimilarity`), which is stated for a single model.

## Conventions

* krowlib's files state satisfaction with `Satisfies m.toModal s φ` and build propositions with
  the constructors and CSLib's operator classes by name. CSLib's notation overloads `¬`, `∧`, `∨`
  and `→` for propositions, which is ambiguous next to Lean's connectives in statements.

## References

* M. Hennessy, R. Milner, *Algebraic laws for nondeterminism and concurrency*, Journal of the ACM
  32 (1985).
-/

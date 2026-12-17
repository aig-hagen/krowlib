# Instructions for contributors and coding agents

Krowlib is a Lean 4 library for knowledge representation formalisms, built on Mathlib. This file
says how to work on it; `doc/DESIGN.md` says what the code looks like.

## Before writing code

- Read `doc/DESIGN.md`, the `## Conventions` and `## Implementation notes` of the formalism's
  `Basic.lean`, and the implementation notes of the files you change.
- When starting a new formalism, write its `Basic.lean` with conventions (names, notation) and
  encoding choices first.
- A change that deviates from the design guidelines, conventions or implementation notes is
  discussed first (in an issue or with the maintainers), not made silently.
- When you make a new design choice, record it briefly in the `## Implementation notes` of the
  affected file.

## Workflow

- Build: `lake build`; examples and sanity checks: `lake test`. After changing the Mathlib
  version, run `lake exe cache get` first.
- A task is done only when `lake build` and `lake test` succeed with no errors, no warnings and
  no `sorry`, unless the task explicitly allows stating lemmas with `sorry` first.
- For main theorems, check `#print axioms <name>`: `sorryAx` must not appear.

## Working practices

- **Guard the trusted part:** definitions and theorem statements are what humans have to trust;
  keep them short and readable. Add sanity theorems on small concrete examples for new
  definitions, and show that a theorem's hypotheses are satisfiable, so it is not vacuous.
- **Sorry-driven development:** state the main theorem and its lemmas with `sorry`, prove the top
  level first, then fill in; `#print axioms` shows what is still assumed.
- **Unproven dependencies:** make them explicit hypotheses of the theorem rather than axioms.
- **Counterexamples:** find them with solvers or enumeration outside Lean, then give them as
  concrete finite instances checked with `decide`.
- **Complexity:** formalize the correctness of reductions ("φ is satisfiable iff the constructed
  instance has property P") inside the library; argue polynomial running time informally.

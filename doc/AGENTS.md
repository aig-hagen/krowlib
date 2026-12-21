# Instructions for contributors and coding agents

krowlib is a Lean 4 library for knowledge representation formalisms, built on Mathlib and CSLib.
This file says how to work on it; `doc/DESIGN.md` says what the code looks like.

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

- Build: `lake build`; examples and sanity checks: `lake test`. To move to the newest CSLib, run
  `lake update`, copy `.lake/packages/cslib/lean-toolchain` to `lean-toolchain` if it changed, and
  run `lake exe cache get` before building.
- Document every line or block of Lean code as described in "Documenting code" in
  `doc/DESIGN.md`: docstrings for all declarations, a comment for every proof step. Undocumented
  code is not done.
- A task is done only when `lake build` and `lake test` succeed with no errors, no warnings and
  no `sorry`, unless the task explicitly allows stating lemmas with `sorry` first.
- For main theorems, check `#print axioms <name>`: `sorryAx` must not appear.

## Working practices

- **Refactoring is welcome:** krowlib is in early development, so names, proofs and file structure
  may change when there is a good reason. Changes to definitions and to the statements of main
  theorems are discussed first. Keep a refactor separate from new results, and update all affected
  files, tests and docs with it.
- **Guard the trusted part:** definitions and theorem statements are what humans have to trust;
  keep them short and readable. Add sanity theorems on small concrete examples for new
  definitions, and show that a theorem's hypotheses are satisfiable, so it is not vacuous.
- **Keep helpers few:** a new definition gets one basic lemma for each of its parts (e.g. the
  arguments and the attacks of a constructed framework). Add any other helper lemma only when a
  proof needs it, not because it may be useful later or a paper mentions it in passing. State it no
  more generally than needed, and give it a docstring saying what it is for.
- **Sorry-driven development:** state the main theorem and its lemmas with `sorry`, prove the top
  level first, then fill in; `#print axioms` shows what is still assumed.
- **Unproven dependencies:** make them explicit hypotheses of the theorem rather than axioms.
- **Counterexamples:** find them with solvers or enumeration outside Lean, then give them as
  concrete finite instances checked with `decide`.
- **Complexity:** formalize the correctness of reductions ("φ is satisfiable iff the constructed
  instance has property P") inside the library; argue polynomial running time informally.

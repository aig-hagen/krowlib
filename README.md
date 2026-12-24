<p align="center">
  <img alt="krowlib" src="doc/logo/svg/krowlib-logo.svg" width="420">
</p>

# krowlib

A Lean 4 library for knowledge representation and reasoning formalisms, built on
[Mathlib](https://github.com/leanprover-community/mathlib4) and
[CSLib](https://github.com/leanprover/cslib).

**Status:** early development, no release yet.

## Areas

| Folder | Content | Status |
| --- | --- | --- |
| `Krowlib/FormalArgumentation/` | Argumentation frameworks and their semantics | In progress |
| `Krowlib/Complexity/` | Machine models and time classes: nondeterministic RAMs, acceptance on CSLib's Turing machines, DTIME, NTIME, P, NP and quasi-linear time; lazy diagonalization | In progress |
| `Krowlib/Complexity/Descriptive/` | Descriptive complexity: problems on finite structures and their definability in FO, ESO and SO; effective finite and Büchi automata, and the logical characterizations of regular and ω-regular languages by MSO (Büchi–Elgot–Trakhtenbrot, Büchi, decidability of S1S) | In progress |
| `Krowlib/Logic/` | Tarskian logics as satisfaction, consequence and derivation systems; propositional, first-order (via Mathlib), second-order logic, and MSO over words | In progress |
| `Krowlib/DescriptionLogic/` | Description logics EL and ALC: shared semantics, completion for EL, finite model property and decidability of ALC | In progress |
| `Krowlib/AnswerSetProgramming/` | Logic programs and answer set semantics | Planned |
| `Krowlib/BeliefChange/` | AGM contraction and revision with partial meet representation theorems, Levi and Harper identities; epistemic spaces, iterated revision and iterated contraction with faithful assignments | In progress |
| `Krowlib/NonmonotonicReasoning/` | KLM-style consequence relations: the systems C, CL, CM, P, M and R, their representation theorems by cumulative, preferential and ranked models, and counterexamples separating them; conditional knowledge bases, ranked entailment, Horn assertions, and rational closure with its characterizations by ranks and by models | In progress |
| `Krowlib/InconsistencyManagement/` | Conflicts in knowledge bases of arbitrary logics (minimal inconsistent and maximal consistent subsets, hitting set dualities), inconsistency measures and rationality postulates | In progress |

## Building

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
lake test            # examples and sanity checks in KrowlibTest/
```

## Using krowlib in your project

Add to your `lakefile.toml`:

```toml
[[require]]
name = "krowlib"
git = "https://github.com/aig-hagen/krowlib"
rev = "main"   # or a release tag
```

## Documentation

- `doc/DESIGN.md`: design guidelines
- `doc/AGENTS.md`: instructions for contributors and coding agents

## License

Apache 2.0, see `LICENSE`.

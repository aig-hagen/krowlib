# Krowlib

A Lean 4 library for knowledge representation and reasoning formalisms, built on
[Mathlib](https://github.com/leanprover-community/mathlib4).

**Status:** early development, no release yet.

## Areas

| Folder | Content | Status |
| --- | --- | --- |
| `Krowlib/FormalArgumentation/` | Argumentation frameworks and their semantics | In progress |
| `Krowlib/Logic/` | Shared logical foundations | Planned |
| `Krowlib/DescriptionLogic/` | Description logics | Planned |
| `Krowlib/AnswerSetProgramming/` | Logic programs and answer set semantics | Planned |
| `Krowlib/InconsistencyManagement/` | Inconsistency measures | Planned |

## Building

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
lake test            # examples and sanity checks in KrowlibTest/
```

## Using Krowlib in your project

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

# krowlib design guidelines

How krowlib is organized and how its definitions are written. Design choices specific to one
formalism are documented in the `## Implementation notes` of the files that implement them.

## Library structure

krowlib is organized in three levels: research areas, formalisms, and the concepts of each
formalism.

```
Krowlib/
  <Area>/                      research area, e.g. FormalArgumentation, AnswerSetProgramming
    <Formalism>/               one formalism, e.g. AF, SETAF, ADF
      Basic.lean               the structure and its basic operations
      <Concept>/ or <Concept>.lean   e.g. Semantics/, Labelling/, Principles/, Dynamics/
KrowlibTest/                   examples and sanity checks, same tree as Krowlib/
```

- **Areas** are the top-level folders: `FormalArgumentation`, `Logic`, `DescriptionLogic`,
  `AnswerSetProgramming`, `BeliefChange`, `NonmonotonicReasoning`, `InconsistencyManagement`,
  `Complexity`.
- **Formalisms** are folders inside an area, named after the formalism, usually the same as its
  namespace (`FormalArgumentation/AF/` with namespace `AF`). Use a spelled-out folder name where
  the abbreviation would be unclear.
- **Concepts** of a formalism are files or folders inside it; a concept with several variants
  (semantics, labellings) gets a folder with one file per variant.
- **Translations and embeddings** between formalisms (AF into SETAF, AF into ASP) live in the
  target formalism, as `<Target>/From<Source>.lean`, so imports point in one direction.
- **Shared foundations** (e.g. propositional formulas) live in `Logic/` and move there once a
  second formalism needs them, not before.
- Every file under `Krowlib/` is imported in `Krowlib.lean`.
- **Examples and sanity checks** go into the separate library `KrowlibTest/` (as in Mathlib's
  `MathlibTest`), in the same folder tree, e.g.
  `KrowlibTest/FormalArgumentation/AF/Semantics/Grounded.lean`.
  They are built by `lake test`, not by `lake build`, so projects that depend on krowlib do not
  build them. A concrete instance that a library theorem needs (e.g. a counterexample in a
  principle result) belongs in `Krowlib/`.

## Conventions

The library follows Mathlib's conventions, so its style stays compatible with Mathlib and CSLib.

| Topic | Guideline |
| --- | --- |
| Namespaces | By formalism: `AF`, `AF.Semantics`, `AF.Labelling`. The library and area names appear only in import paths (`import Krowlib.FormalArgumentation.AF.Semantics.Grounded`). Top-level namespaces are the established short name of a formalism (`AF`, `SETAF`, `ADF`); generic words such as `Semantics` or `Model` are never top-level |
| Notation | Scoped to the formalism's namespace (`scoped notation` inside `namespace AF`), so notations of different formalisms cannot clash |
| Naming | Types and propositions UpperCamelCase (`AF`, `IsAdmissible`); theorems snake_case describing their statement (`admissible_insert_of_defends`). |
| Variable and hypothesis names | Mathlib style, `h` plus the content (`hS : S ⊆ F.args`, `haS : a ∈ S`); letters follow the literature of the formalism and are fixed in the `## Conventions` of its `Basic.lean` |
| Docstrings | Every declaration has a docstring (see "Documenting code"); for sources and deviations see *Following the literature* |

### File structure

1. Copyright header, `module`, `public import`s.
2. Module docstring: title, short introduction, `## Main definitions`, `## Main results`,
   `## Conventions` (in a formalism's `Basic.lean`), `## Implementation notes` (optional),
   `## References`.
3. `@[expose] public section`, `open`s, `namespace`, shared `variable`s.
4. Body in sections headed `/-! ### … -/`, definitions first.

A formalism's `Basic.lean` states its conventions (names, notation) and its encoding choices
before further files are written. Design choices specific to one file go into its
`## Implementation notes`, kept short.

## Documenting code

Every line or block of Lean code is documented, so that a reader can follow definitions and proofs
without running Lean. This applies to `Krowlib/` and `KrowlibTest/` alike.

| What | Required documentation |
| --- | --- |
| Declarations | Every `def`, `abbrev`, `structure`, `inductive`, `class`, `instance`, `theorem`, `lemma`, `example` and `notation` has a docstring `/-- … -/`, including `@[simp]` lemmas and helper declarations. Constructors and structure fields have their own docstrings, except constructors that only name the elements of an example, such as its arguments (`inductive Arg \| a \| b \| c`) |
| Definitions by cases | Each pattern-matching case that is not a literal transcription of the docstring gets a `--` comment |
| Tactic proofs | Every tactic step, or short block of tactic lines that do one thing, is preceded by a `--` comment saying what it achieves mathematically ("Unfold the range and split into the two cases"), not which tactic runs. Every case of `induction`, `cases`, `rcases` and `·` bullets starts with a comment naming the case and the argument |
| Term proofs | A term-mode proof is preceded by a comment giving the argument, e.g. `-- Holds by definition of `Satisfies`.` for `Iff.rfl` and `rfl` |
| Local `have`/`obtain` | The comment says what the fact means, not only how it is obtained |

Comments explain the mathematics and use the notation of the docstrings; they do not restate the
code token by token. `Krowlib/FormalArgumentation/AF/Basic.lean` (`range_mono`) is an example.

## Following the literature

- **Stay faithful to the source:** definitions and theorem statements taken from a paper say
  exactly what the paper says, so that they can be checked against it side by side.
- **Cite the exact element:** the docstring of every definition, theorem, etc. taken from a paper
  names the numbered element it comes from (including tables and figures), e.g. "Dung (1995),
  Lemma 10", or "Theorem 25(2)" for a single part. A helper lemma says what it is used for instead.
- **Note every deviation:** if the formalization differs from the paper in any way, e.g. a dropped
  assumption, a more general statement or an equivalent definition, the docstring says so in a
  paragraph starting with "Deviation:", explaining what differs and why.
- **Follow the paper's proof:** where the paper gives a proof, use its argument, so that the
  formalization can be read alongside the paper. Only use a different proof if the paper's proof has
  a gap, and say so in the docstring.

## Writing definitions

- **Keep the basic layer minimal:** one form per concept; no wrapper definitions that duplicate
  an existing notion. Definitions and theorem statements are the part humans have to trust, and
  duplicate forms break `simp` normal forms.
- **Universe and carrier:** the default encoding puts a formalism's objects (arguments, atoms) in
  a fixed universe type `U` and selects them with a `Set U`, so that constructions on a structure
  (restriction, reduct, expansion, union) return a structure of the same type, without subtypes.
- **Computation:** `Prop`-valued definitions are primary. Concrete finite instances get decidable
  versions with bridging lemmas, so examples and counterexamples can be checked with `decide`.
- **No `native_decide`:** it adds the result of compiled code as an axiom instead of having the
  kernel check it. Use `decide` or `decide +kernel`; for exploration, use `#eval`.
- **Negative results:** "`σ` does not satisfy `P`" is a theorem `<σ>_not_<P>` next to the positive
  results, stated for a concrete finite universe `Fin n`. Its proof names the counterexample and
  checks it with `decide`.
- **Edge cases:** one documented convention per notion (e.g. skeptical acceptance when no
  extension exists); other variants as lemmas.
- **Shared abstractions** across formalisms (a general notion of semantics, credulous and
  skeptical inference, strong equivalence) are extracted only once at least two concrete
  instances exist.

## Dependencies

krowlib depends on CSLib (`leanprover/cslib`, branch `main`, fetched from GitHub), always in its
newest version, and on Mathlib only through CSLib: krowlib does not pin Mathlib itself, so both
always build against the same Mathlib. `lean-toolchain` must equal CSLib's; after `lake update`,
copy `.lake/packages/cslib/lean-toolchain` if it changed, then run `lake exe cache get`. Reuse CSLib's notions where they fit (e.g.
automata, languages, `InferenceSystem`) rather than duplicating them. Anything that needs a further
heavy dependency goes into a separate add-on package with its own module prefix (e.g.
`KrowlibComplexity`).

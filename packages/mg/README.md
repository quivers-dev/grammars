# Minimalist grammars

Minimalist syntax derives a sentence with two operations. Merge combines a head
with a phrase of the category it selects, and Move displaces a phrase to a
position that licenses it. Analyses in this tradition differ in where a head
places its arguments, in how many phrases may wait to move at once, and in
what may be extracted from what. Such differences are easiest to compare when
each is a choice within one precise definition of the two operations.

[Minimalist grammars](https://en.wikipedia.org/wiki/Minimalist_grammar)
([Stabler, 1997](https://doi.org/10.1007/BFb0052152)) give that definition. A
lexical entry pairs a pronunciation with a sequence of features, and Merge and
Move check those features in order.

`mg` implements minimalist grammars in
[QVR](https://quivers.dev/reference/qvr/). It states Merge and Move once, over
chains of strings, and builds its parsers, its proof checkers, and its
measures of memory usage on that definition. The package implements the
formalism and a selection of its published extensions. The lexicons in its
examples are small fragments, and none is a broad-coverage grammar of a
language.

## Getting started

`mg` requires Python 3.14 or later and Quivers 0.96 or later with its `layers`
extra, as the manifest states. Its categories are feature sequences of its
own, and so its only dependency is
[`grammar`](https://github.com/quivers-dev/grammars/tree/main/packages/grammar),
which supplies the chart over input positions, derivation trees, and
interpretation.

To use a published release, install Quivers and run `qvr add` from the
directory that contains the `qvr.toml` of the project, as in the commands
below. Quivers resolves `mg` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

```sh
python -m pip install 'quivers[layers]>=0.96'
qvr add mg
```

To use a checkout, set the `mg` dependency of the project to the path of this
package before running `qvr lock`. In either case a module then imports the
parts it uses, for instance with `import mg.operations as O`. The
[first worked example](src/mg/examples/agreement.qvr.md) is checked source
with nine tests, and it derives one sentence while varying its selectional
marks.

## Interface

The package has four groups of modules. The first states the operations.
[`mg.chains`](src/mg/chains.qvr.md) defines features and expressions and
collects the choices among published variants of the formalism in one record,
`Rules`. [`mg.locality`](src/mg/locality.qvr.md) states the conditions on
stores of movers, and [`mg.operations`](src/mg/operations.qvr.md) states Merge
and Move. [`mg.notation`](src/mg/notation.qvr.md) is a compact way to write
feature sequences, and [`mg.selection`](src/mg/selection.qvr.md) adds agreement
and fine-grained selection.

The second group parses. [`mg.chart`](src/mg/chart.qvr.md) and its submodules
provide
[deduction signatures](https://quivers.dev/reference/qvr/composable-deductions/)
over input positions, with a store that holds any number of movers under the
Shortest Move Constraint, for use under any
[semiring](https://quivers.dev/reference/qvr/semirings/).
[`mg.recognizer`](src/mg/recognizer.qvr.md) runs the same rules on a lexicon
supplied at run time and returns a checked proof.

The third group handles derivations.
[`mg.derivations`](src/mg/derivations.qvr.md) checks an explicit proof against
a lexicon, projects it to a tree that can be inspected and aligned with an
input, and interprets a checked proof with a semantics that the caller
supplies. [`mg.memory`](src/mg/memory.qvr.md) locates the leaves of a proof in
the string it derives, computes the order in which a top-down parser visits
its nodes, and reports the tenure and size measures of memory usage
([Graf, Monette, & Zhang, 2017](https://doi.org/10.15398/jlm.v5i1.157)).

The fourth group contains the extensions.
[`mg.adjunction`](src/mg/adjunction.qvr.md),
[`mg.coordination`](src/mg/coordination.qvr.md),
[`mg.hypotheses`](src/mg/hypotheses.qvr.md),
[`mg.dependencies`](src/mg/dependencies.qvr.md), and
[`mg.third`](src/mg/third.qvr.md) implement ordered adjunction,
across-the-board movement, gaps as assumptions, persistent features, and
Third Merge, respectively.

The inputs are lexical expressions, a `Rules` record, and, for parsing, a list
of tokens. The functions of the package have no effects. An operation whose
licensing conditions fail returns `D.None`, the proof checker returns `D.None`
for a proof that the lexicon and rules do not license, and the recognizer
returns a `Recognition` value that distinguishes a proof from a failed, an
incomplete, an unsupported, and an invalid search. Each module states the
contract of its exports and says which of its claims the tests check; a test
supports a claim about the tested lexicons and strings only. Each module that
cites the literature ends with its references, and the root module collects
them in [one list](src/mg.qvr.md#package-references).

The table links every public module, in the order of the manifest, and gives
its role.

| Module | Role |
| --- | --- |
| [`mg`](src/mg.qvr.md) | The formalism, the feature notation shared by the chart signatures, and a generator of typed slots for licensees. |
| [`mg.chart`](src/mg/chart.qvr.md) | Deduction signatures for Merge and Move over input positions, with a recursive store that holds any number of movers under the Shortest Move Constraint. |
| [`mg.chart.attachment`](src/mg/chart/attachment.qvr.md) | Chart signatures for operations that are not driven by an ordinary selector: adjunction, coordination with shared movers, head movement, and missing expressions. |
| [`mg.chart.spellout`](src/mg/chart/spellout.qvr.md) | Chart signatures for covert checking, pronunciation at an intermediate landing site, rightward movement, and successive-cyclic licensors. |
| [`mg.chart.ordered`](src/mg/chart/ordered.qvr.md) | A chart signature for Fowlie's minimalist grammars with adjunction, in which category pairs record the last comparable modifier and a partial order decides which modifier may attach next. |
| [`mg.chart.subcategories`](src/mg/chart/subcategories.qvr.md) | A chart signature for Torr's subcategorized features: requirements checked against properties at Merge and Move, and variables that pass checked information to later positions of a head. |
| [`mg.chart.secondary`](src/mg/chart/secondary.qvr.md) | A chart signature for Schneider's Third Merge: a hidden pivot that a secondary root carries, amalgams that dock as one constituent, and linked pairs that resolve as parasitic gaps. |
| [`mg.chart.persistence`](src/mg/chart/persistence.qvr.md) | A chart signature for persistent licensors and licensees: a licensor counts the ordinary and extended occurrences in its store, and a persistent mover is pronounced at its last landing. |
| [`mg.chains`](src/mg/chains.qvr.md) | Features, lexical items, and expressions as tuples of chains, with the Rules record fixing argument order, locality, and extraction. |
| [`mg.locality`](src/mg/locality.qvr.md) | The Shortest Move Constraint on stores of movers and the policies that decide whether movers escape a specifier or adjunct. |
| [`mg.operations`](src/mg/operations.qvr.md) | Merge and Move as functions on tuples of chains, with the Rules record fixing argument order, pronunciation, head movement, and case valuation. |
| [`mg.selection`](src/mg/selection.qvr.md) | Encodes case, agreement, and selectional restrictions as marks on features, with requirement tests and percolation that preserve locality. |
| [`mg.derivations`](src/mg/derivations.qvr.md) | Explicit proof trees over a finite lexicon, an interpreter that checks them, and their projection to shared derivation trees. |
| [`mg.recognizer`](src/mg/recognizer.qvr.md) | Runs the chart rules on a runtime lexicon, checks the certificate of a goal, and folds it into a replayable proof. |
| [`mg.recognizer.facts`](src/mg/recognizer/facts.qvr.md) | Translates a runtime lexicon, a token list, and a Rules record into the facts of the recognizer's deduction. |
| [`mg.adjunction`](src/mg/adjunction.qvr.md) | Asymmetric adjunction, which leaves the host unchanged, and ordered adjunction governed by a partial order on modifier categories. |
| [`mg.coordination`](src/mg/coordination.qvr.md) | Coordination that identifies matching chains across conjuncts so one wh phrase fills both gaps, including under head movement. |
| [`mg.dependencies`](src/mg/dependencies.qvr.md) | Checks and linearizes dependency trees with persistent licensors and licensees, as in multiple wh-fronting in Bulgarian. |
| [`mg.third`](src/mg/third.qvr.md) | An interpreter for derivations with a secondary root, where Third Merge links a selector to a pivot, as in amalgams. |
| [`mg.notation`](src/mg/notation.qvr.md) | A compact quotation syntax for lexical feature sequences, with a checker that returns the corresponding stack of constructors. |
| [`mg.hypotheses`](src/mg/hypotheses.qvr.md) | Assumes a hypothesis in place of a selected expression and later discharges it, so one filler can satisfy several gaps. |
| [`mg.memory`](src/mg/memory.qvr.md) | Locates proof leaves in the string, assigns index and outdex, and computes tenure and size measures of parser memory. |
| [`mg.memory.leaves`](src/mg/memory/leaves.qvr.md) | Recovers the position of every leaf of a converging proof in the derived string, including repeated and silent leaves. |
| [`mg.memory.movement`](src/mg/memory/movement.qvr.md) | Pairs each moving subtree of a converging proof with the Move node at which it lands for the last time. |

A client makes three kinds of choice. The first is the `Rules` record or, in a
chart, the signatures that the grammar extends, which fix the order of
selection, the bound on competing movers, and the extraction policy. The
second is the lexicon, and the third is the semiring for the weights of a
chart.

A chart grammar is a deduction that extends one of the signatures, adds
lexical entries, declares its goal category with a `goal_category` fact, and
supplies a semiring. An entry pairs a word with a feature sequence, written
with constructors or in the [feature notation](src/mg/notation.qvr.md):
`[| ="d" +"wh" "c" |]`, for instance, describes a head that selects a `d`,
attracts a wh phrase, and projects a `c`.

The [movement example](src/mg/examples/movement.qvr.md) develops a grammar of this
kind and counts its derivations, and the
[chart examples](src/mg/examples/charts.qvr.md) extend the signatures with
remnant movement, covert movement, and coordination. To work with individual
steps without a chart, call `merge` and `move` from
[`mg.operations`](src/mg/operations.qvr.md) directly, as the
[minimal pairs](src/mg/examples/conformance.qvr.md) do, or write a proof and check
it with [`realize`](src/mg/derivations.qvr.md#one-grammar-for-the-entire-tree).

## Examples

The examples appear in the order of the manifest. Each entry gives the problem that the example works through and the observation that its tests check.
The derived strings and counts are illustrative output for small lexicons.

- [Case, agreement, and lexical selection](src/mg/examples/agreement.qvr.md).
  Each selectional requirement constrains a particular step of a derivation. The example derives *he helps him* and varies one mark at a time. Each mismatch
  blocks the derivation at the step that checks the mark, and two phrases with
  distinct case values still compete under the Shortest Move Constraint.
- [Amalgams and parasitic gaps in a chart](src/mg/examples/amalgams.qvr.md).
  Schneider's Third Merge is counted in a chart. Bare pivots, a Horn amalgam
  on either side of its selector, extraction out of a pivot, and a parasitic
  gap are derived, and each counterpart that fails one requirement has no
  derivation.
- [Extending the chart signatures](src/mg/examples/charts.qvr.md). A grammar adds its own rules to the chart signatures. Three grammars count the
  derivations of a remnant-movement string, decide membership under the
  Boolean semiring with a local rule, and unify hypotheses, so that one overt
  wh phrase discharges a gap in each conjunct.
- [Minimal pairs for coordination, remnants, proofs, and hypotheses](src/mg/examples/conformance_extensions.qvr.md).
  The example isolates what each condition on across-the-board extraction, remnant movement, adjuncts, proof checking, and hypotheses excludes. Each convergent derivation
  yields its expected string, and each control, which differs in a single rule
  setting or lexical item, returns `D.None`.
- [Minimal pairs for Merge and Move](src/mg/examples/conformance.qvr.md). The example isolates what each setting of the rules changes in word order, locality, extraction, and adjunction. The tests pair each derivation with a control that differs
  in one setting or one lexical item, and the two differ in the derived string
  or in whether the derivation converges.
- [Memory measures for movement variants](src/mg/examples/memory_variants.qvr.md).
  The example applies the memory measures to a choice among matching chains, a covert dependency, and a chain discarded under shared extraction. A covert dependency has a size though its object stays in place, and a discarded
  chain has no location, so that the annotation returns `D.None`.
- [Memory usage in a topicalization](src/mg/examples/memory.qvr.md). The example compares the annotation with published index and outdex values. For a topicalized
  object, the computed values equal those of Graf, Monette, & Zhang (2017),
  and every measure is higher than for the canonical word order.
- [Selection and successive movement](src/mg/examples/movement.qvr.md). A small chart grammar fixes word order and moves one phrase twice. The chart counts a derivation only for the order that the direction of each
  selector allows, and only when the licensees of the moving phrase match
  every licensor.
- [Reading a small lexicon](src/mg/examples/notation.qvr.md). A quoted feature sequence should denote the same stack as the constructors build. Six quotations
  equal or differ from the expected stacks as predicted, and quoted items
  derive *dv*, *vd*, and *wv* under Merge and Move.
- [Persistent features in a chart](src/mg/examples/occurrences.qvr.md).
  Graf and Kostyszyn's occurrence counts are stated in a counting chart.
  Multiple fronting with a persistent licensor and successive cyclic movement
  with a persistent licensee are counted, and each counterpart in which one
  count fails has no derivation.
- [Adjective order in a chart](src/mg/examples/ordered.qvr.md). Fowlie's
  grammar of strictly ordered prenominal adjectives and an unordered
  prepositional phrase is stated with the ordered adjunction signature and
  counted in a chart.
- [Persistent features](src/mg/examples/persistence.qvr.md). The example shows what changes when a licensor or a licensee persists after checking. Small dependency trees
  show a licensee checking successive licensors, a licensor attracting several
  wh phrases, and the order of jointly attracted phrases following their case
  ranks.
- [Locating repeated and silent leaves](src/mg/examples/proof.qvr.md). The example finds the token of each leaf of a proof when a lexical entry is used twice or is silent. The locations that `locate` computes agree with an
  alignment written by hand.
- [Searching the same grammar](src/mg/examples/recognition.qvr.md). The recognizer should find the proofs that the chart rules license from a lexicon given at run time. It returns proofs that the checker replays for remnant
  movement, for a lexical goal, and for stores of three movers, and it
  saturates on a silent cycle.
- [Rule profiles for the worked grammars](src/mg/examples/rule_profiles.qvr.md).
  The other examples share a small set of `Rules` records. The module defines the
  standard, head-initial, and directional records, each following a published
  formulation, and has no tests of its own.
- [Amalgams and parasitic gaps](src/mg/examples/secondary.qvr.md). Third Merge connects a second root to a derivation. Bare pivots, a Horn
  amalgam, subextraction, and parasitic gaps converge, and each control fails
  the one requirement that it violates.
- [Case and agreement in a chart](src/mg/examples/subcategories.qvr.md).
  Torr's *he helps him* is counted in a chart with subcategorized features. The
  object's case requirement is checked at selection and the subject's agreement
  requirement at tense, and the strings in which one requirement fails have no
  derivation.

## Checks

Quivers reads the `.qvr.md` files directly, and the examples include the
lexical entries they use. From the root of the
[workspace repository](https://github.com/quivers-dev/grammars), the first
command below links `mg` to its sibling packages by path, then locks, builds,
and runs every literate test of the package. The second is meant to run one
example in place, with the source directories of `grammar` and `mg` as module
roots.

```sh
qvr ci source --member mg
qvr test --root packages/grammar/src --root packages/mg/src packages/mg/src/mg/examples/charts.qvr.md
```

With a lockfile in this package directory, `qvr test --no-cache src` runs the
literate tests alone. They establish that each `test` holds for the lexicons
and strings it states. Comparisons of strings, Booleans, and integers are
exact, and the derivation counts of the chart examples, which are `float64`
values, are compared with integers to within $10^{-9}$.

Run `python -m pytest -q checks` in this package directory for the host
checks. They generate QVR modules and compare the chart, the recognizer, and
the proof interpreter on small exhaustive sets: all pairs of equal-length
binary strings of length at most two for a copy language, every permutation of
a remnant-movement string, and every assignment of three case ranks to jointly
attracted movers.

## Versions

The manifest gives version 0.4.0, which requires Quivers 0.96 or later. The
package is released as a member of the
[Grammars workspace](../../README.md#releases). See the
[changelog](CHANGELOG.md) for the history of changes and for migration notes.

## License

`mg` is distributed under the MIT license, copyright Aaron Steven White. See
[LICENSE](LICENSE).

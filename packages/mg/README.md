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

`mg` requires Python 3.14 or later and Quivers 0.100 or later with its `layers`
extra, as the manifest states. Its categories are feature sequences of its
own, and so its only dependency is
[`grammar`](../grammar/README.md),
which provides the chart over input positions, derivation trees, and
interpretation.

To use a published release, install Quivers and run `qvr add` from the
directory that contains the `qvr.toml` of the project, as in the commands
below. Quivers resolves `mg` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

```sh
python -m pip install 'quivers[layers]>=0.100'
qvr add grammars/mg
```

To use a checkout, set the `mg` dependency of the project to the path of this
package before running `qvr lock`. In either case a module then imports the
parts it uses, for instance with `import mg.operations as O`. The
[first worked example](src/mg/examples/agreement.qvr.md) varies the
selectional marks in the derivation of *he helps him*. The verb selects an
accusative object, but it agrees with the subject.

## Interface

The root module gives [a map of the package](src/mg.qvr.md#choosing-a-module),
which groups the modules by the three statements of Merge and Move: over a
chart, over chains, and over derivations.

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
| [`mg`](src/mg.qvr.md) | The formalism and the feature notation that the chart signatures share. |
| [`mg.chart`](src/mg/chart.qvr.md) | Merge and Move as deduction signatures over input positions. |
| [`mg.chart.attachment`](src/mg/chart/attachment.qvr.md) | Chart signatures for operations that no ordinary selector drives. |
| [`mg.chart.spellout`](src/mg/chart/spellout.qvr.md) | Chart signatures for the options that change where a mover is pronounced. |
| [`mg.chart.ordered`](src/mg/chart/ordered.qvr.md) | A chart signature for Fowlie's minimalist grammars with adjunction. |
| [`mg.chart.subcategories`](src/mg/chart/subcategories.qvr.md) | A chart signature for Torr's subcategorized features. |
| [`mg.chart.secondary`](src/mg/chart/secondary.qvr.md) | A chart signature for Schneider's Third Merge. |
| [`mg.chart.persistence`](src/mg/chart/persistence.qvr.md) | A chart signature for persistent licensors and licensees. |
| [`mg.chains`](src/mg/chains.qvr.md) | Features, lexical items, and expressions as tuples of chains. |
| [`mg.locality`](src/mg/locality.qvr.md) | The conditions on stores of movers and on extraction from a specifier or adjunct. |
| [`mg.operations`](src/mg/operations.qvr.md) | Merge and Move as functions on tuples of chains. |
| [`mg.selection`](src/mg/selection.qvr.md) | Case, agreement, and selectional restrictions as marks on features. |
| [`mg.derivations`](src/mg/derivations.qvr.md) | Explicit proof trees over a finite lexicon and an interpreter that checks them. |
| [`mg.recognizer`](src/mg/recognizer.qvr.md) | A recognizer that searches for a proof over a runtime lexicon. |
| [`mg.recognizer.facts`](src/mg/recognizer/facts.qvr.md) | The translation of a runtime lexicon and a `Rules` record into the facts of the recognizer. |
| [`mg.adjunction`](src/mg/adjunction.qvr.md) | Asymmetric and ordered adjunction of modifiers that no host selects. |
| [`mg.coordination`](src/mg/coordination.qvr.md) | Coordination that identifies matching chains across conjuncts. |
| [`mg.dependencies`](src/mg/dependencies.qvr.md) | Dependency trees with persistent licensors and licensees. |
| [`mg.third`](src/mg/third.qvr.md) | An interpreter for derivations with a secondary root and Third Merge. |
| [`mg.notation`](src/mg/notation.qvr.md) | A compact quotation syntax for lexical feature sequences. |
| [`mg.hypotheses`](src/mg/hypotheses.qvr.md) | Hypotheses that stand in for a selected expression until a filler discharges them. |
| [`mg.memory`](src/mg/memory.qvr.md) | Tenure and size measures of parser memory over an explicit proof. |
| [`mg.memory.leaves`](src/mg/memory/leaves.qvr.md) | The position of every leaf of a proof in the derived string. |
| [`mg.memory.movement`](src/mg/memory/movement.qvr.md) | The last landing site of each moving subtree of a proof. |

The root module also says [what a client chooses](src/mg.qvr.md#choosing-a-module)
and where to start.

## Examples

The examples appear in the order of the manifest. Each page opens on the problem
that the example works through and the observation that its tests check. The
derived strings and counts are illustrative output for small lexicons.

- [Case, agreement, and lexical selection](src/mg/examples/agreement.qvr.md) derives *he helps him* and varies one selectional mark at a time.
- [Amalgams and parasitic gaps in a chart](src/mg/examples/amalgams.qvr.md) counts Schneider's Third Merge in a chart.
- [Extending the chart signatures](src/mg/examples/charts.qvr.md) builds three grammars on the chart signatures.
- [Heads kept apart from their phrase](src/mg/examples/heads.qvr.md) counts derivations in which a head is incorporated after further steps of Merge and Move.
- [Readings of the sources that the chart does not follow](src/mg/examples/readings.qvr.md) pins two places where the chart signatures refuse a derivation that a reading of the sources admits.
- [Minimal pairs for coordination, remnants, proofs, and hypotheses](src/mg/examples/conformance_extensions.qvr.md) isolates what each condition on across-the-board extraction, remnant movement, adjuncts, proof checking, and hypotheses excludes.
- [Minimal pairs for Merge and Move](src/mg/examples/conformance.qvr.md) isolates what each setting of the rules changes in word order, locality, extraction, and adjunction.
- [Memory measures for movement variants](src/mg/examples/memory_variants.qvr.md) applies the memory measures to a choice among matching chains, a covert dependency, and a discarded chain.
- [Memory usage in a topicalization](src/mg/examples/memory.qvr.md) compares the annotation of a topicalization with published index and outdex values.
- [Selection and successive movement](src/mg/examples/movement.qvr.md) fixes word order by the direction of each selector and moves one phrase twice.
- [Reading a small lexicon](src/mg/examples/notation.qvr.md) checks that a quoted feature sequence denotes the stack that the constructors build.
- [Persistent features in a chart](src/mg/examples/occurrences.qvr.md) states Graf and Kostyszyn's occurrence counts in a counting chart.
- [Adjective order in a chart](src/mg/examples/ordered.qvr.md) states Fowlie's grammar of ordered prenominal adjectives with the ordered adjunction signature.
- [Persistent features](src/mg/examples/persistence.qvr.md) shows what changes when a licensor or a licensee persists after checking.
- [Locating repeated and silent leaves](src/mg/examples/proof.qvr.md) finds the token of each leaf of a proof when a lexical entry is used twice or is silent.
- [Searching the same grammar](src/mg/examples/recognition.qvr.md) runs the recognizer on a lexicon given at run time and replays the proofs it returns.
- [Rule profiles for the worked grammars](src/mg/examples/rule_profiles.qvr.md) defines the three `Rules` records that the other examples share, and has no tests of its own.
- [Amalgams and parasitic gaps](src/mg/examples/secondary.qvr.md) derives bare pivots, a Horn amalgam, subextraction, and parasitic gaps with Third Merge.
- [Case and agreement in a chart](src/mg/examples/subcategories.qvr.md) counts the derivations of Torr's *he helps him*, with its heads pronounced as *decl he pres trans him helps*, in a chart with subcategorized features.

## Checks

Quivers reads the `.qvr.md` files directly, and the examples include the
lexical entries they use. From the root of the
[workspace repository](https://github.com/quivers-dev/grammars), the first
command below links `mg` to its sibling packages by path, then locks, builds,
and runs the literate tests and Python checks of the package. The second
runs one example with the source directories of `grammar` and `mg` as
module roots.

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

The manifest gives version 0.4.0, which requires Quivers 0.100 or later. The
package is released as a member of the
[Grammars workspace](../../README.md#releases). See the
[changelog](CHANGELOG.md) for the history of changes and for migration notes.

## License

`mg` is distributed under the MIT license, copyright Aaron Steven White. See
[LICENSE](LICENSE).

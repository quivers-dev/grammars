# Minimalist grammars

Minimalist syntax derives a sentence with two operations. Merge combines a head
with a phrase of the category it selects, and Move displaces a phrase to a
position that licenses it. Analyses in this tradition differ in where a head
places its arguments, how many phrases may wait to move at once, and what may
be extracted from what, and such differences are easiest to compare when each
is a choice within one precise definition of the two operations.

[Minimalist grammars](https://en.wikipedia.org/wiki/Minimalist_grammar)
([Stabler, 1997](https://doi.org/10.1007/BFb0052152)) give that definition. A
lexical entry pairs a pronunciation with a sequence of features, and Merge and
Move check those features in order.

`mg` implements minimalist grammars in
[QVR](https://quivers.dev/reference/qvr/). It states Merge and Move once, over
chains of strings, and builds its parsers, proof checkers, and measures of
processing difficulty on that definition. Its categories are feature sequences
of its own, so `mg` depends only on
[`grammar`](https://github.com/quivers-dev/grammars/tree/main/packages/grammar),
for the chart over input positions, derivation trees, and interpretation.

The package has four parts.

1. **Operations.** [`mg.chains`](src/mg/chains.qvr.md) defines features and
   expressions, with the choices among published variants of the formalism
   collected in one record of rules. [`mg.locality`](src/mg/locality.qvr.md)
   states the conditions on stores of movers, and
   [`mg.operations`](src/mg/operations.qvr.md) states Merge and Move.
   [`mg.notation`](src/mg/notation.qvr.md) is a compact way to write feature
   sequences, and [`mg.selection`](src/mg/selection.qvr.md) adds agreement and
   fine-grained selection.
2. **Parsing.** [`mg.chart`](src/mg/chart.qvr.md) and its submodules provide
   [deduction signatures](https://quivers.dev/reference/qvr/composable-deductions/)
   over input positions, with a store that holds any number of movers under
   the Shortest Move Constraint, for use under any
   [semiring](https://quivers.dev/reference/qvr/semirings/).
   [`mg.recognizer`](src/mg/recognizer.qvr.md) runs the same rules on a lexicon
   supplied at run time and returns a checked proof.
3. **Derivations.** [`mg.derivations`](src/mg/derivations.qvr.md) checks an
   explicit proof against a lexicon and projects it to a tree that can be
   inspected and aligned with an input, and it interprets a checked proof with
   a semantics that the caller supplies. [`mg.memory`](src/mg/memory.qvr.md)
   locates the leaves of a proof in the string it derives, computes the order
   in which a top-down parser visits its nodes, and reports the tenure and
   size measures of memory usage
   ([Graf, Monette, & Zhang, 2017](https://doi.org/10.15398/jlm.v5i1.157)).
4. **Extensions.** [`mg.adjunction`](src/mg/adjunction.qvr.md),
   [`mg.coordination`](src/mg/coordination.qvr.md),
   [`mg.hypotheses`](src/mg/hypotheses.qvr.md),
   [`mg.dependencies`](src/mg/dependencies.qvr.md), and
   [`mg.third`](src/mg/third.qvr.md) implement ordered adjunction,
   across-the-board movement, gaps as assumptions, persistent features, and
   Third Merge.

[`REFERENCES.md`](README.md) lists the literature that the modules cite.

## Getting started

Use Quivers >=0.91 with its `layers` extra. In a local project, set the `mg` dependency to the path of this package before running `qvr lock`. Import `mg` in a QVR module. The [first worked example](src/mg/examples/agreement.qvr.md) contains a runnable QVR test.

## Interface

| Module | Role |
| --- | --- |
| [`mg`](src/mg.qvr.md) | The formalism, the feature notation shared by the chart signatures, and a generator of typed slots for licensees. |
| [`mg.chart`](src/mg/chart.qvr.md) | Deduction signatures for Merge and Move over input positions, with a recursive store that holds any number of movers under the Shortest Move Constraint. |
| [`mg.chart.attachment`](src/mg/chart/attachment.qvr.md) | Chart signatures for operations that are not driven by an ordinary selector: adjunction, coordination with shared movers, head movement, and missing expressions. |
| [`mg.chart.spellout`](src/mg/chart/spellout.qvr.md) | Chart signatures for covert checking, pronunciation at an intermediate landing site, rightward movement, and successive-cyclic licensors. |
| [`mg.chains`](src/mg/chains.qvr.md) | Merge and Move as functions on tuples of chains, with a Rules record fixing argument order, locality, and extraction. |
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

### Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later. Run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.87'
qvr add mg
```

Quivers resolves `mg` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

### Writing a grammar

A grammar is a deduction that extends one of the signatures, adds lexical
entries, declares its goal category with a `goal_category` fact, and names a
semiring for its weights. An entry pairs a word with a
feature sequence, written with constructors or in the
[feature notation](src/mg/notation.qvr.md): `[| ="d" +"wh" "c" |]`, for instance,
describes a head that selects a `d`, attracts a wh phrase, and projects a `c`.

The [movement example](src/mg/examples/movement.qvr.md) develops a grammar of this
kind and counts its derivations, and the
[chart examples](src/mg/examples/charts.qvr.md) extend the signatures with
remnant movement, covert movement, and coordination. To work with individual
steps instead of a chart, call `merge` and `move` from
[`mg.operations`](src/mg/operations.qvr.md) directly, as the
[minimal pairs](src/mg/examples/conformance.qvr.md) do, or write a proof and check
it with [`realize`](src/mg/derivations.qvr.md#one-grammar-for-the-entire-tree).

The examples share three [rule profiles](src/mg/examples/rule_profiles.qvr.md), each
following a published definition of Merge and Move. The remaining examples each
take up one topic:
[recognition](src/mg/examples/recognition.qvr.md) with more than two movers,
[agreement and case](src/mg/examples/agreement.qvr.md),
[persistent features](src/mg/examples/persistence.qvr.md),
[amalgams and parasitic gaps](src/mg/examples/secondary.qvr.md), the
[feature notation](src/mg/examples/notation.qvr.md),
[locating the leaves of a proof](src/mg/examples/proof.qvr.md), and the
[memory usage of a topicalized sentence](src/mg/examples/memory.qvr.md).

### Run the examples and tests

Quivers reads the `.qvr.md` files directly, and the examples include the
lexical entries they use. From the root of the
[workspace repository](https://github.com/quivers-dev/grammars), the first
command below links `mg` to its sibling packages by path, then locks, builds,
and runs every literate test of the package and the Python checks in
`checks/`. The second runs one example in place, with the package directories
as module roots.

```sh
qvr ci source --member mg
qvr test --root packages/grammar --root packages/mg packages/mg/mg/examples/charts.qvr.md
```

### License

[MIT](LICENSE)

## Examples

- [Case, agreement, and lexical selection](src/mg/examples/agreement.qvr.md) Derives he helps him with selectional marks, varying one property at a time to find which step each requirement constrains.
- [Extending the chart signatures](src/mg/examples/charts.qvr.md) Three grammars built from the chart signatures: remnant-movement counts, Boolean membership with a local rule, and unification of hypotheses.
- [Minimal pairs for coordination, remnants, proofs, and hypotheses](src/mg/examples/conformance_extensions.qvr.md) Sets convergent derivations beside ones differing in a single rule setting or lexical item, for across-the-board extraction, remnants, adjuncts, proof checking, and hypotheses.
- [Minimal pairs for Merge and Move](src/mg/examples/conformance.qvr.md) Sets convergent derivations beside ones differing in a single rule setting or lexical item, for word order, locality, extraction, and adjunction.
- [Memory measures for movement variants](src/mg/examples/memory_variants.qvr.md) Applies the memory measures to a choice among matching chains, a covert dependency, and a chain discarded under shared extraction.
- [Memory usage in a topicalization](src/mg/examples/memory.qvr.md) Reproduces published index, outdex, tenure, and size values for a topicalized object and compares the canonical word order.
- [Selection and successive movement](src/mg/examples/movement.qvr.md) Builds a small chart grammar in which selector direction fixes word order and a phrase with two licensees moves twice.
- [Reading a small lexicon](src/mg/examples/notation.qvr.md) Confirms that quoted feature sequences equal stacks built from constructors, then runs Merge and Move on quoted items.
- [Persistent features](src/mg/examples/persistence.qvr.md) Varies persistent licensors and licensees on small dependency trees, including multiple wh movement and the order of jointly attracted phrases.
- [Locating repeated and silent leaves](src/mg/examples/proof.qvr.md) Aligns a repeated lexical entry and a silent head with token positions, first by hand and then with locate.
- [Searching the same grammar](src/mg/examples/recognition.qvr.md) Runs the recognizer on remnant movement, silent cycles, token boundaries, copying, and stores holding more than two movers.
- [Rule profiles for the worked grammars](src/mg/examples/rule_profiles.qvr.md) Defines the standard, head-initial, and directional Rules records shared by the other examples, each following a published formulation.
- [Amalgams and parasitic gaps](src/mg/examples/secondary.qvr.md) Derives bare pivots, a Horn amalgam, subextraction, and parasitic gaps with Third Merge, alongside controls that each fail one requirement.

## Checks

Run `qvr ci source --member mg` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate checks. Run `python -m pytest -q checks` in this package for the host checks.

## Versions

The manifest identifies version 0.4.0. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

[Package license](LICENSE).

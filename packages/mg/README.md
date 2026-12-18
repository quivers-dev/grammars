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

1. **Operations.** [`mg.chains`](mg/chains.qvr.md) defines features and
   expressions, with the choices among published variants of the formalism
   collected in one record of rules. [`mg.locality`](mg/locality.qvr.md)
   states the conditions on stores of movers, and
   [`mg.operations`](mg/operations.qvr.md) states Merge and Move.
   [`mg.notation`](mg/notation.qvr.md) is a compact way to write feature
   sequences, and [`mg.selection`](mg/selection.qvr.md) adds agreement and
   fine-grained selection.
2. **Parsing.** [`mg.chart`](mg/chart.qvr.md) and its submodules provide
   [deduction signatures](https://quivers.dev/reference/qvr/composable-deductions/)
   over input positions, with a store that holds any number of movers under
   the Shortest Move Constraint, for use under any
   [semiring](https://quivers.dev/reference/qvr/semirings/).
   [`mg.recognizer`](mg/recognizer.qvr.md) runs the same rules on a lexicon
   supplied at run time and returns a checked proof.
3. **Derivations.** [`mg.derivations`](mg/derivations.qvr.md) checks an
   explicit proof against a lexicon and projects it to a tree that can be
   inspected and aligned with an input, and it interprets a checked proof with
   a semantics that the caller supplies. [`mg.memory`](mg/memory.qvr.md)
   locates the leaves of a proof in the string it derives, computes the order
   in which a top-down parser visits its nodes, and reports the tenure and
   size measures of memory usage
   ([Graf, Monette, & Zhang, 2017](https://doi.org/10.15398/jlm.v5i1.157)).
4. **Extensions.** [`mg.adjunction`](mg/adjunction.qvr.md),
   [`mg.coordination`](mg/coordination.qvr.md),
   [`mg.hypotheses`](mg/hypotheses.qvr.md),
   [`mg.dependencies`](mg/dependencies.qvr.md), and
   [`mg.third`](mg/third.qvr.md) implement ordered adjunction,
   across-the-board movement, gaps as assumptions, persistent features, and
   Third Merge.

[`REFERENCES.md`](REFERENCES.md) lists the literature that the modules cite.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later. Run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.87'
qvr add mg
```

Quivers resolves `mg` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

## Writing a grammar

A grammar is a deduction that extends one of the signatures, adds lexical
entries, declares its goal category with a `goal_category` fact, and names a
semiring for its weights. An entry pairs a word with a
feature sequence, written with constructors or in the
[feature notation](mg/notation.qvr.md): `[| ="d" +"wh" "c" |]`, for instance,
describes a head that selects a `d`, attracts a wh phrase, and projects a `c`.

The [movement example](mg/examples/movement.qvr.md) develops a grammar of this
kind and counts its derivations, and the
[chart examples](mg/examples/charts.qvr.md) extend the signatures with
remnant movement, covert movement, and coordination. To work with individual
steps instead of a chart, call `merge` and `move` from
[`mg.operations`](mg/operations.qvr.md) directly, as the
[minimal pairs](mg/examples/conformance.qvr.md) do, or write a proof and check
it with [`realize`](mg/derivations.qvr.md#one-grammar-for-the-entire-tree).

The examples share three [rule profiles](mg/examples/rule_profiles.qvr.md), each
following a published definition of Merge and Move. The remaining examples each
take up one topic:
[recognition](mg/examples/recognition.qvr.md) with more than two movers,
[agreement and case](mg/examples/agreement.qvr.md),
[persistent features](mg/examples/persistence.qvr.md),
[amalgams and parasitic gaps](mg/examples/secondary.qvr.md), the
[feature notation](mg/examples/notation.qvr.md),
[locating the leaves of a proof](mg/examples/proof.qvr.md), and the
[memory usage of a topicalized sentence](mg/examples/memory.qvr.md).

## Run the examples and tests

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

## License

[MIT](LICENSE)

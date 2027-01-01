# Grammar

Grammars written in different formalisms tend to need the same supporting
representations: items that say which part of an input a constituent
occupies, feature descriptions that constituents must match, pairs of
categories and meanings, and derivations that can be inspected after
parsing. `grammar` defines these representations for
[QVR](https://quivers.dev/reference/qvr/), together with the operations that
their mathematics supports, so that packages for particular formalisms can
share them. The formalisms built on it are combinatory categorial grammar in
[`ccg`](../ccg/README.md),
minimalist grammar in
[`mg`](../mg/README.md), and
type-logical grammar in
[`tlg`](../tlg/README.md). The
feature structures follow the typed feature logic of unification-based
grammars, but no package implements HPSG or LFG as a formalism.

## Getting started

The package provides the parts of a grammar that can be written once and reused across formalisms. It requires Quivers 0.100 or later
with the `layers` extra, on Python 3.14 or later. To use the published
package, install Quivers and run `qvr add` from the directory that contains
your project's `qvr.toml`, as below.

```sh
python -m pip install 'quivers[layers]>=0.100'
qvr add grammars/grammar
```

Quivers resolves `grammar` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles. To use a checkout instead, set the `grammar`
dependency in your manifest to the path of this directory before running
`qvr lock`.

A module then needs only `import grammar as G` to extend the chart signature
`G.Chart`. The [agreement example](src/grammar/examples/attributes.qvr.md) is
the shortest checked source to read first.

## Interface

The principal abstractions are chart items, feature descriptions, signs,
derivation trees, and interpreters. The operations on them are functions
without effects. An operation that can fail returns its failure as a value:
selection and replacement on trees return an option, alignment returns an
`AlignmentError`, and an interpreter returns a diagnostic of a type that the
client chooses. The deduction signatures declare items and rules and carry no
weights, so the semiring in which a chart is interpreted is the client's
choice, as are the categories, the lexicon, the sort hierarchy, and the
labels of a derivation tree.

Each module states the laws of its operations beside their definitions. The
table below links each public module and gives the structures and operations
it defines and the mathematics it states.

| Module | Provides | Mathematical content |
|---|---|---|
| [`grammar`](src/grammar.qvr.md) | chart items over one interval; goal categories; quotation of atoms | items $[i, j, X]$ of a deductive parser |
| [`grammar.address`](src/grammar/address.qvr.md) | re-exports `grammar.address.trees` and `grammar.address.relations` | |
| [`grammar.address.trees`](src/grammar/address/trees.qvr.md) | subtrees, replacement, size, depth, and domain | tree domains |
| [`grammar.address.relations`](src/grammar/address/relations.qvr.md) | structural relations between addresses | dominance, precedence, and c-command |
| [`grammar.features`](src/grammar/features.qvr.md) | flat feature bundles | partial functions under extension; unification as join, generalization as meet |
| [`grammar.sign`](src/grammar/sign.qvr.md) | category–meaning pairs | lambda terms compared by normal form |
| [`grammar.yield`](src/grammar/yield.qvr.md) | chart items over two intervals; concatenation and interleaving | fan-out two; linear, nonerasing yield functions |
| [`grammar.notation`](src/grammar/notation.qvr.md) | a notation for bundles | quotations are terms of the syntax `Features` |
| [`grammar.sorts`](src/grammar/sorts.qvr.md) | sort hierarchies with multiple inheritance | the subtype order; meets and joins of finite sets of sorts |
| [`grammar.structures`](src/grammar/structures.qvr.md) | solving and unifying feature structures with shared values; re-exports `grammar.structures.graphs` | unification at a path |
| [`grammar.structures.graphs`](src/grammar/structures/graphs.qvr.md) | descriptions, graphs, and reading a solved graph | rooted graphs |
| [`grammar.structures.closure`](src/grammar/structures/closure.qvr.md) | the stages of the solver | congruence closure |
| [`grammar.comparison`](src/grammar/comparison.qvr.md) | subsumption and generalization of graphs | morphisms of feature structures; the product construction |
| [`grammar.appropriateness`](src/grammar/appropriateness.qvr.md) | attribute declarations inherited through the hierarchy | well-typed and totally well-typed structures |
| [`grammar.paths`](src/grammar/paths.qvr.md) | regular path expressions over a solved graph | functional uncertainty as reachability |
| [`grammar.derivation`](src/grammar/derivation.qvr.md) | derivation trees, folds, and alignment with an input | catamorphisms; alignment as a bijection between leaves and tokens |
| [`grammar.interpretation`](src/grammar/interpretation.qvr.md) | interpreters from evidence to a meaning or a diagnostic, and their composition | partial functions composed with the failing stage recorded |

The works cited across the modules are collected, each with the modules that
cite it, under [Package references](src/grammar.qvr.md#package-references) in
the root module.

Use [`grammar`](src/grammar.qvr.md) for a chart whose constituents occupy one
interval and [`grammar.yield`](src/grammar/yield.qvr.md) when constituents may
occupy two. The [interleaving example](src/grammar/examples/interleaving.qvr.md)
derives the cross-serial order *a b a b* from two discontinuous constituents
and counts the resulting derivations.

For agreement over atomic values, import
[`grammar.features`](src/grammar/features.qvr.md) and unify two flat
descriptions. The [agreement example](src/grammar/examples/attributes.qvr.md)
combines third person and singular number, using [attribute
notation](src/grammar/notation.qvr.md) to write the descriptions. Use
[`grammar.sign`](src/grammar/sign.qvr.md) to pair a category with a lambda term.

When two feature paths must refer to the same value, use
[`grammar.structures`](src/grammar/structures.qvr.md). Its operations work with
[sort hierarchies](src/grammar/sorts.qvr.md) and [inherited appropriateness
constraints](src/grammar/appropriateness.qvr.md). [Graph
comparison](src/grammar/comparison.qvr.md) decides whether one description
contains at least the information of another, and [path
queries](src/grammar/paths.qvr.md) test whether a solved graph contains a path
matching a regular expression. The [structure sharing
examples](src/grammar/examples/conformance.qvr.md) work through each of these
on small graphs. A grammar defines its own sign types and structural
constraints.

Use [`grammar.derivation`](src/grammar/derivation.qvr.md) to represent a proof as
a tree whose leaves record input positions, and to
[align](src/grammar/examples/derivation.qvr.md) those leaves with an input. A
parametrized fold lets the same analysis operate on trees whose labels come
from different formalisms.

Use [`grammar.address`](src/grammar/address.qvr.md) to refer to the nodes of a
derivation by address: select or replace the subtree at an address, measure
the size and depth of a tree, and test dominance, precedence, and c-command
between two nodes. The [binding example](src/grammar/examples/command.qvr.md)
uses c-command to find the noun phrases that can serve as the antecedent of
a reflexive.

Use [`grammar.interpretation`](src/grammar/interpretation.qvr.md) to read a
meaning off a derivation. An interpreter takes the evidence a grammar
provides, such as a proof and its lexical meanings, and returns a meaning or a
diagnostic, and `compose` chains two interpreters while recording which of
them failed.

## Examples

- [Agreement with partial information](src/grammar/examples/attributes.qvr.md)
  asks what two partial descriptions of one constituent jointly require. It
  unifies a person description with a number description in both orders, and
  the result rejects a conflicting plural.
- [The noun phrases that can bind a reflexive](src/grammar/examples/command.qvr.md)
  finds the noun phrases that c-command a reflexive in a derivation tree. Only
  the subject remains, and replacing the subject yields the other member of a
  minimal pair.
- [Properties of feature structures](src/grammar/examples/conformance.qvr.md)
  tests eight properties of feature structures, from sharing across the roots
  of a rule to inherited appropriateness and unbounded paths.
- [Aligning repeated entries and silent leaves](src/grammar/examples/derivation.qvr.md)
  asks which token each leaf of a proof pronounces when one lexical entry
  occurs twice around a silent head. The alignment follows input order, and
  each alignment error is reported for a tree that violates one condition.
- [Interleaving two constituents](src/grammar/examples/interleaving.qvr.md)
  adds a lexicon and one rule to the two-interval chart. The count of
  derivations is one for the cross-serial order *a b a b* and zero for the two
  other orders tested.

## Checks

Quivers reads the `.qvr.md` files directly, and the examples include the
lexical entries they use. From the root of the
[workspace repository](https://github.com/quivers-dev/grammars), the first
command below locks and builds the package, then runs its literate tests and
the Python checks in `checks/`. The second runs one example with the package's
source directory as its module root.

```sh
qvr ci source --member grammar
qvr test --root packages/grammar/src packages/grammar/src/grammar/examples/attributes.qvr.md
```

With a lockfile in this package directory, `qvr test --no-cache src` runs the
literate tests alone. The tests and examples check the stated laws on the
particular structures they construct, and the properties check them on drawn
[bundles](src/grammar/features.qvr.md#the-laws-as-properties),
[sort hierarchies](src/grammar/sorts.qvr.md#the-laws-as-properties), and
[graphs](src/grammar/comparison.qvr.md#the-laws-as-properties). For instance,
one property draws three graphs and checks that the third subsumes the
generalization of the first two whenever it subsumes both. A property
supports its law only for the cases it draws. The comparisons are exact,
apart from the derivation counts of the interleaving example, which are
integers compared within $10^{-9}$.

Run `python -m pytest -q checks` in the package directory to run the
[host check](checks/test_grammar_closures.py) alone. The check computes four
least fixed points directly in Python: the subtype order, the congruence
that a description forces, the nodes reachable from a root, and the
endpoints of a path expression. It compares each with the result of the
corresponding QVR deduction on the same seeded random inputs, which include
cyclic hierarchies and graphs.

## Versions

The manifest identifies version 0.4.0, which requires Quivers 0.100 or later
and is the version that the Grammars workspace release publishes. See the
[changelog](CHANGELOG.md) for the changes in each version.

## License

The package is released under the MIT License, copyright Aaron Steven White
([LICENSE](LICENSE)). It contains no separately licensed material.

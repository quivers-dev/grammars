# Grammar

Grammars written in different formalisms tend to need the same supporting
representations: items that say which part of an input a constituent
occupies, feature descriptions that constituents must match, pairs of
categories and meanings, and derivations that can be inspected after
parsing. `grammar` provides these representations for
[QVR](https://quivers.dev/reference/qvr/), together with the operations that
their mathematics supports, so that packages for particular formalisms can
share them. The formalisms built on it are combinatory categorial grammar in
[`ccg`](https://github.com/quivers-dev/grammars/tree/main/packages/ccg),
minimalist grammar in
[`mg`](https://github.com/quivers-dev/grammars/tree/main/packages/mg), and
type-logical grammar in
[`tlg`](https://github.com/quivers-dev/grammars/tree/main/packages/tlg). The
feature structures follow the typed feature logic of unification-based
grammars, but no package implements HPSG or LFG as a formalism.

Each module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/): it states a
problem, defines the objects that address it, and gives the code that
realizes the definitions, with tests that check both what the code accepts
and what it rejects.

## Getting started

Use Quivers >=0.91 with its `layers` extra. In a local project, set the `grammar` dependency to the path of this package before running `qvr lock`. Import `grammar` in a QVR module. The [first worked example](src/grammar/examples/attributes.qvr.md) contains a runnable QVR test.

## Interface

| Module | Provides | Mathematical content |
|---|---|---|
| [`grammar`](src/grammar.qvr.md) | chart items over one interval; quotation of atoms | items $[i, j, X]$ of a deductive parser |
| [`grammar.yield`](src/grammar/yield.qvr.md) | chart items over two intervals; concatenation and interleaving | fan-out two; linear, nonerasing yield functions |
| [`grammar.features`](src/grammar/features.qvr.md) | flat feature bundles | partial functions under extension; unification as join, generalization as meet |
| [`grammar.notation`](src/grammar/notation.qvr.md) | a notation for bundles | interpretation by structural recursion |
| [`grammar.sorts`](src/grammar/sorts.qvr.md) | sort hierarchies with multiple inheritance | the subtype order; meets and joins of finite sets of sorts |
| [`grammar.structures`](src/grammar/structures.qvr.md) | feature structures with shared values | rooted graphs; congruence closure; unification at a path |
| [`grammar.comparison`](src/grammar/comparison.qvr.md) | subsumption and generalization of graphs | morphisms of feature structures; the product construction |
| [`grammar.appropriateness`](src/grammar/appropriateness.qvr.md) | attribute declarations inherited through the hierarchy | well-typed and totally well-typed structures |
| [`grammar.paths`](src/grammar/paths.qvr.md) | regular path expressions over a solved graph | functional uncertainty as reachability |
| [`grammar.sign`](src/grammar/sign.qvr.md) | category–meaning pairs | lambda terms compared by normal form |
| [`grammar.derivation`](src/grammar/derivation.qvr.md) | derivation trees, folds, and alignment with an input | catamorphisms; alignment as a bijection between leaves and tokens |
| [`grammar.address`](src/grammar/address.qvr.md) | subtrees, replacement, size, depth, and structural relations | tree domains; dominance, precedence, and c-command |
| [`grammar.interpretation`](src/grammar/interpretation.qvr.md) | interpreters from evidence to a meaning or a diagnostic, and their composition | partial functions composed with the failing stage recorded |

### Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later. Run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.87'
qvr add grammar
```

Quivers resolves `grammar` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

### Representing constituents and features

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
comparison](src/grammar/comparison.qvr.md) compares how much information two
descriptions encode, and [path queries](src/grammar/paths.qvr.md) test whether a
solved graph contains a path matching a regular expression. The [structure
sharing examples](src/grammar/examples/conformance.qvr.md) work through each of
these on small graphs. A grammar defines its own sign types and structural
constraints.

### Inspecting derivations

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
supplies, such as a proof and its lexical meanings, and returns a meaning or a
diagnostic, and `compose` chains two interpreters while recording which of
them failed.

### Run the examples and tests

Quivers reads the `.qvr.md` files directly, and the examples include the
lexical entries they use. From the root of the
[workspace repository](https://github.com/quivers-dev/grammars), the first
command below locks, builds, and runs every literate test of the package. The
second runs one example in place, with the package directory as its module
root.

```sh
qvr ci source --member grammar
qvr test --root packages/grammar packages/grammar/grammar/examples/attributes.qvr.md
```

### References

The works cited across the modules are collected in
[REFERENCES.md](README.md), each with the modules that cite it.

### License

[MIT](LICENSE)

## Examples

- [Agreement with partial information](src/grammar/examples/attributes.qvr.md) Unifies a person description with a number description in both orders and checks that the result rejects a conflicting plural.
- [Which noun phrases can bind a reflexive?](src/grammar/examples/command.qvr.md) Finds the noun phrases that c-command a reflexive in a derivation tree and builds a minimal pair by replacing the subject.
- [What does a successful unification preserve?](src/grammar/examples/conformance.qvr.md) Tests eight properties of feature structures, from sharing across the roots of a rule to inherited appropriateness and unbounded paths.
- [Aligning repeated entries and silent leaves](src/grammar/examples/derivation.qvr.md) Aligns a proof that reuses one lexical entry around a silent head with its input, and checks each alignment error.
- [Interleaving two constituents](src/grammar/examples/interleaving.qvr.md) Adds a lexicon and one rule to the two-interval chart so that only the cross-serial order a b a b is derived.

## Checks

Run `qvr ci source --member grammar` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate checks.

## Versions

The manifest identifies version 0.4.0. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

[Package license](LICENSE).

# Categorial grammars

In a [categorial grammar](https://en.wikipedia.org/wiki/Categorial_grammar),
the category of an expression records what the expression combines with and
what results: a verb phrase of category $S \backslash NP$ takes a noun phrase
on its left to yield a sentence. Frameworks in this tradition largely agree on
what a category is and differ in which rules relate categories
([Bar-Hillel, 1953](https://doi.org/10.2307/410452); [Lambek, 1958](https://doi.org/10.1080/00029890.1958.11989160);
[Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001); [Moortgat, 1997](https://doi.org/10.1016/B978-044481714-3/50005-9)),
so a comparison between two of them is clearest when the categories stay fixed
and only the rules change.

`categorial` defines the categories and deduction signatures that these
frameworks share in [QVR](https://quivers.dev/reference/qvr/). It separates
categories from rules: a grammar can use the same category constructors with
different rules for application and composition, and it can choose a semiring
independently of its lexicon. The two formalisms built on it are combinatory
categorial grammar in
[`ccg`](https://github.com/quivers-dev/grammars/tree/main/packages/ccg) and
type-logical grammar in
[`tlg`](https://github.com/quivers-dev/grammars/tree/main/packages/tlg).

## Getting started

Use Quivers >=0.91 with its `layers` extra. In a local project, set the `categorial` dependency to the path of this package before running `qvr lock`. Import `categorial` in a QVR module. The [first worked example](src/categorial/examples/application.qvr.md) contains a runnable QVR test.

## Interface

| Module | Role |
| --- | --- |
| [`categorial`](src/categorial.qvr.md) | Defines categories with slashes, products, and modalities, their unification with diagnostics, and deduction signatures for grammars to extend. |
| [`categorial.unification`](src/categorial/unification.qvr.md) | Applies a functor encoded as a feature structure to its argument, letting argument and result share values such as number. |
| [`categorial.notation`](src/categorial/notation.qvr.md) | Declares a formula language with CCG and Lambek notations, which write the backward slash in opposite argument orders. |
| [`categorial.structure`](src/categorial/structure.qvr.md) | Summarizes a category by its shape, spine, arity, order, polarity, and atom counts, independently of any deduction. |
| [`categorial.interpretation`](src/categorial/interpretation.qvr.md) | Turns a CCG or type-logical interpreter of signs into one returning a meaning computed from category and term. |

### What the package provides

The package has five public modules. Each module but the last has its own
examples, and the last is used by the interpreters of `ccg` and `tlg`.

| Module | Provides | Examples |
|---|---|---|
| [`categorial`](src/categorial.qvr.md) | Categories over atoms, slashes, products, unary operators, and additive connectives; unification with a diagnostic; deduction signatures for application, harmonic composition, products, and modalities | [application](src/categorial/examples/application.qvr.md), [diagnostics](src/categorial/examples/diagnostics.qvr.md) |
| [`categorial.notation`](src/categorial/notation.qvr.md) | Two notations for writing categories, which differ in the order of the operands of the backward slash | [result first](src/categorial/examples/notation.qvr.md), [argument first](src/categorial/examples/lambek.qvr.md) |
| [`categorial.structure`](src/categorial/structure.qvr.md) | The spine, arity, and order of a category, the polarity of its atomic categories, and the count that every derivation preserves | [structure](src/categorial/examples/structure.qvr.md) |
| [`categorial.unification`](src/categorial/unification.qvr.md) | Application over feature structures, in which a functor can share values between its argument and result | [agreement](src/categorial/examples/conformance.qvr.md) |
| [`categorial.interpretation`](src/categorial/interpretation.qvr.md) | `map_sign`, which turns an interpreter returning a category paired with a lambda term into one returning another meaning computed from both | |

The rules that the root module states follow from the residuation laws of
[Lambek (1958)](https://doi.org/10.1080/00029890.1958.11989160), together with the associativity of the product in
the case of composition and currying. Under these laws, the two slashes are the
residuals of the product:

$$
A \bullet B \le C \iff A \le C / B \iff B \le C \backslash A.
$$

Here and throughout the package, the result of a slash is written before its
argument. The packages `ccg` and `tlg` extend the signatures with the rules of
combinatory categorial grammar and type-logical grammar, respectively, and the
feature bundles and feature structures come from
[`grammar`](https://github.com/quivers-dev/grammars/tree/main/packages/grammar).

### Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later. Run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.87'
qvr add categorial
```

Quivers resolves `categorial` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

### Writing a grammar

Start with the [application example](src/categorial/examples/application.qvr.md).
Both deductions use the same lexicon. Backward application suffices to derive
*Kim sleeps*, and forward application lets the second deduction also combine
*the* and *dog* before applying the verb.

Import [`categorial`](src/categorial.qvr.md) for category constructors and rule
signatures. In [`categorial.notation`](src/categorial/notation.qvr.md), the CCG
notation writes `S \ NP` and the Lambek notation writes `NP \ S` for a verb
phrase that takes a subject on its left. Both produce `Under(S, NP)`.

Use [`categorial.unification`](src/categorial/unification.qvr.md) to share feature
values between a functor's argument and result. In the
[modifier example](src/categorial/examples/conformance.qvr.md), a modified noun
inherits the number of the noun it combines with. When two categories do not
unify, [the unification diagnostic](src/categorial.qvr.md#explaining-a-mismatch)
gives the path to the first feature, atom, or connective at which they differ.

Use [`categorial.structure`](src/categorial/structure.qvr.md) to ask what a
category requires before any rule applies. The [structure
example](src/categorial/examples/structure.qvr.md) lists the arguments of a
transitive verb, computes the order of a relative pronoun, and shows that the
categories of *the sleeps* cannot combine into a sentence because they leave a
noun unaccounted for.

### Run the examples and tests

Quivers reads the `.qvr.md` files directly, and the examples include the
lexical entries they use. From the root of the
[workspace repository](https://github.com/quivers-dev/grammars), the first
command below links `categorial` to `grammar` by path, then locks, builds, and
runs every literate test of the package. The second runs one example in place,
with the package directories as module roots.

```sh
qvr ci source --member categorial
qvr test --root packages/grammar --root packages/categorial packages/categorial/categorial/examples/application.qvr.md
```

### References

The works cited in the modules are collected in [REFERENCES.md](README.md).

### License

[MIT](LICENSE)

## Examples

- [Directions of application](src/categorial/examples/application.qvr.md) Counts derivations of two short sentences when a grammar admits backward application alone or both directions, over one lexicon.
- [A modifier that agrees with its argument](src/categorial/examples/conformance.qvr.md) Builds a modifier whose argument and result share a number value, then checks that application recovers that number.
- [Diagnostics for failed unification](src/categorial/examples/diagnostics.qvr.md) Checks that the unifier reports each feature, direction, mode, atom, or connective conflict at the path where it arises.
- [Argument first on a leftward slash](src/categorial/examples/lambek.qvr.md) Reads a transitive verb in the Lambek notation and confirms that its backward slash yields S from NP.
- [Result first on a leftward slash](src/categorial/examples/notation.qvr.md) Parses five formulas in the CCG notation to fix operator precedence, the slash a mode marks, and the backward slash's result.
- [Structural measures of lexical categories](src/categorial/examples/structure.qvr.md) Computes spines, order, polarity, and atom counts for four lexical categories and relates count balance to derivability.

## Checks

Run `qvr ci source --member categorial` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate checks.

## Versions

The manifest identifies version 0.4.0. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

[Package license](LICENSE).

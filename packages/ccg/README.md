# Combinatory categorial grammar

In [combinatory categorial grammar](https://ncatlab.org/nlab/show/combinatory+categorial+grammar)
(CCG), a lexicon assigns each word a category such as $(S\backslash NP)/NP$,
and a small inventory of combinatory rules determines how adjacent categories
combine ([Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001)).
The central rules are application, composition ($\mathbf{B}$), type raising
($\mathbf{T}$), and substitution ($\mathbf{S}$):

$$\frac{X/Y \qquad Y}{X}\ {>} \qquad \frac{X/Y \qquad Y/Z}{X/Z}\ {>}\mathbf{B} \qquad \frac{X}{T/(T\backslash X)}\ {>}\mathbf{T} \qquad \frac{(X/Y)/Z \qquad Y/Z}{X/Z}\ {>}\mathbf{S}$$

Analyses stated in CCG tend to differ less in their lexicons than in which
rules they admit, to what degree, and under what restrictions, and so a
comparison between two analyses is clearest when the lexicon stays fixed.

`ccg` implements CCG in [QVR](https://quivers.dev/reference/qvr/). It provides
each rule as a deduction signature that a grammar selects and bounds
independently, so that we can keep a lexicon fixed while varying which
combinators apply, which normal forms the grammar admits, or how derivations
are weighted. It also checks explicit derivations, interprets them as lambda
terms, and reads word-word dependencies off them. The categories come from
[`categorial`](https://github.com/quivers-dev/grammars/tree/main/packages/categorial),
which `ccg` shares with the type-logical grammars of
[`tlg`](https://github.com/quivers-dev/grammars/tree/main/packages/tlg).

## Getting started

Use Quivers >=0.91 with its `layers` extra. In a local project, set the `ccg` dependency to the path of this package before running `qvr lock`. Import `ccg` in a QVR module. The [first worked example](src/ccg/examples/certificates.qvr.md) contains a runnable QVR test.

## Interface

| Module | Role |
| --- | --- |
| [`ccg`](src/ccg.qvr.md) | Offers the combinatory rules of CCG as chart signatures that a grammar selects and bounds independently of its lexicon. |
| [`ccg.prediction`](src/ccg/prediction.qvr.md) | States Wittenburg's predictive combinators, their generalization to both directions and longer argument sequences, and subject prediction. |
| [`ccg.raising`](src/ccg/raising.qvr.md) | States type raising licensed by a marker, the binary analysis of coordination, and the attachment of punctuation as chart signatures. |
| [`ccg.semantics`](src/ccg/semantics.qvr.md) | Pairs each combinatory rule with its lambda-term combinator and applies the combinator to the terms of a rule's premises. |
| [`ccg.readings`](src/ccg/readings.qvr.md) | Assigns each proof that a chart finds a lambda term of the semantic type of its category, by a checked interpretation with one operation per rule instance. |
| [`ccg.skeletons`](src/ccg/skeletons.qvr.md) | Interprets each proof that a chart finds with one variable per word, so that the dependency relation can be read off all proofs of a sentence. |
| [`ccg.normal_form`](src/ccg/normal_form.qvr.md) | Implements the Eisner normal form and the Hockenmaier and Bisk extensions, for charts and for checking explicit proofs. |
| [`ccg.bounded_normal_form`](src/ccg/bounded_normal_form.qvr.md) | Compares two chart normal forms for composition bounded at degree two, which differ on whether a degree-two composition may feed another. |
| [`ccg.modal`](src/ccg/modal.qvr.md) | Provides the four slash modes of Baldridge and Kruijff, with application, composition, substitution, D, and raising relativized to them. |
| [`ccg.permissions`](src/ccg/permissions.qvr.md) | Derives the test on a single pair of slash modes from the rule instances of the modal composition chart, and checks that permissions meet by intersection. |
| [`ccg.rules`](src/ccg/rules.qvr.md) | States composition, substitution, D, and type raising as partial functions on categories, parameterized by degree, direction, and mode. |
| [`ccg.licensing`](src/ccg/licensing.qvr.md) | States the four conditions under which the proof checker combines two premises by a named binary rule, and the order in which it passes them. |
| [`ccg.proof`](src/ccg/proof.qvr.md) | Replays an explicit CCG proof against a lexical assignment, returning the derived sign, each intermediate judgment, or the first failure. |
| [`ccg.dependencies`](src/ccg/dependencies.qvr.md) | Reads word-to-word dependencies off the normalized skeleton of a CCG proof. |
| [`ccg.analysis`](src/ccg/analysis.qvr.md) | Replays one CCG proof over word variables, interprets coordinators pointwise, and tests whether two proofs differ only in bracketing. |
| [`ccg.multiset`](src/ccg/multiset.qvr.md) | Implements Hoffman's Multiset-CCG for free word order, as chart signatures and as operations computing meaning and information structure. |
| [`ccg.spines`](src/ccg/spines.qvr.md) | Decomposes composition into unary and binary chart steps, so that a grammar can compose at any degree, modal or plain. |
| [`ccg.openccg`](src/ccg/openccg.qvr.md) | Gives O-CCG chart signatures with eight modes and slash activity, for checking derivations against the OpenCCG rules. |

### Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later. Run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.91'
qvr add ccg
```

Quivers resolves `ccg` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

### Writing a grammar

Start with [the example that adds a rule and a lexicon](src/ccg/examples/extensions.qvr.md).
It inherits rules from [`ccg`](src/ccg.qvr.md), adds a rule licensing bare nouns
as noun phrases, and uses the same lexicon to count derivations and to find
the highest log weight. It also shows how to restrict type raising to
particular lexical entries.

The package has three layers, which answer different questions about a
grammar.

1. **Chart signatures** determine which strings a grammar derives and with
   what weight. The [main chart](src/ccg.qvr.md) includes application,
   composition, substitution, the D combinator, and coordination, and
   separate modules give [predictive composition](src/ccg/prediction.qvr.md)
   and [type raising, binary coordination, and punctuation](src/ccg/raising.qvr.md).
   Choose [recursive composition](src/ccg/spines.qvr.md) for longer argument
   spines, the [four-mode calculus](src/ccg/modal.qvr.md) or the
   [O-CCG rules](src/ccg/openccg.qvr.md) to restrict which slashes participate
   in a combinator, and [Multiset-CCG](src/ccg/multiset.qvr.md) to allow a
   functor to select from its outstanding arguments. The
   [normal-form signatures](src/ccg/normal_form.qvr.md) remove derivations that
   differ only in bracketing, and their
   [bounded variants](src/ccg/bounded_normal_form.qvr.md) do so for composition
   of fixed degree.
2. **Interpretations of proofs** assign each proof that a chart finds a
   value, computed by a checked operation for each rule instance. The
   [typed readings](src/ccg/readings.qvr.md) give the lambda term of the
   semantic type of the category, and the [skeletons](src/ccg/skeletons.qvr.md)
   give the term from which the [dependency relation](src/ccg/dependencies.qvr.md)
   lists which word fills which argument position of which other word. A
   Boolean chart can also find and check a
   [certificate](src/ccg/examples/certificates.qvr.md) for a sentence.
3. **Operations on one explicit derivation** check a proof against a
   lexical assignment under a run-time permission function, a normal-form
   policy and a list of type changes. The [proof checker](src/ccg/proof.qvr.md)
   derives its sign or, through `ccg.proof.interpretation`, reports why the
   proof is rejected, using the [category operations](src/ccg/rules.qvr.md),
   the [conditions on a binary step](src/ccg/licensing.qvr.md), the
   [permission test](src/ccg/permissions.qvr.md) that it reads off the modal
   chart, and the [operations on terms](src/ccg/semantics.qvr.md). The
   [proof inspector](src/ccg/proof.qvr.md#inspecting-a-proof) recovers the
   judgment at each step or locates the first rejected inference, and the
   [proof analysis](src/ccg/analysis.qvr.md) reads the dependencies of the
   proof and tests whether two proofs are spuriously ambiguous.

The [root module](src/ccg.qvr.md#generative-capacity-and-parsing-complexity)
relates the choice of rules and bounds to the generative capacity of the
resulting grammar, and [REFERENCES.md](README.md) lists the literature
the modules draw on.

### Examples

Each example fixes a lexicon or a proof and varies one property of the
grammar.

| Example | Question |
| --- | --- |
| [extensions](src/ccg/examples/extensions.qvr.md) | How do we add a lexicon, a local rule, and a semiring? |
| [combinators](src/ccg/examples/combinators.qvr.md) | Which category does each combinator derive in a chart? |
| [conformance](src/ccg/examples/conformance.qvr.md) | Which single change to a pair of categories blocks a rule? |
| [deeper](src/ccg/examples/deeper.qvr.md) | How do we compose at a degree beyond the finite schemata? |
| [prediction](src/ccg/examples/prediction.qvr.md) | Which pair combines first under predictive composition? |
| [readings](src/ccg/examples/readings.qvr.md) | Do all proofs of a sentence share a reading and its dependencies? |
| [certificates](src/ccg/examples/certificates.qvr.md) | How does a chart find and check one proof? |
| [derivations](src/ccg/examples/derivations.qvr.md) | What does an explicit proof establish? |
| [inspection](src/ccg/examples/inspection.qvr.md) | What is derived at each step, and where does a proof fail? |
| [dependencies](src/ccg/examples/dependencies.qvr.md) | Which word fills which argument? |
| [directional](src/ccg/examples/directional.qvr.md) | When does a slash become inert? |
| [opensubstitution](src/ccg/examples/opensubstitution.qvr.md) | How does substitution treat directional slash types? |
| [word_order](src/ccg/examples/word_order.qvr.md) | Which scrambled orders require composition? |
| [scrambling](src/ccg/examples/scrambling.qvr.md) | Do scrambled orders share an interpretation? |

### Run the examples and tests

Quivers reads the `.qvr.md` files directly, and the examples include the
lexical entries they use. From the root of the
[workspace repository](https://github.com/quivers-dev/grammars), the first
command below links `ccg` to its sibling packages by path, then locks, builds,
and runs every literate test of the package and the Python checks in
`checks/`. The second runs one example in place, with the package directories
as module roots.

```sh
qvr ci source --member ccg
qvr test --root packages/grammar --root packages/categorial --root packages/ccg packages/ccg/ccg/examples/extensions.qvr.md
```

### License

[MIT](LICENSE)

## Examples

- [Finding and checking a proof](src/ccg/examples/certificates.qvr.md) Uses the finite Boolean certificates of a CCG chart to find a proof of a sentence, check an offered proof against its input, and check one rule step.
- [Which combinations reach the chart goal?](src/ccg/examples/combinators.qvr.md) Adds a selecting third word to check the exact category that each combinator yields in the unmarked and four-mode charts.
- [Minimal pairs for category operations](src/ccg/examples/conformance.qvr.md) Compares calls to the category operations that differ in one direction, mode, degree, or crossing policy.
- [Composing across four mixed slashes](src/ccg/examples/deeper.qvr.md) Derives a degree-four composition with the recursive chart, lifts D twice, and checks which slash modes license each step.
- [Which word fills which argument?](src/ccg/examples/dependencies.qvr.md) Checks the dependency analysis on raising, coordination, substitution, and ambiguous phrases against dependencies expected on linguistic grounds.
- [What does a proof establish?](src/ccg/examples/derivations.qvr.md) Pairs accepted CCG proofs with minimally different rejected ones to isolate the assignment, policy, or restriction each relies on.
- [When does a slash become inert?](src/ccg/examples/directional.qvr.md) Tests when crossed composition in O-CCG makes transferred slashes inert, starting from a published example and varying the degree bound.
- [Adding a lexicon and a local rule](src/ccg/examples/extensions.qvr.md) Builds a bare-noun grammar with a local rule and raising markers, then varies its semiring and its normal form.
- [Inspecting explicit CCG proofs](src/ccg/examples/inspection.qvr.md) Walks through the proof inspector's tree, reading intermediate judgments, coordinators, and type changes and locating the first failure.
- [Substitution with directional slashes](src/ccg/examples/opensubstitution.qvr.md) Probes OpenCCG substitution with words that vary slash activity and mode, then checks that composition leaves the judgments unchanged.
- [Which pair combines first?](src/ccg/examples/prediction.qvr.md) Tests predictive composition for subjects and several arguments, finding one analysis per string without ordinary composition and two with it.
- [Readings and dependencies of every proof](src/ccg/examples/readings.qvr.md) Attaches typed readings and skeletons to small grammars and checks the meaning and the dependencies of every proof that the chart finds.
- [Checking argument and information structure](src/ccg/examples/scrambling.qvr.md) Replays each order of a scrambled transitive clause with Multiset-CCG operations and confirms that all yield one meaning.
- [A shared lexicon for two Multiset-CCG grammars](src/ccg/examples/word_order.qvr.md) Counts Multiset-CCG analyses of several word orders with and without composition to find which scrambling needs composition.

## Checks

Run `qvr ci source --member ccg` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate checks. Run `python -m pytest -q checks` in this package for the host checks.

## Versions

The manifest identifies version 0.4.0. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

[Package license](LICENSE).

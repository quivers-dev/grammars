# Combinatory categorial grammar

In [combinatory categorial grammar](https://ncatlab.org/nlab/show/combinatory+categorial+grammar) (CCG), a lexicon assigns each word a category such as $(S\backslash NP)/NP$, and a small inventory of combinatory rules determines how adjacent categories combine ([Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001)). The central rules are application, composition ($\mathbf{B}$), type raising ($\mathbf{T}$), and substitution ($\mathbf{S}$):

$$\frac{X/Y \qquad Y}{X}\ {>} \qquad \frac{X/Y \qquad Y/Z}{X/Z}\ {>}\mathbf{B} \qquad \frac{X}{T/(T\backslash X)}\ {>}\mathbf{T} \qquad \frac{(X/Y)/Z \qquad Y/Z}{X/Z}\ {>}\mathbf{S}$$

`ccg` states these rules and several published variants of them in [QVR](https://quivers.dev/reference/qvr/), each as a deduction signature that a grammar selects and bounds independently of its lexicon. It also checks explicit derivations, interprets them as lambda terms, and reads word-word dependencies off them. The package implements the formalism and contains no broad-coverage grammar of any language: the lexicons in its examples are fragments of a few words.

## Getting started

Analyses stated in CCG tend to differ less in their lexicons than in which rules they admit, to what degree, and under what restrictions. The package thus lets a client keep a lexicon fixed while varying which combinators apply, which normal forms the grammar admits, or how derivations are weighted.

Install Quivers 0.97 or later with its `layers` extra under Python 3.14 or later, and run `qvr add` from the directory containing the `qvr.toml` of the client project, as the commands below do.

```sh
python -m pip install 'quivers[layers]>=0.97'
qvr add ccg
```

`qvr add` resolves `ccg` through the default atproto index of Quivers, and so it installs the newest published release, which may precede the version in a checkout. To use a checkout, set the `ccg` dependency of the client to the path of this directory before running `qvr lock`. The [package guide](https://quivers.dev/reference/qvr/packages/) describes version constraints and lockfiles.

A QVR module then begins with `import ccg`. The [first worked example](src/ccg/examples/certificates.qvr.md) finds a proof of a three-word sentence in a Boolean chart and checks it, and the [worked extension](src/ccg/examples/extensions.qvr.md) is the place to start when writing a grammar. That example inherits rules from [`ccg`](src/ccg.qvr.md), adds a rule that licenses bare nouns as noun phrases, restricts type raising to particular lexical entries, and uses one lexicon both to count derivations and to find the highest log weight.

## Interface

The package has three layers, which answer different questions about a grammar.

1. Chart signatures determine which strings a grammar derives and with what weight. The [main chart](src/ccg.qvr.md) includes application, composition, substitution, the D combinator, and coordination, and separate modules give [predictive composition](src/ccg/prediction.qvr.md) and [type raising, binary coordination, and punctuation](src/ccg/raising.qvr.md). Choose [recursive composition](src/ccg/spines.qvr.md) for longer argument spines, the [four-mode calculus](src/ccg/modal.qvr.md) or the [O-CCG rules](src/ccg/openccg.qvr.md) to restrict which slashes participate in a combinator, and [Multiset-CCG](src/ccg/multiset.qvr.md) to allow a functor to select from its outstanding arguments. The [normal-form signatures](src/ccg/normal_form.qvr.md) remove derivations that differ only in bracketing, and their [bounded variants](src/ccg/bounded_normal_form.qvr.md) do so for composition of fixed degree.
2. Interpretations of proofs assign a value to each proof that a chart finds, computed by a checked operation for each rule instance. The [typed readings](src/ccg/readings.qvr.md) give the lambda term of the semantic type of the category, and the [skeletons](src/ccg/skeletons.qvr.md) give the term from which the [dependency relation](src/ccg/dependencies.qvr.md) lists which word fills which argument position of which other word. A Boolean chart can also find and check a [certificate](src/ccg/examples/certificates.qvr.md) for a sentence.
3. Operations on one explicit derivation check a proof against a lexical assignment under a run-time permission function, a normal-form policy and a list of type changes. The [proof checker](src/ccg/proof.qvr.md) derives the sign of the proof or, through `ccg.proof.interpretation`, reports why the proof is rejected. It uses the [category operations](src/ccg/rules.qvr.md), the [conditions on a binary step](src/ccg/licensing.qvr.md), the [permission test](src/ccg/permissions.qvr.md) that it reads off the modal chart, and the [operations on terms](src/ccg/semantics.qvr.md). The [proof inspector](src/ccg/inspection.qvr.md#inspecting-a-proof) recovers the judgment at each step or locates the first rejected inference, and the [proof analysis](src/ccg/analysis.qvr.md) reads the dependencies of the proof and tests whether two proofs are spuriously ambiguous.

A client supplies the atoms, the lexicon, the signatures its grammar extends with their degree bounds, the semiring, and the `depth` of the deduction. A chart returns the weight of the goal item in the chosen semiring, and a string with no derivation has the zero of that semiring. The proof checker returns the derived sign or a diagnostic with the position of the first rejected step, and it has no other effect. The rules are checked on finite sets of categories and sentences, by the literate tests and by the host checks described under [Checks](#checks). The package proves no property of a rule for all categories, and the results on generative capacity that the [root module](src/ccg.qvr.md#generative-capacity-and-parsing-complexity) relates to the choice of rules and bounds are those of the cited papers.

The table below links each public module with its role. The root module also [lists the literature](src/ccg.qvr.md#package-references) that the modules draw on.

| Module | Role |
| --- | --- |
| [`ccg`](src/ccg.qvr.md) | Offers the combinatory rules of CCG as chart signatures that a grammar selects and bounds independently of its lexicon. |
| [`ccg.prediction`](src/ccg/prediction.qvr.md) | States Wittenburg's predictive combinators, their generalization to both directions and longer argument sequences, and subject prediction. |
| [`ccg.raising`](src/ccg/raising.qvr.md) | States type raising licensed by a marker, the binary analysis of coordination, and the attachment of punctuation as chart signatures. |
| [`ccg.semantics`](src/ccg/semantics.qvr.md) | Pairs each combinatory rule with its lambda-term combinator and applies the combinator to the terms of a rule's premises. |
| [`ccg.readings`](src/ccg/readings.qvr.md) | Assigns each proof that a chart finds a lambda term indexed by the semantic type of its category, through a checked interpretation with one operation per rule instance. |
| [`ccg.skeletons`](src/ccg/skeletons.qvr.md) | Interprets each proof that a chart finds with one variable per word, so that the dependency relation can be read off all proofs of a sentence. |
| [`ccg.normal_form`](src/ccg/normal_form.qvr.md) | Implements the Eisner normal form and the Hockenmaier and Bisk extensions, for charts and for checking explicit proofs. |
| [`ccg.bounded_normal_form`](src/ccg/bounded_normal_form.qvr.md) | Compares two chart normal forms for composition bounded at degree two, which differ on whether a degree-two composition may feed another. |
| [`ccg.modal`](src/ccg/modal.qvr.md) | Provides the four slash modes of Baldridge and Kruijff, with application, composition, substitution, D, and raising relativized to them. |
| [`ccg.permissions`](src/ccg/permissions.qvr.md) | Derives the test on a single pair of slash modes from the rule instances of the modal composition chart, and checks that permissions meet by intersection. |
| [`ccg.rules`](src/ccg/rules.qvr.md) | States composition, substitution, D, and type raising as partial functions on categories, parameterized by degree, direction, and mode. |
| [`ccg.licensing`](src/ccg/licensing.qvr.md) | States the four conditions under which the proof checker combines two premises by a named binary rule, and the order in which it passes them. |
| [`ccg.proof`](src/ccg/proof.qvr.md) | Replays an explicit CCG proof against a lexical assignment, returning the derived sign, each intermediate judgment, or the first failure. |
| [`ccg.inspection`](src/ccg/inspection.qvr.md) | Records the rule and the derived sign at every node of a replayed CCG proof, or reports the first problem. |
| [`ccg.dependencies`](src/ccg/dependencies.qvr.md) | Reads word-to-word dependencies off the normalized skeleton of a CCG proof. |
| [`ccg.analysis`](src/ccg/analysis.qvr.md) | Replays one CCG proof over word variables, interprets coordinators pointwise, and tests whether two proofs differ only in bracketing. |
| [`ccg.multiset`](src/ccg/multiset.qvr.md) | Implements Hoffman's Multiset-CCG for free word order, as chart signatures and as operations computing meaning and information structure. |
| [`ccg.spines`](src/ccg/spines.qvr.md) | Decomposes composition into unary and binary chart steps, so that a grammar can compose at any degree, modal or plain. |
| [`ccg.openccg`](src/ccg/openccg.qvr.md) | Gives O-CCG chart signatures with eight modes and slash activity, for checking derivations against the OpenCCG rules. |

## Examples

Each example fixes a lexicon or a proof and varies one property of the grammar. The table below gives the problem each works through and the observation its tests check. The numbers in an example are the outputs of its small lexicon and illustrate the use of the interface.

| Example | Problem | Expected observation |
| --- | --- | --- |
| [Finding and checking a proof](src/ccg/examples/certificates.qvr.md) | Finding one proof with a chart and checking it | The Boolean chart proves the sentence and refutes the verb-initial order, and a certificate replays only against its own tokens. |
| [The category that each combinator derives](src/ccg/examples/combinators.qvr.md) | The category that each combinator derives in a chart | With a selecting third word, each combinator of the unmarked and four-mode charts yields its category once, and a minimally different category yields none. |
| [Minimal pairs for category operations](src/ccg/examples/conformance.qvr.md) | The single change to a pair of categories that blocks a rule | Calls to the category operations that differ in one direction, mode, degree, or crossing policy differ in whether they return a category. |
| [Composing across four mixed slashes](src/ccg/examples/deeper.qvr.md) | Composition at a degree beyond the finite schemata | The recursive chart finds a single proof of a degree-four composition, D lifts twice, and the slash modes determine which steps are licensed. |
| [The word that fills each argument](src/ccg/examples/dependencies.qvr.md) | The dependencies of proofs with raising, coordination and substitution | The dependency analysis returns the dependencies expected on linguistic grounds for raising, coordination, substitution, and an attachment ambiguity. |
| [Minimal pairs of accepted and rejected proofs](src/ccg/examples/derivations.qvr.md) | The assignment, policy or restriction that an accepted proof depends on | Each accepted proof is paired with a minimally different rejected one, which isolates the assignment, policy, or restriction that the accepted proof relies on. |
| [Inert slashes under crossed composition](src/ccg/examples/directional.qvr.md) | The conditions under which a slash becomes inert | Crossed composition in O-CCG makes the transferred slashes of a published example inert, and the outcome varies with the degree bound. |
| [Adding a lexicon and a local rule](src/ccg/examples/extensions.qvr.md) | Adding a lexicon, a local rule, and a semiring to a grammar | A bare-noun grammar with raising markers gives the stated derivation counts and highest log weight, and a normal form changes the counts. |
| [Inspecting explicit CCG proofs](src/ccg/examples/inspection.qvr.md) | The judgment at each step of a proof and the location of a failure | The inspector returns the intermediate judgments, including those of coordinators and type changes, and locates a failing child before the enclosing rule. |
| [Substitution with directional slashes](src/ccg/examples/opensubstitution.qvr.md) | The treatment of directional slash types under substitution | OpenCCG substitution checks the inner activity and retains the outer activity, and adding composition leaves the judgments unchanged. |
| [The order of combination under prediction](src/ccg/examples/prediction.qvr.md) | The pair that combines first under predictive composition | Each string has one analysis without ordinary composition and two with it. |
| [Readings and dependencies of every proof](src/ccg/examples/readings.qvr.md) | Agreement of the proofs of a sentence on a reading and its dependencies | The three proofs that the chart finds for *jo likes mo* agree in meaning and in dependencies, and a shared object fills the object position of both verbs. |
| [Checking argument and information structure](src/ccg/examples/scrambling.qvr.md) | A shared interpretation across scrambled orders | The six orders of a transitive clause, replayed with the Multiset-CCG operations, preserve both argument roles. |
| [A shared lexicon for two Multiset-CCG grammars](src/ccg/examples/word_order.qvr.md) | The scrambled orders that require composition | The counts of analyses with and without composition differ on the orders in which an embedded argument is scrambled into the matrix clause. |

## Checks

Quivers reads the `.qvr.md` files directly, and the examples include the lexical entries they use. Run the commands below from the root of the [workspace repository](https://github.com/quivers-dev/grammars). The first links `ccg` to its sibling packages by path, then locks, builds, and runs every literate test of the package and the Python checks in `checks/`. The second runs one example in place, with the `src` directories of the three packages as module roots.

```sh
qvr ci source --member ccg
qvr test --root packages/grammar/src --root packages/categorial/src --root packages/ccg/src packages/ccg/src/ccg/examples/extensions.qvr.md
```

With a lockfile in this directory, `qvr test --no-cache src` runs the literate tests alone, and `python -m pytest -q checks` runs the host checks alone.

The literate tests compare derivation counts and weights with their expected values to within $10^{-9}$ in 64-bit floating point, and they compare categories, terms and dependencies exactly. The host checks in `checks/test_ccg_formalisms.py` compare the charts with instances enumerated independently in Python: the 32 choices of mode for the binary rules of Baldridge and Kruijff (2003, §4), the eight instances of D in Hoyt and Baldridge (2008, (26) and (27)), the argument spines of the recursive charts, the predictive schemata, the direction and activity tables of the eight-mode rules (512 pairs for composition and 32 for application), and the degree bound and substitution rule of the O-CCG charts. Both kinds of check establish agreement on the enumerated cases only.

## Versions

The manifest identifies version 0.4.0, which requires Quivers 0.97 or later. The Grammars workspace publishes the package, and `qvr add ccg` resolves a published release through the default index. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is released under the MIT License, copyright Aaron Steven White ([LICENSE](LICENSE)). It contains no separately licensed material.

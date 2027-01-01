# Combinatory categorial grammar

In [combinatory categorial grammar](https://ncatlab.org/nlab/show/combinatory+categorial+grammar) (CCG), a lexicon assigns each word a category such as $(S\backslash NP)/NP$, and a small inventory of combinatory rules determines how adjacent categories combine ([Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001)). The central rules are application, composition ($\mathbf{B}$), type raising ($\mathbf{T}$), and substitution ($\mathbf{S}$):

$$\frac{X/Y \qquad Y}{X}\ {>} \qquad \frac{X/Y \qquad Y/Z}{X/Z}\ {>}\mathbf{B} \qquad \frac{X}{T/(T\backslash X)}\ {>}\mathbf{T} \qquad \frac{(X/Y)/Z \qquad Y/Z}{X/Z}\ {>}\mathbf{S}$$

`ccg` states these rules and several published variants of them in [QVR](https://quivers.dev/reference/qvr/), each as a deduction signature that a grammar selects and bounds independently of its lexicon. It also checks explicit derivations, interprets them as lambda terms, and reads word-word dependencies off them. The package implements the formalism and contains no broad-coverage grammar of any language: the lexicons in its examples are fragments of a few words.

## Getting started

Analyses stated in CCG tend to differ less in their lexicons than in which rules they admit, to what degree, and under what restrictions. The package thus lets a client keep a lexicon fixed while varying which combinators apply, which normal forms the grammar admits, or how derivations are weighted.

Install Quivers 0.100 or later with its `layers` extra under Python 3.14 or later, and run `qvr add` from the directory containing the `qvr.toml` of the client project, as the commands below do.

```sh
python -m pip install 'quivers[layers]>=0.100'
qvr add grammars/ccg
```

`qvr add` resolves `ccg` through the default atproto index of Quivers, and so it installs the newest published release, which may precede the version in a checkout. To use a checkout, set the `ccg` dependency of the client to the path of this directory before running `qvr lock`. The [package guide](https://quivers.dev/reference/qvr/packages/) describes version constraints and lockfiles.

A QVR module then begins with `import ccg`. The [first worked example](src/ccg/examples/certificates.qvr.md) finds a proof of a three-word sentence in a Boolean chart and checks it, and the [worked extension](src/ccg/examples/extensions.qvr.md) is the place to start when writing a grammar. That example inherits rules from [`ccg`](src/ccg.qvr.md), adds a rule that licenses bare nouns as noun phrases, restricts type raising to particular lexical entries, and uses one lexicon both to count derivations and to find the highest log weight.

## Interface

A grammar specifies its atoms, its lexicon, the signatures it extends with their degree bounds, the semiring, and the `depth` of the deduction. A chart returns the weight of the goal item in the chosen semiring, and a string with no derivation has the zero of that semiring. A certificate check returns a verdict, which names the path to a refused step, and it has no other effect. The rules are checked on finite sets of categories and sentences, by the literate tests and by the host checks described under [Checks](#checks). The package proves no property of a rule for all categories, and the results on generative capacity that the page on [composition at any degree](src/ccg/spines.qvr.md#generative-capacity-and-parsing-complexity) relates to the choice of rules and bounds are those of the cited papers.

The table below links each public module with its role. The root module also [lists the literature](src/ccg.qvr.md#package-references) that the modules draw on.

| Module | Role |
| --- | --- |
| [`ccg`](src/ccg.qvr.md) | Offers the combinatory rules of CCG as chart signatures that a grammar selects and bounds independently of its lexicon. |
| [`ccg.prediction`](src/ccg/prediction.qvr.md) | States Wittenburg's predictive combinators, their generalization to both directions and longer argument sequences, and subject prediction. |
| [`ccg.raising`](src/ccg/raising.qvr.md) | States type raising licensed by a marker, the binary analysis of coordination, and the attachment of punctuation as chart signatures. |
| [`ccg.semantics`](src/ccg/semantics.qvr.md) | Pairs each combinatory rule with its lambda-term combinator and applies the combinator to the terms of a rule's premises. |
| [`ccg.readings`](src/ccg/readings.qvr.md) | Assigns each proof that a chart finds a lambda term indexed by the semantic type of its category, through a checked interpretation with one operation per rule instance. |
| [`ccg.skeletons`](src/ccg/skeletons.qvr.md) | Interprets each proof that a chart finds with one variable per word, so that the dependency relation can be read off all proofs of a sentence. |
| [`ccg.normal_form`](src/ccg/normal_form.qvr.md) | Implements the Eisner normal form and the Hockenmaier and Bisk extensions as chart signatures, which remove derivations that differ only in bracketing. |
| [`ccg.bounded_normal_form`](src/ccg/bounded_normal_form.qvr.md) | Compares two chart normal forms for composition bounded at degree two, which differ on whether a degree-two composition may feed another. |
| [`ccg.modal`](src/ccg/modal.qvr.md) | Provides the four slash modes of Baldridge and Kruijff, with application, composition, substitution, D, and raising relativized to them. |
| [`ccg.permissions`](src/ccg/permissions.qvr.md) | Derives the test on a single pair of slash modes from the rule instances of the modal composition chart, and checks that permissions meet by intersection. |
| [`ccg.rules`](src/ccg/rules.qvr.md) | States D and type raising as partial functions on categories, with the target and arity of a category. |
| [`ccg.proof`](src/ccg/proof.qvr.md) | Reads the result of checking or searching for a certificate of a Boolean CCG chart as a verdict, with the path to the refused step. |
| [`ccg.dependencies`](src/ccg/dependencies.qvr.md) | Reads word-to-word dependencies off the normalized skeleton of a CCG proof. |
| [`ccg.analysis`](src/ccg/analysis.qvr.md) | Reads the dependencies of a proof off its skeleton, and tests whether two proofs differ only in bracketing. |
| [`ccg.multiset`](src/ccg/multiset.qvr.md) | Implements Hoffman's Multiset-CCG for free word order, as chart signatures and as operations computing meaning and information structure. |
| [`ccg.spines`](src/ccg/spines.qvr.md) | Decomposes composition into unary and binary chart steps, so that a grammar can compose at any degree, modal or plain. |
| [`ccg.openccg`](src/ccg/openccg.qvr.md) | Gives O-CCG chart signatures with eight modes and slash activity, for checking derivations against the OpenCCG rules. |

The modules fall into three groups, according to the question they answer about a grammar, as the table below shows.

| Task | Modules |
| --- | --- |
| Deciding which strings a grammar derives, and with what weight | [`ccg`](src/ccg.qvr.md), [`ccg.prediction`](src/ccg/prediction.qvr.md), [`ccg.raising`](src/ccg/raising.qvr.md), [`ccg.spines`](src/ccg/spines.qvr.md), [`ccg.modal`](src/ccg/modal.qvr.md), [`ccg.openccg`](src/ccg/openccg.qvr.md), [`ccg.multiset`](src/ccg/multiset.qvr.md), [`ccg.normal_form`](src/ccg/normal_form.qvr.md), [`ccg.bounded_normal_form`](src/ccg/bounded_normal_form.qvr.md) |
| Assigning a value to each proof that a chart finds | [`ccg.readings`](src/ccg/readings.qvr.md), [`ccg.skeletons`](src/ccg/skeletons.qvr.md), [`ccg.dependencies`](src/ccg/dependencies.qvr.md), and the [derivation examples](src/ccg/examples/derivations.qvr.md#reading-each-accepted-proof), which assign a term to one certificate and compare it with the readings of other proofs |
| Checking or analyzing one derivation, and applying a rule outside a chart | [`ccg.proof`](src/ccg/proof.qvr.md), [`ccg.analysis`](src/ccg/analysis.qvr.md), [`ccg.rules`](src/ccg/rules.qvr.md), [`ccg.permissions`](src/ccg/permissions.qvr.md), [`ccg.semantics`](src/ccg/semantics.qvr.md) |

The root module says [where the other modules take up its rules](src/ccg.qvr.md#the-other-modules).

## Examples

Each example fixes a lexicon or a proof and varies one property of the grammar, and its page opens on the problem it works through and the observation its tests check. The numbers in an example are the outputs of its small lexicon and illustrate the use of the interface.

- [Finding and checking a proof](src/ccg/examples/certificates.qvr.md) finds one proof with a Boolean chart and checks it.
- [The category that each combinator derives](src/ccg/examples/combinators.qvr.md) adds a selecting third word to test the category that each combinator derives in a chart.
- [Minimal pairs for category operations](src/ccg/examples/conformance.qvr.md) finds the single change to a pair of categories that blocks a rule.
- [Composing across four mixed slashes](src/ccg/examples/deeper.qvr.md) composes at a degree beyond the finite schemata.
- [The word that fills each argument](src/ccg/examples/dependencies.qvr.md) reads the dependencies of proofs with raising, coordination and substitution.
- [Minimal pairs of accepted and rejected proofs](src/ccg/examples/derivations.qvr.md) isolates the lexical entry, rule or restriction that an accepted certificate depends on.
- [Inert slashes under crossed composition](src/ccg/examples/directional.qvr.md) tests the conditions under which a slash becomes inert.
- [Adding a lexicon and a local rule](src/ccg/examples/extensions.qvr.md) adds a lexicon, a local rule, and a semiring to a grammar.
- [Substitution with directional slashes](src/ccg/examples/opensubstitution.qvr.md) probes the treatment of directional slash types under substitution.
- [The order of combination under prediction](src/ccg/examples/prediction.qvr.md) tests which pair combines first under predictive composition.
- [Readings and dependencies of every proof](src/ccg/examples/readings.qvr.md) checks whether the proofs of a sentence agree on a reading and its dependencies.
- [Checking argument and information structure](src/ccg/examples/scrambling.qvr.md) checks for a shared interpretation across scrambled orders.
- [A shared lexicon for two Multiset-CCG grammars](src/ccg/examples/word_order.qvr.md) finds the scrambled orders that require composition.

## Checks

Quivers reads the `.qvr.md` files directly, and the examples include the lexical entries they use. Run the commands below from the root of the [workspace repository](https://github.com/quivers-dev/grammars). The first links `ccg` to its sibling packages by path, then locks, builds, and runs every literate test of the package and the Python checks in `checks/`. The second runs one example in place, with the `src` directories of the three packages as module roots.

```sh
qvr ci source --member ccg
qvr test --root packages/grammar/src --root packages/categorial/src --root packages/ccg/src packages/ccg/src/ccg/examples/extensions.qvr.md
```

With a lockfile in this directory, `qvr test --no-cache src` runs the literate tests alone, and `python -m pytest -q checks` runs the host checks alone.

The literate tests compare derivation counts and weights with their expected values to within $10^{-9}$ in 64-bit floating point, and they compare categories, terms and dependencies exactly. The host checks in `checks/test_ccg_formalisms.py` compare the charts with instances enumerated independently in Python: the 32 choices of mode for the binary rules of Baldridge and Kruijff (2003, §4), the eight instances of D in Hoyt and Baldridge (2008, (26) and (27)), the argument spines of the recursive charts, the predictive schemata, the direction and activity tables of the eight-mode rules (512 pairs for composition and 32 for application), and the degree bound and substitution rule of the O-CCG charts. Both kinds of check establish agreement on the enumerated cases only.

## Versions

The manifest identifies version 0.4.0, which requires Quivers 0.100 or later. The Grammars workspace publishes the package, and `qvr add grammars/ccg` resolves a published release through the default index. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is released under the MIT License, copyright Aaron Steven White ([LICENSE](LICENSE)). It contains no separately licensed material.

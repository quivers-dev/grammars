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

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later. Run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.91'
qvr add ccg
```

Quivers resolves `ccg` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

## Writing a grammar

Start with [the example that adds a rule and a lexicon](ccg/examples/extensions.qvr.md).
It inherits rules from [`ccg`](ccg.qvr.md), adds a rule licensing bare nouns
as noun phrases, and uses the same lexicon to count derivations and to find
the highest log weight. It also shows how to restrict type raising to
particular lexical entries.

The package has three layers, which answer different questions about a
grammar.

1. **Chart signatures** determine which strings a grammar derives and with
   what weight. The [main chart](ccg.qvr.md) includes application,
   composition, substitution, the D combinator, and coordination, and
   separate modules give [predictive composition](ccg/prediction.qvr.md)
   and [type raising, binary coordination, and punctuation](ccg/raising.qvr.md).
   Choose [recursive composition](ccg/spines.qvr.md) for longer argument
   spines, the [four-mode calculus](ccg/modal.qvr.md) or the
   [O-CCG rules](ccg/openccg.qvr.md) to restrict which slashes participate
   in a combinator, and [Multiset-CCG](ccg/multiset.qvr.md) to allow a
   functor to select from its outstanding arguments. The
   [normal-form signatures](ccg/normal_form.qvr.md) remove derivations that
   differ only in bracketing, and their
   [bounded variants](ccg/bounded_normal_form.qvr.md) do so for composition
   of fixed degree.
2. **Interpretations of proofs** assign each proof that a chart finds a
   value, computed by a checked operation for each rule instance. The
   [typed readings](ccg/readings.qvr.md) give the lambda term of the
   semantic type of the category, and the [skeletons](ccg/skeletons.qvr.md)
   give the term from which the [dependency relation](ccg/dependencies.qvr.md)
   lists which word fills which argument position of which other word. A
   Boolean chart can also find and check a
   [certificate](ccg/examples/certificates.qvr.md) for a sentence.
3. **Operations on one explicit derivation** check a proof against a
   lexical assignment under a run-time permission function, a normal-form
   policy and a list of type changes. The [proof checker](ccg/proof.qvr.md)
   derives its sign or, through `ccg.proof.interpretation`, reports why the
   proof is rejected, using the [category operations](ccg/rules.qvr.md),
   the [conditions on a binary step](ccg/licensing.qvr.md), the
   [permission test](ccg/permissions.qvr.md) that it reads off the modal
   chart, and the [operations on terms](ccg/semantics.qvr.md). The
   [proof inspector](ccg/proof.qvr.md#inspecting-a-proof) recovers the
   judgment at each step or locates the first rejected inference, and the
   [proof analysis](ccg/analysis.qvr.md) reads the dependencies of the
   proof and tests whether two proofs are spuriously ambiguous.

The [root module](ccg.qvr.md#generative-capacity-and-parsing-complexity)
relates the choice of rules and bounds to the generative capacity of the
resulting grammar, and [REFERENCES.md](REFERENCES.md) lists the literature
the modules draw on.

## Examples

Each example fixes a lexicon or a proof and varies one property of the
grammar.

| Example | Question |
| --- | --- |
| [extensions](ccg/examples/extensions.qvr.md) | How do we add a lexicon, a local rule, and a semiring? |
| [combinators](ccg/examples/combinators.qvr.md) | Which category does each combinator derive in a chart? |
| [conformance](ccg/examples/conformance.qvr.md) | Which single change to a pair of categories blocks a rule? |
| [deeper](ccg/examples/deeper.qvr.md) | How do we compose at a degree beyond the finite schemata? |
| [prediction](ccg/examples/prediction.qvr.md) | Which pair combines first under predictive composition? |
| [readings](ccg/examples/readings.qvr.md) | Do all proofs of a sentence share a reading and its dependencies? |
| [certificates](ccg/examples/certificates.qvr.md) | How does a chart find and check one proof? |
| [derivations](ccg/examples/derivations.qvr.md) | What does an explicit proof establish? |
| [inspection](ccg/examples/inspection.qvr.md) | What is derived at each step, and where does a proof fail? |
| [dependencies](ccg/examples/dependencies.qvr.md) | Which word fills which argument? |
| [directional](ccg/examples/directional.qvr.md) | When does a slash become inert? |
| [opensubstitution](ccg/examples/opensubstitution.qvr.md) | How does substitution treat directional slash types? |
| [word_order](ccg/examples/word_order.qvr.md) | Which scrambled orders require composition? |
| [scrambling](ccg/examples/scrambling.qvr.md) | Do scrambled orders share an interpretation? |

## Run the examples and tests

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

## License

[MIT](LICENSE)

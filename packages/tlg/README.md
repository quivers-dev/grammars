# Type-logical grammar

Which strings does a lexicon derive under one substructural logic and not
under another? A claim that a construction requires a structural rule, such as
association or exchange, is hard to test when the lexicon and the rules of
combination are stated together, since a change to either can change which
strings a grammar derives. [Type-logical grammar](src/tlg.qvr.md) separates the
two. Each word is assigned a formula, and a string is grammatical just in case
a sequent built from those formulas is derivable in a substructural logic, so
that a grammar is the pairing of a lexicon with a logic
([Lambek, 1958](https://doi.org/10.1080/00029890.1958.11989160); [Moortgat, 1997](https://doi.org/10.1016/B978-044481714-3/50005-9)).

`tlg` implements type-logical grammar in [QVR](https://quivers.dev/reference/qvr/).
It provides chart signatures that a grammar extends with its lexicon, a prover
and a checker for explicit sequent proofs, the lambda term that a checked proof
determines, and several calculi for discontinuous dependencies. Since lexical
assignments are kept apart from the logical and structural rules, a client can
hold a lexicon fixed and ask which strings or sequents a change to the calculus
licenses. The categories come from
[`categorial`](https://github.com/quivers-dev/grammars/tree/main/packages/categorial),
which `tlg` shares with the combinatory categorial grammars of
[`ccg`](https://github.com/quivers-dev/grammars/tree/main/packages/ccg). The
package implements the calculi and contains no broad-coverage grammar of any
language: the lexicons in its examples are fragments of a few words.

The residuation laws tie the three connectives of the base logic together, as
the display shows.

$$
A \bullet B \vdash C \quad\iff\quad A \vdash C/B \quad\iff\quad B \vdash A \backslash C,
$$

The calculi differ in the structural rules they add to these laws: none for
$\mathbf{NL}$, association for $\mathbf{L}$, exchange for $\mathbf{NLP}$, and
both for $\mathbf{LP}$. Modes, unary modalities, and structural postulates
refine these choices for individual lexical items, and further calculi handle
discontinuous dependencies.

## Getting started

Use Quivers 0.92 or later with its `layers` extra. To use a checkout, set the `tlg` dependency of the client project to the path of this directory before running `qvr lock`; to use a published release, follow [Add to a QVR project](#add-to-a-qvr-project). A QVR module then begins with `import tlg`, or with an import of one of the modules in the table below. The example to start with is [one lexicon under several calculi](src/tlg/examples/lexicons.qvr.md), which pairs a single lexicon with three charts, and [Choosing a calculus](#choosing-a-calculus) says which module answers which question.

## Interface

The table below links each public module with its role. A client supplies the atoms, the lexicon, the signature its grammar extends, the semiring, and the `depth` of the deduction. A chart returns the weight of each goal item in the chosen semiring, and the functions on explicit proofs return a value or a diagnostic and have no other effect. The rules are checked on finite sets of sequents and strings, by the literate tests and by the host checks described under [Checks](#checks). The package proves no property of a calculus for all sequents, and the results on decidability, complexity, and generative capacity that the [root module](src/tlg.qvr.md) reports are those of the cited papers.

| Module | Role |
| --- | --- |
| [`tlg`](src/tlg.qvr.md) | Weighted forward rules for application, composition, currying, and products, for counting derivations under any semiring. |
| [`tlg.chart`](src/tlg/chart.qvr.md) | Turns sequent proof obligations into chart items, so one lexicon can be paired with whichever calculus a grammar extends. |
| [`tlg.multimodal`](src/tlg/multimodal.qvr.md) | Compiles three patterns of modal structural control into weighted forward rules, so derivations with non-peripheral gaps can be counted. |
| [`tlg.structure`](src/tlg/structure.qvr.md) | Calculi as lists of structural permissions added to NL, structured sequents with modes and brackets, and their validation. |
| [`tlg.postulate`](src/tlg/postulate.qvr.md) | Matches a structural postulate against an antecedent, returning the rewritten structure and the permutation of lexical meanings. |
| [`tlg.rules`](src/tlg/rules.qvr.md) | One enumeration of cut-free rule instances for multimodal Lambek sequents, consulted by both proof search and certificate checking. |
| [`tlg.proof`](src/tlg/proof.qvr.md) | Proof certificates with functions that replay, inspect, and search for them, including search with a per-branch contraction budget. |
| [`tlg.semantics`](src/tlg/semantics.qvr.md) | Computes the lambda term that a checked certificate assigns to its sequent, tracking hypotheses through structural and logical steps. |
| [`tlg.discontinuity`](src/tlg/discontinuity.qvr.md) | Checks labeled natural deductions in the style of Hepple, whose four implications let abstraction leave a medial gap. |
| [`tlg.displacement`](src/tlg/displacement.qvr.md) | Two lexical charts for the displacement calculus: wrapping around a single separator, and recognition of a permutation closure. |
| [`tlg.hypersequent`](src/tlg/hypersequent.qvr.md) | Checks sequent proofs in the displacement calculus D at any sort, with each wrap indexed by the separator it fills. |
| [`tlg.grishin`](src/tlg/grishin.qvr.md) | States the Lambek–Grishin calculus as a chart, with residuation, coresiduation, and the four interaction rules relating them. |
| [`tlg.first_order`](src/tlg/first_order.qvr.md) | Translates Lambek categories into position formulas and re-exports the proof checker of `linear_logic.first_order` for their proofs. |
| [`tlg.count`](src/tlg/count.qvr.md) | Atom polarities and counts, category order, and a balance verdict that refutes an unbalanced sequent before proof search begins. |

### Add to a QVR project

Install Quivers with the `layers` extra under Python 3.14 or later, and run
`qvr add` from the directory containing the `qvr.toml` of the client project,
as the commands below do.

```sh
python -m pip install 'quivers[layers]>=0.87'
qvr add tlg
```

`qvr add` resolves `tlg` through the default atproto index of Quivers, and so
it installs the newest published release, which may precede the version in a
checkout. The [package guide](https://quivers.dev/reference/qvr/packages/)
describes version constraints and lockfiles.

### Choosing a calculus

The modules fall into four groups, according to the question being asked, as
the table below shows.

| Question | Modules |
|---|---|
| Does a lexicon derive a string under a given logic? | [`tlg`](src/tlg.qvr.md), [`tlg.chart`](src/tlg/chart.qvr.md), [`tlg.multimodal`](src/tlg/multimodal.qvr.md) |
| Is a sequent derivable, and is a given proof correct? | [`tlg.structure`](src/tlg/structure.qvr.md), [`tlg.postulate`](src/tlg/postulate.qvr.md), [`tlg.rules`](src/tlg/rules.qvr.md), [`tlg.proof`](src/tlg/proof.qvr.md), [`tlg.count`](src/tlg/count.qvr.md) |
| What does a proof mean? | [`tlg.semantics`](src/tlg/semantics.qvr.md) |
| How is a discontinuous dependency derived? | [`tlg.discontinuity`](src/tlg/discontinuity.qvr.md), [`tlg.displacement`](src/tlg/displacement.qvr.md), [`tlg.hypersequent`](src/tlg/hypersequent.qvr.md), [`tlg.grishin`](src/tlg/grishin.qvr.md), [`tlg.first_order`](src/tlg/first_order.qvr.md) |

Start with [one lexicon under several calculi](src/tlg/examples/lexicons.qvr.md).
This example extends different signatures from [`tlg.chart`](src/tlg/chart.qvr.md)
with the same lexical assignments, then varies association and exchange. Each
grammar names the category it seeks with a `goal_category` fact, such as
`rule requested_goal : |- goal_category(S)`. The sequent and
[Lambek–Grishin](src/tlg/grishin.qvr.md) charts use Boolean weights, since
reversible structural steps can give several paths to the same sequent.

To count or score derivations, use the
[application fragments](src/tlg.qvr.md#application-and-composition) or
[`tlg.multimodal`](src/tlg/multimodal.qvr.md), whose forward rules each count as
one weighted step. The
[proof checker](src/tlg/proof.qvr.md) also accepts
[structural postulates](src/tlg/postulate.qvr.md) over explicitly represented
antecedents, and the [semantic interpretation](src/tlg/semantics.qvr.md) reads a
lambda term off a checked proof.

To inspect a certificate, call
[`inspect`](src/tlg/proof.qvr.md#inspecting-a-proof) with its calculus and root
sequent. A valid certificate yields an ordered derivation tree that retains
the sequent and inference at each node. If an inference fails, `inspect` reports
the sequent, reason, and path to the first rejected step. The [worked
inspection](src/tlg/examples/inspection.qvr.md) also shows how to assign word
positions when a separate analysis identifies the lexical occurrences.

To learn whether a sequent can be refuted before searching for a proof, call
[`balance`](src/tlg/count.qvr.md#the-verdict). In a derivable sequent of a
resource-sensitive calculus, each atom has the same count on both sides, where
the count of $p$ in a formula is the number of its positive occurrences minus
the number of its negative ones. The display gives the count of each binary
connective.

$$
\sharp_p(A/B) = \sharp_p(B \backslash A) = \sharp_p(A) - \sharp_p(B), \qquad \sharp_p(A \bullet B) = \sharp_p(A) + \sharp_p(B).
$$

An unbalanced sequent is refuted without search, with the atom and the two
counts as the diagnosis. A balanced sequent may still be underivable, and the
verdict is `Inapplicable` in a calculus with weakening, contraction, or
expansion and for a sequent with an additive formula. The
[worked comparison](src/tlg/examples/count.qvr.md) applies the count to relative
clauses with and without a gap.

For discontinuous expressions, the package includes a
[labeled calculus](src/tlg/discontinuity.qvr.md), a
[bounded displacement chart](src/tlg/displacement.qvr.md), and a
[checker for explicit displacement proofs](src/tlg/hypersequent.qvr.md). The
[first-order module](src/tlg/first_order.qvr.md) checks natural deductions in which
predicates can take string endpoints as arguments. The
[labeled calculus](src/tlg/discontinuity.qvr.md), the displacement checker, and the
first-order checker do not search: each takes an explicit proof and returns its
conclusion or rejects it.

### Run the examples and tests

Quivers reads the `.qvr.md` files directly, and the examples include the
lexical entries they use. From the root of the
[workspace repository](https://github.com/quivers-dev/grammars), the first
command below links `tlg` to its sibling packages by path, then locks, builds,
and runs every literate test of the package and the Python checks in
`checks/`. The second is meant to run one example in place, with the package
directories as module roots.

```sh
qvr ci source --member tlg
qvr test --root packages/grammar --root packages/categorial --root packages/tlg packages/tlg/tlg/examples/lexicons.qvr.md
```

### References

The two works cited in this file are listed below. Each module lists the works
it cites, and the root module
[collects the literature](src/tlg.qvr.md#package-references) that the package
draws on.

- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154–170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
- Moortgat, M. (1997). Categorial type logics. In J. van Benthem & A. ter Meulen (Eds.), *Handbook of logic and language* (pp. 93–177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)

### License

The package is released under the [MIT License](LICENSE).

## Examples

Each example fixes a lexicon, a sequent, or a proof and varies one property of the calculus. The numbers in an example are the outputs of its small lexicon and illustrate the use of the interface.

- [Sequent and interpretation tests](src/tlg/examples/conformance.qvr.md) contrasts sequents that differ in one premise, order, modality, or structural permission, and checks certificates, lambda terms, and displacement proofs.
- [Screening sequents by count](src/tlg/examples/count.qvr.md) compares screened and exhaustive search, and separates count failures, order failures, and sequents to which counting does not apply.
- [Checking a first-order analysis](src/tlg/examples/first_order.qvr.md) tests linearity and the quantifier side conditions separately, then checks a Dutch verb cluster and a sentence derived from a lexicon.
- [Testing Lambek–Grishin interaction](src/tlg/examples/grishin.qvr.md) compares two grammars that share a lexicon, with and without the interaction rules, on sequents that mix product and coproduct.
- [Inspecting a proof and its premises](src/tlg/examples/inspection.qvr.md) reads premise order, hypothetical arguments, rejected inferences, and word alignment off the tree that inspecting a certificate returns.
- [One lexicon under several calculi](src/tlg/examples/lexicons.qvr.md) holds one lexicon fixed across the NL, L, and LP charts to isolate association and exchange, then counts derivations.
- [Lexical tests for discontinuity](src/tlg/examples/wrapping.qvr.md) gives displacement grammars for three equal blocks and for MIX, and a split lexical entry that serves as functor or as argument.

## Checks

Run `qvr ci source --member tlg` at the root of the workspace to stage the dependencies and check this package. With a lockfile in this directory, `qvr test --no-cache src` runs the literate tests alone, and `python -m pytest -q checks` runs the host checks alone.

The literate tests compare verdicts, certificates, terms, and derivation counts with their expected values on the sequents and strings they name. The host checks compare the package with tables enumerated independently in Python. `checks/test_tlg_formalisms.py` requires both the prover and the charts to derive exactly the expected orders and bracketings of a product of three atoms under NL, NLP, L, and LP. `checks/test_tlg_count.py` requires the balance verdict to agree with an independent count, and with exhaustive search where search is feasible, on the sequents with one or two hypotheses that it enumerates over two atoms in NL, L, and LP. Both kinds of check establish agreement on the enumerated cases only.

## Versions

The manifest identifies version 0.4.0, which requires Quivers 0.92 or later. The Grammars workspace publishes the package, and `qvr add tlg` resolves a published release through the default index. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is released under the MIT License, copyright Aaron Steven White ([LICENSE](LICENSE)).

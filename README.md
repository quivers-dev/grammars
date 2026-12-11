# Type-logical grammar

Which strings can we derive by changing the calculus while holding the lexicon
fixed? To compare [one lexicon under several
calculi](tlg/examples/lexicons.qvr.md), we extend a number of deduction
signatures with the same lexical entries, then add a structural rule to one of
the grammars. We also consider how many proofs a sentence has in a weighted
fragment.

## Which logic does a grammar inherit?

The table pairs each family of rules with a lexical or structural change
that affects which strings or sequents the grammar admits.

| Signature or module | Rule inventory and source | Executable contrast |
| --- | --- | --- |
| [`tlg.chart`](tlg/chart.qvr.md) | Nonassociative Lambek calculus (NL), associative Lambek calculus (L), and their permutative counterparts NLP and LP. [Lambek 1958, §§6, 8](https://www.cs.cmu.edu/~fp/courses/15836-f23/misc/Lambek58.pdf) and [Hepple 1995, §§2, 5](https://aclanthology.org/E95-1018/) | [Lifting, composition, exchange and a one-way mode link](tlg/examples/lexicons.qvr.md) |
| `Brackets`, `EmptyAntecedents`, `Unit` and `Additives` in the same chart | Unary adjoints, empty subproofs, the multiplicative unit, meet and join. [Kuznetsov 2017, §2](https://arxiv.org/abs/1711.06361) and [Kuznetsov and Okhotin 2017, §5, Fig. 6](https://aclanthology.org/W17-3414/) | [A mismatched box, an empty argument and a failing disjunct](tlg/examples/lexicons.qvr.md) |
| [`tlg.grishin`](tlg/grishin.qvr.md) | Residuation, coresiduation, monotonicity and four directed interactions in Lambek–Grishin calculus. [Kokke 2017, §2](https://arxiv.org/abs/1709.00728) | [Holding the lexicon fixed while removing interaction](tlg/examples/grishin.qvr.md) |
| [`tlg.displacement`](tlg/displacement.qvr.md) | Application with at most one separator, split entries, closure with the unit and the permutation construction for the T fragment. [Morrill and Valentín 2010, §§4–5, Theorem 7 and Appendix B](https://aclanthology.org/W10-4406/) | [A medial gap, equal blocks and a permutation of three blocks](tlg/examples/wrapping.qvr.md) |
| [`tlg`](tlg.qvr.md) and [`tlg.multimodal`](tlg/multimodal.qvr.md) | The weighted fragments retain the bundled grammar’s name `NonAssociative` for application alone (AB). For hypothetical reasoning, extend `tlg.chart.NL`. | [Two proofs of one sentence](tlg/examples/lexicons.qvr.md) and [the postulate needed for crossed composition](tlg/examples/conformance.qvr.md) |

In choosing a semiring for the sequent and Lambek–Grishin charts, consider
what happens when a sequence of reversible steps takes us back to the sequent
we set out to prove. Since the number of paths through the chart may then
differ from the number of distinct proofs, use Boolean weights for these
charts. A proof whose terms exceed the specified depth may still go undetected.

## Which proof licenses a reading?

Given an antecedent tree and a [calculus](tlg/structure.qvr.md), we can ask
either whether a proof exists or whether a particular proof is licit, using
[`prove` or `check`](tlg/proof.qvr.md), respectively. The
[rules](tlg/rules.qvr.md) operate on the binary and unary structures in [Jäger
(2002, §§2, 4)](https://aclanthology.org/W02-2221/). Since a [structural
postulate](tlg/postulate.qvr.md) may permute entire subtrees, the
[interpretation](tlg/semantics.qvr.md) uses the match that licensed the
permutation to determine the order of the corresponding lexical meanings.

The [proof tests](tlg/examples/conformance.qvr.md) use the [shared category
notation](https://quivers.dev/packages/?package=at%3A%2F%2Fdid%3Aplc%3Af5ikyd5ukm7tugfwrqb5mbpq%2Fdev.quivers.package.package%2Fcategorial&version=0.1.0&module=categorial.notation)
to distinguish a sequent that falls outside the chosen calculus from one for
which the prover has exhausted either the possible derivations or the number of
contractions it is permitted to consider.

A proof of a discontinuous analysis can specify how the parts of an expression
surround another expression in either of two ways. [The labeled
calculus](tlg/discontinuity.qvr.md) uses the four implications and product of
[Hepple (1994, pp. 1236–1238)](https://aclanthology.org/C94-2201/). [The
displacement calculus](tlg/hypersequent.qvr.md) makes the sort and the index of
the separator explicit, allowing us to check proofs at arbitrary sorts, including
proofs that use either unit or contextual cut ([Morrill and Valentín 2010, §2,
Fig. 1](https://aclanthology.org/W10-4406/)).

In first-order multiplicative intuitionistic linear logic (MILL1), we can specify
where the parts of an expression occur by making their endpoints arguments of a
predicate. [`tlg.first_order`](tlg/first_order.qvr.md) checks natural deductions
and translates ordinary Lambek categories into formulas over those endpoints
([Moot 2013, Tables 2 and 5](https://arxiv.org/abs/1305.6238)). The [worked
proofs](tlg/examples/first_order.qvr.md) illustrate the restrictions on the scope
of a witness and reconstruct the analysis of the Dutch verb cluster in §3.3 and
Appendix C.

Use `check_sentence` when the lexicon assigns a sequence of categories and
`check` when it assigns first-order formulas. In either case, the analysis must
specify the proof and the witnesses it uses. A grammar that also uses
displacement connectives must specify their translation.

## Scope and verification

The tests isolate the contribution of particular rules to a derivation.
Establishing completeness for an arbitrary combination of structural postulates
would require a separate argument.

The checkers take explicit displacement proofs at arbitrary sorts and leave the
recovery of word order by normalization of hybrid proof terms to the grammar
author. Unrestricted exponentials, proof nets, and the continuation translation
for Lambek–Grishin proofs fall outside the scope of the package.

For each of four calculi, the [independent product
tests](checks/test_tlg_formalisms.py) compare the predictions of
proof search and the native charts with those obtained by considering both
bracketings of three leaves in all six orders.

To run these tests from the package directory, use Python 3.14 or later with
the `layers` extra to resolve `categorial` and `grammar` on atproto. Once
`qvr fetch` has retrieved the dependencies, both the worked examples and the
independent tests run offline.

```sh
python -m pip install 'quivers[layers]>=0.87' pytest
qvr lock
qvr fetch
qvr build --offline
qvr test .
python -m pytest -q checks/test_tlg_formalisms.py
```

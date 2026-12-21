---
title: "Grammar"
description: "Declares the span item and goal category that grammar formalisms share, and quotes signature atoms so computations can inspect categories."
---

Which parts of a grammar can be stated before choosing a formalism? Grammar
formalisms differ in what they take a category to be and in which rules
combine categories, but they tend to agree on a small set of representations:
a constituent occupies part of the input, it bears features that other
constituents must match, it pairs a category with a meaning, and it has a
derivation. The `grammar` package defines these shared representations for
grammars written in QVR, so that a categorial grammar and a minimalist
grammar, for instance, can state their rules over the same chart items.

This module defines (i) the signatures for chart items that span a single
interval of the input and for goal categories; and (ii) the quotation of a
signature's atoms as values, which lets a computation inspect the category
that a deduction assigns. The remaining modules of the package are introduced
in [the last section](#the-rest-of-the-package).

## Chart items

Two grammars might agree that *the dog* is a noun phrase occupying the first
two positions of *the dog barks* but differ in what else follows about it. For
instance, a grammar that distinguishes singular from plural noun phrases might
require that *the dog* combine only with a predicate that admits a singular
subject. What the two grammars share is the form of the claim.

I follow Shieber, Schabes, and Pereira, ["Principles and implementation of
deductive parsing"](https://doi.org/10.1016/0743-1066%2895%2900035-I) (1995),
in treating parsing as deduction. For an input $w = w_1 \cdots w_n$, an *item*
is a formula

$$
[i, j, X] \qquad 0 \le i \le j \le n
$$

which asserts that the substring $w_{i+1} \cdots w_j$ is a constituent of
category $X$. The endpoints $i$ and $j$ are positions between words, so the
item covers the half-open interval $[i, j)$ of word indices counted from zero,
and adjacent constituents share an endpoint. A grammar contributes axioms,
which are typically the items licensed by its lexicon, and inference rules of
the form

$$
\frac{A_1 \quad \cdots \quad A_k}{B}
$$

which license the item $B$ whenever the items $A_1, \ldots, A_k$ have been
derived. The input is grammatical just in case the *goal item* $[0, n, S]$ is
derivable.

In QVR, the item $[i, j, X]$ is written `span(I, J, X)`. The signature `Chart`
declares only this item constructor and the sentence category `S`. It states
no rules and fixes no other categories, and it does not itself enforce $0 \le
i \le j \le n$, which holds of the items that a lexicon and well-formed rules
derive. A grammar that
[extends](https://quivers.dev/reference/qvr/composable-deductions/) `Chart`
determines how much information its category `X` encodes and which rules
derive one span from others. The signature `Goals` adds the atom
`goal_category`, with which a deduction can state the category it seeks as a
fact, such as `rule requested_goal : |- goal_category(S)`.

```qvr
import std.semiring

export deduction signature Chart
    atoms S, span

export deduction signature Goals
    extends Chart
    atoms goal_category
```

When a deduction is interpreted in a
[semiring](https://quivers.dev/reference/qvr/semirings/), each item receives
a weight: the sum over its derivations of the product of the weights of the
axioms and rules used. The choice of items is thus independent of whether a
grammar recognizes, counts, or scores its derivations. The [interleaving
example](grammar/examples/interleaving.qvr.md) counts derivations of the goal
item in a grammar that extends [the two-interval
signature](grammar/yield.qvr.md), which adds a second kind of item for
discontinuous constituents.

## Quoting a category

A computation over the category that a deduction assigns to an expression
first needs an interpretation of that category as a value. The atom `NP`
might, for instance, be interpreted as the value `Atom("NP")` of some type of
categories. This interpretation is a *quotation* in the usual sense of
metaprogramming, written $\ulcorner \cdot \urcorner$ here, so that $\ulcorner
\mathtt{NP} \urcorner = \mathtt{Atom}(\texttt{"NP"})$.

A quotation is specified one atom at a time. The [meta-level
definition](https://quivers.dev/reference/qvr/meta-and-deriving/) `quote_atom`
builds a single clause of it, associating the qualified name `constructor` of
an atom with the call that applies the constructor named by `image` to the
string `label`. It has no effects and cannot fail. Since it receives all
three arguments as strings, it does not check that `image` and `constructor`
name declarations in scope.

```qvr
#! Quote `constructor` by applying `image` to the string `label`.
export meta define quote_atom(image : String, constructor : String, label : String) : MorphClause !{} =
    return MorphClause(constructor, ValueCall(image, SeqCons(ValueString(label), SeqNil)))
```

## Keeping the owner of an atom fixed

A declaration of `NP` in one grammar is independent of a declaration of `NP`
in another. An atom's name is thus qualified by the name of the signature that
declares it: for an owner $\sigma$ and a label $a$, the quoted atom is
$\sigma.a$, and its image depends on $a$ alone.

$$
\ulcorner \sigma.a \urcorner = \mathit{image}(a)
$$

`quote_atoms` quotes several atoms from the same signature by holding
$\sigma$ fixed and varying the labels, and it returns one clause per label in
the order given. This keeps two grammars' quotations apart even when their
labels coincide, at the cost of requiring each grammar to list the atoms it
wants quoted.

```qvr
#! For instance, `quote_atoms("Atom", "English", SeqCons("NP", SeqCons("N",
#! SeqNil)))` quotes `English.NP` and `English.N` as `Atom("NP")` and
#! `Atom("N")`, respectively.
export meta define quote_atoms(image : String, owner : String, labels : Seq[String]) : Seq[MorphClause] !{} =
    case labels
        SeqNil =>
            return SeqNil
        SeqCons(label, rest) =>
            let clause <- quote_atom(image, owner + "." + label, label)
            let more <- quote_atoms(image, owner, rest)
            return SeqCons(clause, more)
```

```qvr
family Quoted : Type deriving (Eq, Show)
    constructor Atom : String -> Quoted

meta define fragment_quote : Morph !{} =
    let s <- quote_atom("Atom", "Chart.S", "S")
    let span = MorphClause("Chart.span", ValueVar("arg2"))
    let categories <- quote_atoms("Atom", "English", SeqCons("NP", SeqCons("N", SeqNil)))
    let words <- quote_atoms("Atom", "Fragment", SeqCons("kim", SeqCons("dog", SeqNil)))
    return Morph(SeqCons(s, SeqCons(span, seq_append[MorphClause](categories, words))))

deduction signature English
    extends Chart
    atoms NP, N

object Word : FinSet 2

deduction Fragment[W = std.semiring.Counting] : Word -> Word [start=S, depth=2] deriving (Quote[Quoted via fragment_quote])
    extends English
    atoms kim, dog
    lexicon
        "Kim" : NP = kim
        "dog" : N = dog

test "quotation keeps the label and fixes the owner" =
    expect Fragment.Item.quote(x=Fragment.NP) == Atom("NP")
    expect Fragment.Item.quote(x=Fragment.N) == Atom("N")
    expect Fragment.Item.quote(x=Fragment.S) == Atom("S")
    expect Fragment.Item.quote(x=Fragment.span(0, 1, Fragment.NP)) == Atom("NP")
    expect Fragment.Item.quote(x=Fragment.kim) == Atom("kim")
    expect not (Fragment.Item.quote(x=Fragment.N) == Atom("NP"))
```

This module contains no test of the two meta-level definitions. The
`categorial` package calls both to quote the atoms of a signature as
categories.

## The rest of the package

The other modules fall into five groups.

1. Items. [`grammar.yield`](grammar/yield.qvr.md) extends `Chart` to
   constituents that occupy two intervals, as in the [interleaving
   example](grammar/examples/interleaving.qvr.md).
2. Features. [`grammar.features`](grammar/features.qvr.md) unifies flat
   bundles of atomic values, written in the [attribute
   notation](grammar/notation.qvr.md) of `grammar.notation` and applied to
   [agreement](grammar/examples/attributes.qvr.md).
   [`grammar.structures`](grammar/structures.qvr.md) solves and unifies
   feature structures with shared values over the [sort
   hierarchies](grammar/sorts.qvr.md) of `grammar.sorts`.
   [`grammar.comparison`](grammar/comparison.qvr.md) decides subsumption and
   computes generalizations,
   [`grammar.appropriateness`](grammar/appropriateness.qvr.md) checks which
   attributes a sort licenses, and [`grammar.paths`](grammar/paths.qvr.md)
   evaluates regular path expressions. The [structure sharing
   examples](grammar/examples/conformance.qvr.md) exercise all five.
3. Signs. [`grammar.sign`](grammar/sign.qvr.md) pairs a category with a
   lambda term.
4. Derivations. [`grammar.derivation`](grammar/derivation.qvr.md)
   represents derivation trees and [aligns their
   leaves](grammar/examples/derivation.qvr.md) with an input, and
   [`grammar.address`](grammar/address.qvr.md) names their nodes and relates
   them by dominance, precedence, and
   [c-command](grammar/examples/command.qvr.md).
5. Interpretation.
   [`grammar.interpretation`](grammar/interpretation.qvr.md) gives a type to
   the interpreters that read a meaning off a grammar's evidence and composes
   them in stages.

## References

- Shieber, S. M., Schabes, Y., & Pereira, F. C. N. (1995). Principles and implementation of deductive parsing. *The Journal of Logic Programming*, 24(1–2), 3–36. [doi:10.1016/0743-1066(95)00035-I](https://doi.org/10.1016/0743-1066%2895%2900035-I)

## Package references

The works cited in the `grammar` package, each followed by the modules and
examples that cite it.

- Barker, C., & Pullum, G. K. (1990). A theory of command relations. *Linguistics and Philosophy*, 13(1), 1–34. [doi:10.1007/BF00630515](https://doi.org/10.1007/BF00630515)
  Cited in [`grammar.address`](grammar/address.qvr.md), [`grammar.examples.command`](grammar/examples/command.qvr.md).
- Carpenter, B. (1992). *The logic of typed feature structures*. Cambridge University Press. [doi:10.1017/CBO9780511530098](https://doi.org/10.1017/CBO9780511530098)
  Cited in [`grammar.appropriateness`](grammar/appropriateness.qvr.md), [`grammar.comparison`](grammar/comparison.qvr.md), [`grammar.sorts`](grammar/sorts.qvr.md), [`grammar.structures`](grammar/structures.qvr.md).
- Gorn, S. (1967). Explicit definitions and linguistic dominoes. In J. F. Hart & S. Takasu (Eds.), *Systems and computer science* (pp. 77–115). University of Toronto Press. [doi:10.3138/9781487592769-008](https://doi.org/10.3138/9781487592769-008)
  Cited in [`grammar.address`](grammar/address.qvr.md).
- Kaplan, R. M., & Maxwell, J. T., III. (1988). An algorithm for functional uncertainty. *Proceedings of the 12th International Conference on Computational Linguistics*, 1, 297–302. [doi:10.3115/991635.991695](https://doi.org/10.3115/991635.991695)
  Cited in [`grammar.paths`](grammar/paths.qvr.md).
- Kasper, R. T., & Rounds, W. C. (1986). A logical semantics for feature structures. *Proceedings of the 24th Annual Meeting of the Association for Computational Linguistics*, 257–266. [doi:10.3115/981131.981166](https://doi.org/10.3115/981131.981166)
  Cited in [`grammar.structures`](grammar/structures.qvr.md).
- Kay, M. (1979). Functional grammar. *Annual Meeting of the Berkeley Linguistics Society*, 5, 142–158. [doi:10.3765/bls.v5i0.3262](https://doi.org/10.3765/bls.v5i0.3262)
  Cited in [`grammar.features`](grammar/features.qvr.md).
- Seki, H., Matsumura, T., Fujii, M., & Kasami, T. (1991). On multiple context-free grammars. *Theoretical Computer Science*, 88(2), 191–229. [doi:10.1016/0304-3975(91)90374-B](https://doi.org/10.1016/0304-3975%2891%2990374-B)
  Cited in [`grammar.yield`](grammar/yield.qvr.md).
- Shieber, S. M., Schabes, Y., & Pereira, F. C. N. (1995). Principles and implementation of deductive parsing. *The Journal of Logic Programming*, 24(1–2), 3–36. [doi:10.1016/0743-1066(95)00035-I](https://doi.org/10.1016/0743-1066%2895%2900035-I)
  Cited in [`grammar`](grammar.qvr.md).
- van Cranenburgh, A. (2012). Efficient parsing with linear context-free rewriting systems. *Proceedings of the 13th Conference of the European Chapter of the Association for Computational Linguistics*, 460–470. [aclanthology.org/E12-1047](https://aclanthology.org/E12-1047/)
  Cited in [`grammar.yield`](grammar/yield.qvr.md).
- Vijay-Shanker, K., Weir, D. J., & Joshi, A. K. (1987). Characterizing structural descriptions produced by various grammatical formalisms. *Proceedings of the 25th Annual Meeting of the Association for Computational Linguistics*, 104–111. [doi:10.3115/981175.981190](https://doi.org/10.3115/981175.981190)
  Cited in [`grammar.yield`](grammar/yield.qvr.md).
- Wintner, S., & Francez, N. (1995). Parsing with typed feature structures. *Proceedings of the Fourth International Workshop on Parsing Technologies*, 273–287. [aclanthology.org/1995.iwpt-1.33](https://aclanthology.org/1995.iwpt-1.33/)
  Cited in [`grammar.structures`](grammar/structures.qvr.md), [`grammar.examples.conformance`](grammar/examples/conformance.qvr.md).
- Yasukawa, H. (1984). LFG system in Prolog. *Proceedings of the 10th International Conference on Computational Linguistics and 22nd Annual Meeting of the Association for Computational Linguistics*, 358–361. [doi:10.3115/980491.980565](https://doi.org/10.3115/980491.980565)
  Cited in [`grammar.examples.conformance`](grammar/examples/conformance.qvr.md).

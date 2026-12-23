---
title: "Combinatory categorial grammar"
description: "Offers the combinatory rules of CCG as chart signatures that a grammar selects and bounds independently of its lexicon."
---

The strings that a lexicon derives depend on which rules a grammar admits, for instance crossed composition but not substitution, or composition only up to degree two. A [combinatory categorial grammar](https://ncatlab.org/nlab/show/combinatory+categorial+grammar) (CCG) assigns each word one or more *categories*, which state what the word combines with and on which side, and a small inventory of *combinatory rules* determines how adjacent categories combine ([Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001); [Steedman & Baldridge, 2011](https://doi.org/10.1002/9781444395037.ch5)). Two analyses of the same construction may thus share a lexicon and differ only in which rules they admit, to what degree, and under what restrictions.

This module provides the binary rules as [deduction signatures](https://quivers.dev/reference/qvr/composable-deductions/) that a grammar selects and bounds independently of its lexicon. It defines crossed composition, substitution, the D combinator, and coordination over the plain slashes of [`categorial`](https://github.com/quivers-dev/grammars/blob/main/packages/categorial/src/categorial.qvr.md), from which it re-exports application and harmonic composition. [Predictive composition](ccg/prediction.qvr.md) and [type raising, binary coordination, and punctuation](ccg/raising.qvr.md) have modules of their own.

The first section fixes the notation for categories and rules, and the next four give the families of signatures in turn. The final section relates the choices a grammar makes among them to what is known about the generative capacity and parsing complexity of CCG. To write a grammar with a lexicon of its own, begin with the [worked extension](ccg/examples/extensions.qvr.md).

## Categories and rules

The categories over a set of atoms $A$ are given by

$$X ::= A \mid X/Y \mid X\backslash Y,$$

where $X/Y$ is a functor that yields an $X$ when it finds a $Y$ to its right, and $X\backslash Y$ is one that yields an $X$ when it finds a $Y$ to its left. In both cases the result precedes the argument, as in Steedman (2000), so the transitive verb *likes* has the category $(S\backslash NP)/NP$. A signature writes these as `Fwd(X, Y)` and `Bwd(X, Y)`, and $X|Y$ stands for either when the direction of the slash is immaterial.

A combinatory rule relates the categories of two adjacent constituents to the category of their concatenation. As a rule of a deductive parser in the sense of [Shieber, Schabes, and Pereira (1995)](https://doi.org/10.1016/0743-1066(95)00035-I), it derives an item $[i, j, X]$, which states that the words from position $i$ up to position $j$ form a constituent of category $X$, from items over $[i, k]$ and $[k, j]$. A signature writes the item as `span(I, J, X)`. The two rules of application, which this module inherits from `categorial`, are the base case:

$$\frac{X/Y \qquad Y}{X}\ {>} \qquad\qquad \frac{Y \qquad X\backslash Y}{X}\ {<}$$

In each binary rule, the *primary* premise is the functor whose outermost argument is consumed, and the other premise is the *secondary* premise. A grammar restricted to application is an AB grammar ([Bar-Hillel, 1953](https://doi.org/10.2307/410452)) and generates a context-free language. The remaining rules extend this base with the combinators $\mathbf{B}$, $\mathbf{T}$, and $\mathbf{S}$ of [combinatory logic](https://en.wikipedia.org/wiki/Combinatory_logic), whose interpretations as lambda terms the [semantics module](ccg/semantics.qvr.md#the-combinators-as-lambda-terms) gives.

To compare the predictions of two grammars for the same words, declare a signature for the categories they share and write a `lexicon` for that signature. Each grammar then extends the signature with the rules it licenses and selects a [semiring](https://quivers.dev/reference/qvr/semirings/) in which to weight derivations.

Every signature below is a set of rule declarations, and this module contains no tests. The type checker establishes that each rule is well formed over the constructors it mentions. That a signature derives the intended categories, and no others, is checked on particular lexicons by the [combinator tests](ccg/examples/combinators.qvr.md).

## Composition

Composition ($\mathbf{B}$) combines a functor with another functor whose result it seeks, and it passes the arguments of the latter on to the result. In the composition of *degree* $n$, the secondary premise still lacks $n$ arguments:

$$\frac{X/Y \qquad (\cdots(Y|_1 Z_1)\cdots)|_n Z_n}{(\cdots(X|_1 Z_1)\cdots)|_n Z_n}\ {>}\mathbf{B}^n \qquad\qquad \frac{(\cdots(Y|_1 Z_1)\cdots)|_n Z_n \qquad X\backslash Y}{(\cdots(X|_1 Z_1)\cdots)|_n Z_n}\ {<}\mathbf{B}^n$$

Each transferred slash $|_k$ keeps its direction. A composition is *harmonic* if the transferred slashes point the same way as the primary slash and *crossed* if they point the other way. Harmonic composition preserves the order that application alone would allow, as in the derivation of the constituent *Jo likes* in *Jo likes and Mo hates beans*. Crossed composition permutes that order, and it is the source of analyses of [cross-serial dependencies](https://en.wikipedia.org/wiki/Cross-serial_dependencies) in Dutch ([Steedman, 1985](https://doi.org/10.2307/414385)).

`categorial` provides the harmonic rules. `CrossedComposition` adds the crossed rules in which all $n$ transferred slashes share the direction opposite to that of the primary slash. At degree one these are

$$\frac{X/Y \qquad Y\backslash Z}{X\backslash Z}\ {>}\mathbf{B}_\times \qquad\qquad \frac{Y/Z \qquad X\backslash Y}{X/Z}\ {<}\mathbf{B}_\times$$

The fence below defines `CrossedComposition` and `Composition`. `CrossedComposition` extends `categorial.Application` and instantiates each rule at degrees one through three, and a grammar lowers the bound with `extends CrossedComposition[n <= k]`. `Composition` is the union of `categorial.HarmonicComposition`, which has the same default degrees, and `CrossedComposition`. The `export import` re-exports `categorial` under the name `C`, so a client of this module reaches application and harmonic composition through it.

```qvr
# The crossed rules use the same slash categories as harmonic composition in
# categorial.

export import categorial as C

#! In forward crossed composition (B^n×>), X/Y combines with a functor taking
#! its arguments to the left. In backward crossed composition (B^n×<), X\Y
#! combines with one taking its arguments to the right. The default degrees
#! are one through three. Use `extends CrossedComposition[n <= k]` to lower
#! the bound.
export deduction signature CrossedComposition
    extends C.Application
    rule forward_crossed[n : Nat, e : C.Dir] : span(I, K, Fwd(X, Y)), span(K, J, Y |e Z ... n) |- span(I, J, X |e Z ... n)
    rule backward_crossed[n : Nat, e : C.Dir] : span(I, K, Y |e Z ... n), span(K, J, Bwd(X, Y)) |- span(I, J, X |e Z ... n)
    rules forward_crossed[n <= 3, e in {Bwd}] where n > 0, backward_crossed[n <= 3, e in {Fwd}] where n > 0

#! Allow harmonic and crossed composition in the same grammar.
export deduction signature Composition
    extends C.HarmonicComposition, CrossedComposition
```

## Substitution and coordination

In substitution ($\mathbf{S}$), both functors seek an argument of category $Z$ on the same side, and a single occurrence of $Z$ satisfies both requirements:

$$\frac{(X/Y)/Z \qquad Y/Z}{X/Z}\ {>}\mathbf{S} \qquad\qquad \frac{Y\backslash Z \qquad (X\backslash Y)\backslash Z}{X\backslash Z}\ {<}\mathbf{S}$$

[Steedman (1987)](https://doi.org/10.1007/BF00134555) uses substitution to analyze [parasitic gaps](https://en.wikipedia.org/wiki/Parasitic_gap), as in *articles that Jo filed without reading*, where the extracted object is an argument of both *filed* and *reading*. The [chart tests](ccg/examples/combinators.qvr.md#independent-slash-directions) vary the category sought by one of the functors to distinguish this analysis from one in which only the secondary functor takes the argument.

Coordination combines two constituents of the same category around a coordinator and yields a constituent of that category:

$$\frac{X \qquad \mathit{conj} \qquad X}{X}\ \Phi$$

The identity requirement holds of the categories on either side of `Conj`, whatever they are. A constituent that only composition can derive, such as *Jo likes* with category $S/NP$, thus coordinates as freely as a noun phrase does.

The fence below defines `Substitution`, which extends `categorial.Application` with the two harmonic rules, and `Coordination`, which declares the atom `Conj` and the ternary rule. Neither has a parameter to bound. A grammar that prefers the binary analysis of coordination extends [`BinaryCoordination`](ccg/raising.qvr.md#binary-coordination) in place of `Coordination`.

```qvr
export deduction signature Substitution
    extends C.Application
    rule forward_substitution : span(I, K, Fwd(Fwd(X, Y), Z)), span(K, J, Fwd(Y, Z)) |- span(I, J, Fwd(X, Z))
    rule backward_substitution : span(I, K, Bwd(Y, Z)), span(K, J, Bwd(Bwd(X, Y), Z)) |- span(I, J, Bwd(X, Z))

export deduction signature Coordination
    extends C.Categorial
    atoms Conj
    rule coordinate : span(I, K, X), span(K, L, Conj), span(L, J, X) |- span(I, J, X)
```

## Mixed directions

Nothing in the statement of $\mathbf{B}^n$ requires the transferred slashes to agree with one another. Each can point in either direction independently of the others, as in [Eisner (1996, §2, (4))](https://doi.org/10.3115/981863.981874), so that $X/Y$ combines with $(Y/U)\backslash V$ to yield $(X/U)\backslash V$. Of the $2^n$ assignments of directions at degree $n$, the two homogeneous ones are already licensed by `Composition`. The rules of `GeneralizedComposition` thus require at least two of the directions to differ, and so a chart that extends it counts a homogeneous instance once.

The finite schemata stop at degree three. The [recursive chart](ccg/spines.qvr.md) determines the degree as it combines two constituents and admits compositions of any degree that the chart depth permits.

The fence below defines `GeneralizedComposition`, which extends `Composition` with the mixed instances at degrees two and three for both directions of the primary slash. The direction parameters `e`, `f` and `g` range over `categorial.Dir`, and the `where` clauses exclude the assignments in which they all agree.

```qvr
#! Add the mixed cases at degrees two and three to the homogeneous instances
#! inherited from Composition.
export deduction signature GeneralizedComposition
    extends Composition
    rule forward_mixed2[n : Nat, e : C.Dir, f : C.Dir] : span(I, K, Fwd(X, Y)), span(K, J, f(e(Y, U), V)) |- span(I, J, f(e(X, U), V))
    rule backward_mixed2[n : Nat, e : C.Dir, f : C.Dir] : span(I, K, f(e(Y, U), V)), span(K, J, Bwd(X, Y)) |- span(I, J, f(e(X, U), V))
    rules forward_mixed2[n == 2] where e != f, backward_mixed2[n == 2] where e != f
    rule forward_mixed3[n : Nat, e : C.Dir, f : C.Dir, g : C.Dir] : span(I, K, Fwd(X, Y)), span(K, J, g(f(e(Y, U), V), W)) |- span(I, J, g(f(e(X, U), V), W))
    rule backward_mixed3[n : Nat, e : C.Dir, f : C.Dir, g : C.Dir] : span(I, K, g(f(e(Y, U), V), W)), span(K, J, Bwd(X, Y)) |- span(I, J, g(f(e(X, U), V), W))
    rules forward_mixed3[n == 3] where e != f || f != g, backward_mixed3[n == 3] where e != f || f != g

#! The three readings of a spine in `ccg.rules.Spine` as charts at degree
#! two. `SpineSchema` declares composition over two transferred slashes of
#! independent directions, `e` the innermost and `f` the outer, without
#! instantiating it. Each extension admits the assignments that one reading
#! classifies as harmonic or as crossed: `Innermost` inspects `e`,
#! `AnyOpposite` calls a step crossed if either slash opposes the primary,
#! and `Uniform` admits only `e == f`. A grammar that admits both kinds under
#! `Innermost` or `AnyOpposite` extends `GeneralizedComposition`, and one
#! that admits both under `Uniform` extends `Composition`.
export deduction signature SpineSchema
    extends C.Application
    rule forward_spine[e : C.Dir, f : C.Dir] : span(I, K, Fwd(X, Y)), span(K, J, f(e(Y, U), V)) |- span(I, J, f(e(X, U), V))
    rule backward_spine[e : C.Dir, f : C.Dir] : span(I, K, f(e(Y, U), V)), span(K, J, Bwd(X, Y)) |- span(I, J, f(e(X, U), V))

export deduction signature InnermostHarmonic
    extends SpineSchema
    rules forward_spine[e in {Fwd}], backward_spine[e in {Bwd}]

export deduction signature InnermostCrossed
    extends SpineSchema
    rules forward_spine[e in {Bwd}], backward_spine[e in {Fwd}]

export deduction signature UniformHarmonic
    extends SpineSchema
    rules forward_spine[e in {Fwd}, f in {Fwd}], backward_spine[e in {Bwd}, f in {Bwd}]

export deduction signature UniformCrossed
    extends SpineSchema
    rules forward_spine[e in {Bwd}, f in {Bwd}], backward_spine[e in {Fwd}, f in {Fwd}]

#! At degree two a step is harmonic under `AnyOpposite` just in case both
#! transferred slashes agree with the primary, which is the harmonic case of
#! `Uniform`.
export deduction signature AnyOppositeHarmonic
    extends UniformHarmonic

export deduction signature AnyOppositeCrossed
    extends SpineSchema
    rules forward_spine[e in {Bwd}], backward_spine[e in {Fwd}]
    rules forward_spine[e in {Fwd}, f in {Bwd}], backward_spine[e in {Bwd}, f in {Fwd}]
```

## Two ways of transmitting an argument

In crossed substitution, the slash taking the shared argument points in the direction opposite to that of the primary's inner slash ([Eisner, 1996, §6, (16)](https://doi.org/10.3115/981863.981874)):

$$\frac{(X/Y)\backslash Z \qquad Y\backslash Z}{X\backslash Z}\ {>}\mathbf{S}_\times \qquad\qquad \frac{Y/Z \qquad (X\backslash Y)/Z}{X/Z}\ {<}\mathbf{S}_\times$$

The backward instance derives *filed without reading* from $VP/NP$ and $(VP\backslash VP)/NP$.

Where $\mathbf{S}$ shares an argument between two functors, the D combinator of [Hoyt and Baldridge (2008)](https://aclanthology.org/P08-1038/) composes the secondary premise with the argument that the primary seeks. The primary premise seeks an argument that is itself a functor $Y|_i Z$, and the secondary premise maps a $W$ to a $Y$. Combining them changes what the primary seeks from $Y|_i Z$ to $W|_i Z$:

$$\frac{X/(Y|_i Z) \qquad Y|_e W}{X|_e(W|_i Z)}\ {>}\mathbf{D} \qquad\qquad \frac{Y|_e W \qquad X\backslash(Y|_i Z)}{X|_e(W|_i Z)}\ {<}\mathbf{D}$$

The secondary slash $|_e$ determines the outer slash of the result, and the embedded slash $|_i$ of the primary is retained. For each direction of the primary functor, independently choosing $i$ and $e$ yields four instances. Hoyt and Baldridge derive the rule within categorial type logic, and the [modal rules](ccg/modal.qvr.md#d-and-type-raising) impose their conditions on which slashes license each instance. The unmarked signature here imposes none.

The fence below defines three signatures, each of which extends `categorial.Application`. `CrossedSubstitution` has the two rules displayed above. `DistributionSchema` declares the two D rules with a parameter `n` for the number of arguments $Z$ that the embedded functor takes, and it instantiates neither, so a signature that extends it chooses the instances. `Distribution` instantiates both at `n == 1` with `i` and `e` free, which gives the eight instances of the display. The [predictive rules](ccg/prediction.qvr.md) instantiate the forward schema under their own bounds.

```qvr
#! In crossed substitution, the shared argument occurs on the side opposite
#! to the one specified by the inner slash.
export deduction signature CrossedSubstitution
    extends C.Application
    rule forward_crossed_substitution : span(I, K, Bwd(Fwd(X, Y), Z)), span(K, J, Bwd(Y, Z)) |- span(I, J, Bwd(X, Z))
    rule backward_crossed_substitution : span(I, K, Fwd(Y, Z)), span(K, J, Fwd(Bwd(X, Y), Z)) |- span(I, J, Fwd(X, Z))

#! In unmarked D, the direction of the secondary slash determines the outer
#! slash of the result, and the embedded slash of the primary determines its
#! inner slash.
export deduction signature DistributionSchema
    extends C.Application
    rule forward_distribution[n : Nat, i : C.Dir, e : C.Dir] : span(I, K, Fwd(X, Y |i Z ... n)), span(K, J, e(Y, W)) |- span(I, J, e(X, W |i Z ... n))
    rule backward_distribution[n : Nat, i : C.Dir, e : C.Dir] : span(I, K, e(Y, W)), span(K, J, Bwd(X, Y |i Z ... n)) |- span(I, J, e(X, W |i Z ... n))

export deduction signature Distribution
    extends DistributionSchema
    rules forward_distribution[n == 1], backward_distribution[n == 1]
```

## Generative capacity and parsing complexity

Which rules a grammar admits, and to what degree, bears on the class of string languages it can generate. With application alone, the languages are context-free, and so the grammar cannot generate the cross-serial dependencies of Swiss German ([Shieber, 1985](https://doi.org/10.1007/BF00630917)). [Vijay-Shanker and Weir (1994)](https://doi.org/10.1007/BF01191624) show that CCG with composition of bounded degree generates exactly the languages of [tree-adjoining grammar](https://en.wikipedia.org/wiki/Tree-adjoining_grammar), [linear indexed grammar](https://en.wikipedia.org/wiki/Indexed_grammar#Linear_indexed_grammars), and [head grammar](https://en.wikipedia.org/wiki/Head_grammar), which places it among the [mildly context-sensitive](https://en.wikipedia.org/wiki/Mildly_context-sensitive_grammar_formalism) formalisms in the sense of [Joshi (1985)](https://doi.org/10.1017/CBO9780511597855.007).

Importantly, the formalism for which this equivalence holds lets each grammar restrict the categories to which a rule applies. [Kuhlmann, Koller, and Satta (2010)](https://aclanthology.org/P10-1055/) show that a grammar which must use its rules without such restrictions generates strictly fewer languages, and [Kuhlmann, Koller, and Satta (2015)](https://doi.org/10.1162/COLI_a_00219) show that versions of the formalism which confine all variation to the lexicon remain strictly weaker in generative capacity than tree-adjoining grammar.

The signatures here thus leave three choices to the grammar: (i) the maximum degree, through a bound such as `Composition[n <= 2]`; (ii) the directions of the transferred slashes; and (iii) restrictions on the premises, through the modes of the [modal rules](ccg/modal.qvr.md) or the permission function of the [proof checker](ccg/licensing.qvr.md#the-four-conditions). The [derivation tests](ccg/examples/derivations.qvr.md#restricting-the-secondary-premise) give a pair of strings over $\lbrace a, b, c \rbrace$ that a restriction on the secondary premise separates. These results are properties of the formalisms in the cited papers. The package proves none of them, and its tests check particular strings under particular grammars.

The same choices bear on the cost of parsing. For a fixed grammar of bounded degree, [Kuhlmann and Satta (2014)](https://doi.org/10.1162/tacl_a_00192) give a parsing algorithm that runs in time $O(n^6)$ in the length $n$ of the input, and [Kuhlmann, Satta, and Jonsson (2018)](https://doi.org/10.1162/coli_a_00324) show that the cost is exponential in the worst case once the size of the grammar is counted as part of the input.

The charts built from these signatures do not attain the polynomial bound. An item stores a complete category, and composition can derive categories with more arguments than any lexical category has, so the number of items over a span is limited by the `depth` of the deduction and not by a polynomial in $n$. A grammar that bounds the degree and the arity of its categories limits that number, though the package establishes no bound for it in terms of $n$.

The remaining modules refine the rules given here. The [category operations](ccg/rules.qvr.md) check a single combination outside a chart, and the [normal-form module](ccg/normal_form.qvr.md) reduces the number of derivations that composition makes available. The [proof checker](ccg/proof.qvr.md) and the [dependency analysis](ccg/dependencies.qvr.md) operate on one derivation at a time. [Multiset-CCG](ccg/multiset.qvr.md) changes how a functor selects its arguments, and the [O-CCG signatures](ccg/openccg.qvr.md) add slash types that prefer a direction.

## References

- Bar-Hillel, Y. (1953). A quasi-arithmetical notation for syntactic description. *Language*, 29(1), 47–58. [doi:10.2307/410452](https://doi.org/10.2307/410452)
- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
- Joshi, A. K. (1985). Tree adjoining grammars: How much context-sensitivity is required to provide reasonable structural descriptions? In D. R. Dowty, L. Karttunen, & A. M. Zwicky (Eds.), *Natural language parsing* (pp. 206–250). Cambridge University Press. [doi:10.1017/CBO9780511597855.007](https://doi.org/10.1017/CBO9780511597855.007)
- Kuhlmann, M., Koller, A., & Satta, G. (2010). The importance of rule restrictions in CCG. *Proceedings of the 48th Annual Meeting of the Association for Computational Linguistics*, 534–543. [aclanthology.org/P10-1055](https://aclanthology.org/P10-1055/)
- Kuhlmann, M., Koller, A., & Satta, G. (2015). Lexicalization and generative power in CCG. *Computational Linguistics*, 41(2), 187–219. [doi:10.1162/COLI_a_00219](https://doi.org/10.1162/COLI_a_00219)
- Kuhlmann, M., & Satta, G. (2014). A new parsing algorithm for combinatory categorial grammar. *Transactions of the Association for Computational Linguistics*, 2, 405–418. [doi:10.1162/tacl_a_00192](https://doi.org/10.1162/tacl_a_00192)
- Kuhlmann, M., Satta, G., & Jonsson, P. (2018). On the complexity of CCG parsing. *Computational Linguistics*, 44(3), 447–482. [doi:10.1162/coli_a_00324](https://doi.org/10.1162/coli_a_00324)
- Shieber, S. M. (1985). Evidence against the context-freeness of natural language. *Linguistics and Philosophy*, 8(3), 333–343. [doi:10.1007/BF00630917](https://doi.org/10.1007/BF00630917)
- Shieber, S. M., Schabes, Y., & Pereira, F. C. N. (1995). Principles and implementation of deductive parsing. *The Journal of Logic Programming*, 24(1–2), 3–36. [doi:10.1016/0743-1066(95)00035-I](https://doi.org/10.1016/0743-1066(95)00035-I)
- Steedman, M. (1985). Dependency and coördination in the grammar of Dutch and English. *Language*, 61(3), 523–568. [doi:10.2307/414385](https://doi.org/10.2307/414385)
- Steedman, M. (1987). Combinatory grammars and parasitic gaps. *Natural Language and Linguistic Theory*, 5(3), 403–439. [doi:10.1007/BF00134555](https://doi.org/10.1007/BF00134555)
- Steedman, M. (2000). *The syntactic process*. MIT Press. [doi:10.7551/mitpress/6591.001.0001](https://doi.org/10.7551/mitpress/6591.001.0001)
- Steedman, M., & Baldridge, J. (2011). Combinatory categorial grammar. In R. D. Borsley & K. Börjars (Eds.), *Non-transformational syntax: Formal and explicit models of grammar* (pp. 181–224). Wiley-Blackwell. [doi:10.1002/9781444395037.ch5](https://doi.org/10.1002/9781444395037.ch5)
- Vijay-Shanker, K., & Weir, D. J. (1994). The equivalence of four extensions of context-free grammars. *Mathematical Systems Theory*, 27(6), 511–546. [doi:10.1007/BF01191624](https://doi.org/10.1007/BF01191624)

## Package references

The list below collects the literature cited in the modules and examples of this package. The modules that cite an entry follow it.

- Baldridge, J., & Kruijff, G.-J. M. (2003). Multi-modal combinatory categorial grammar. *Proceedings of the 10th Conference of the European Chapter of the Association for Computational Linguistics*, 211–218. [doi:10.3115/1067807.1067836](https://doi.org/10.3115/1067807.1067836)
  Cited in [`ccg.modal`](ccg/modal.qvr.md), [`ccg.permissions`](ccg/permissions.qvr.md), [`ccg.examples.conformance`](ccg/examples/conformance.qvr.md).
- Bar-Hillel, Y. (1953). A quasi-arithmetical notation for syntactic description. *Language*, 29(1), 47–58. [doi:10.2307/410452](https://doi.org/10.2307/410452)
  Cited in [`ccg`](ccg.qvr.md).
- Clark, S., Hockenmaier, J., & Steedman, M. (2002). Building deep dependency structures with a wide-coverage CCG parser. *Proceedings of the 40th Annual Meeting of the Association for Computational Linguistics*, 327–334. [doi:10.3115/1073083.1073138](https://doi.org/10.3115/1073083.1073138)
  Cited in [`ccg.dependencies`](ccg/dependencies.qvr.md).
- Dowty, D. (1988). Type raising, functional composition, and non-constituent conjunction. In R. T. Oehrle, E. Bach, & D. Wheeler (Eds.), *Categorial grammars and natural language structures* (pp. 153–197). Springer. [doi:10.1007/978-94-015-6878-4_7](https://doi.org/10.1007/978-94-015-6878-4_7)
  Cited in [`ccg.raising`](ccg/raising.qvr.md).
- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
  Cited in [`ccg`](ccg.qvr.md), [`ccg.analysis`](ccg/analysis.qvr.md), [`ccg.bounded_normal_form`](ccg/bounded_normal_form.qvr.md), [`ccg.normal_form`](ccg/normal_form.qvr.md), [`ccg.readings`](ccg/readings.qvr.md), [`ccg.semantics`](ccg/semantics.qvr.md), [`ccg.spines`](ccg/spines.qvr.md), [`ccg.examples.combinators`](ccg/examples/combinators.qvr.md), [`ccg.examples.extensions`](ccg/examples/extensions.qvr.md).
- Goodman, J. (1999). Semiring parsing. *Computational Linguistics*, 25(4), 573–606. [aclanthology.org/J99-4004](https://aclanthology.org/J99-4004/)
  Cited in [`ccg.examples.extensions`](ccg/examples/extensions.qvr.md).
- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)
  Cited in [`ccg.normal_form`](ccg/normal_form.qvr.md), [`ccg.proof`](ccg/proof.qvr.md), [`ccg.raising`](ccg/raising.qvr.md), [`ccg.examples.combinators`](ccg/examples/combinators.qvr.md), [`ccg.examples.derivations`](ccg/examples/derivations.qvr.md), [`ccg.examples.extensions`](ccg/examples/extensions.qvr.md).
- Hockenmaier, J., & Steedman, M. (2007). CCGbank: A corpus of CCG derivations and dependency structures extracted from the Penn Treebank. *Computational Linguistics*, 33(3), 355–396. [doi:10.1162/coli.2007.33.3.355](https://doi.org/10.1162/coli.2007.33.3.355)
  Cited in [`ccg.dependencies`](ccg/dependencies.qvr.md).
- Hoffman, B. (1995). Integrating "free" word order syntax and information structure. *Seventh Conference of the European Chapter of the Association for Computational Linguistics*, 245–252. [doi:10.3115/976973.977008](https://doi.org/10.3115/976973.977008)
  Cited in [`ccg.multiset`](ccg/multiset.qvr.md), [`ccg.examples.scrambling`](ccg/examples/scrambling.qvr.md), [`ccg.examples.word_order`](ccg/examples/word_order.qvr.md).
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
  Cited in [`ccg`](ccg.qvr.md), [`ccg.modal`](ccg/modal.qvr.md), [`ccg.normal_form`](ccg/normal_form.qvr.md), [`ccg.readings`](ccg/readings.qvr.md), [`ccg.semantics`](ccg/semantics.qvr.md), [`ccg.spines`](ccg/spines.qvr.md), [`ccg.examples.combinators`](ccg/examples/combinators.qvr.md).
- Joshi, A. K. (1985). Tree adjoining grammars: How much context-sensitivity is required to provide reasonable structural descriptions? In D. R. Dowty, L. Karttunen, & A. M. Zwicky (Eds.), *Natural language parsing* (pp. 206–250). Cambridge University Press. [doi:10.1017/CBO9780511597855.007](https://doi.org/10.1017/CBO9780511597855.007)
  Cited in [`ccg`](ccg.qvr.md).
- Kuhlmann, M., & Satta, G. (2014). A new parsing algorithm for combinatory categorial grammar. *Transactions of the Association for Computational Linguistics*, 2, 405–418. [doi:10.1162/tacl_a_00192](https://doi.org/10.1162/tacl_a_00192)
  Cited in [`ccg`](ccg.qvr.md).
- Kuhlmann, M., Koller, A., & Satta, G. (2010). The importance of rule restrictions in CCG. *Proceedings of the 48th Annual Meeting of the Association for Computational Linguistics*, 534–543. [aclanthology.org/P10-1055](https://aclanthology.org/P10-1055/)
  Cited in [`ccg`](ccg.qvr.md), [`ccg.modal`](ccg/modal.qvr.md), [`ccg.rules`](ccg/rules.qvr.md), [`ccg.spines`](ccg/spines.qvr.md), [`ccg.examples.conformance`](ccg/examples/conformance.qvr.md), [`ccg.examples.derivations`](ccg/examples/derivations.qvr.md).
- Kuhlmann, M., Koller, A., & Satta, G. (2015). Lexicalization and generative power in CCG. *Computational Linguistics*, 41(2), 187–219. [doi:10.1162/COLI_a_00219](https://doi.org/10.1162/COLI_a_00219)
  Cited in [`ccg`](ccg.qvr.md), [`ccg.openccg`](ccg/openccg.qvr.md), [`ccg.examples.directional`](ccg/examples/directional.qvr.md).
- Kuhlmann, M., Satta, G., & Jonsson, P. (2018). On the complexity of CCG parsing. *Computational Linguistics*, 44(3), 447–482. [doi:10.1162/coli_a_00324](https://doi.org/10.1162/coli_a_00324)
  Cited in [`ccg`](ccg.qvr.md).
- Partee, B., & Rooth, M. (1983). Generalized conjunction and type ambiguity. In R. Bäuerle, C. Schwarze, & A. von Stechow (Eds.), *Meaning, use, and interpretation of language* (pp. 361–383). De Gruyter. [doi:10.1515/9783110852820.361](https://doi.org/10.1515/9783110852820.361)
  Cited in [`ccg.dependencies`](ccg/dependencies.qvr.md).
- Shieber, S. M. (1985). Evidence against the context-freeness of natural language. *Linguistics and Philosophy*, 8(3), 333–343. [doi:10.1007/BF00630917](https://doi.org/10.1007/BF00630917)
  Cited in [`ccg`](ccg.qvr.md).
- Shieber, S. M., Schabes, Y., & Pereira, F. C. N. (1995). Principles and implementation of deductive parsing. *The Journal of Logic Programming*, 24(1–2), 3–36. [doi:10.1016/0743-1066(95)00035-I](https://doi.org/10.1016/0743-1066(95)00035-I)
  Cited in [`ccg`](ccg.qvr.md).
- Steedman, M., & Baldridge, J. (2011). Combinatory categorial grammar. In R. D. Borsley & K. Börjars (Eds.), *Non-transformational syntax: Formal and explicit models of grammar* (pp. 181–224). Wiley-Blackwell. [doi:10.1002/9781444395037.ch5](https://doi.org/10.1002/9781444395037.ch5)
  Cited in [`ccg`](ccg.qvr.md).
- Steedman, M. (1985). Dependency and coördination in the grammar of Dutch and English. *Language*, 61(3), 523–568. [doi:10.2307/414385](https://doi.org/10.2307/414385)
  Cited in [`ccg`](ccg.qvr.md).
- Steedman, M. (1987). Combinatory grammars and parasitic gaps. *Natural Language and Linguistic Theory*, 5(3), 403–439. [doi:10.1007/BF00134555](https://doi.org/10.1007/BF00134555)
  Cited in [`ccg`](ccg.qvr.md), [`ccg.examples.dependencies`](ccg/examples/dependencies.qvr.md).
- Steedman, M. (2000). *The syntactic process*. MIT Press. [doi:10.7551/mitpress/6591.001.0001](https://doi.org/10.7551/mitpress/6591.001.0001)
  Cited in [`ccg`](ccg.qvr.md), [`ccg.semantics`](ccg/semantics.qvr.md).
- Vijay-Shanker, K., & Weir, D. J. (1994). The equivalence of four extensions of context-free grammars. *Mathematical Systems Theory*, 27(6), 511–546. [doi:10.1007/BF01191624](https://doi.org/10.1007/BF01191624)
  Cited in [`ccg`](ccg.qvr.md), [`ccg.rules`](ccg/rules.qvr.md), [`ccg.examples.derivations`](ccg/examples/derivations.qvr.md).
- Wittenburg, K. (1987). Predictive combinators: A method for efficient processing of combinatory categorial grammars. *25th Annual Meeting of the Association for Computational Linguistics*, 73–80. [doi:10.3115/981175.981186](https://doi.org/10.3115/981175.981186)
  Cited in [`ccg.prediction`](ccg/prediction.qvr.md), [`ccg.examples.prediction`](ccg/examples/prediction.qvr.md).

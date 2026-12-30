---
title: "Type-logical grammar"
description: "Weighted forward rules for application, composition, currying, and products, for counting derivations under any semiring."
---

The strings that a lexicon derives change with the rules that combine its entries. A [type-logical grammar](https://en.wikipedia.org/wiki/Categorial_grammar)
assigns each word a formula and identifies the grammaticality of a string with
the derivability of a sequent: a string $w_1 \dots w_n$ has category $C$ just in
case $A_1, \dots, A_n \vdash C$ is provable for some choice of lexical formulas
$A_i$ for the $w_i$ ([Lambek, 1958](https://doi.org/10.1080/00029890.1958.11989160);
[Moortgat, 1997](https://doi.org/10.1016/B978-044481714-3/50005-9)). A grammar of this kind has two parts that can
be varied independently: (i) the lexicon, which is specific to a language; and
(ii) the logic, which fixes the structural reasoning available to every lexical
item.

The three sequents in (1) distinguish the calculi that this package implements.

- (1a) $a/b,\ b \vdash a$
- (1b) $a/b,\ b/c \vdash a/c$
- (1c) $b,\ a/b \vdash a$

Application (1a) holds in every one of those calculi. Composition (1b) requires
that the antecedent be rebracketed, and so it holds in the associative calculus
$\mathbf{L}$ but fails in the nonassociative calculus $\mathbf{NL}$
([Lambek, 1961](https://doi.org/10.1090/psapm/012/9972)). The reordering in (1c) fails in
both and holds once exchange is added. A lexicon that assigns *Kim* the category
$np$ and *admires* the category $(np \backslash s)/np$ thus licenses different
strings depending on the logic it is paired with, and a question about a
linguistic analysis often takes the form of a question about which pairing
derives the attested strings and no others.

The `tlg` package provides deduction signatures and proof checkers for this
family of logics. This module states the common definitions and defines the
weighted application and composition fragments. The remaining modules fall into
four groups: (i) [`tlg.chart`](tlg/chart.qvr.md) and
[`tlg.multimodal`](tlg/multimodal.qvr.md) give chart signatures that a grammar
extends with a lexicon; (ii) [`tlg.structure`](tlg/structure.qvr.md),
[`tlg.postulate`](tlg/postulate.qvr.md), [`tlg.rules`](tlg/rules.qvr.md), and
[`tlg.proof`](tlg/proof.qvr.md) define structured sequents, the cut-free rules,
and search and checking over explicit proofs; (iii)
[`tlg.semantics`](tlg/semantics.qvr.md) computes the lambda term of a checked
proof and [`tlg.count`](tlg/count.qvr.md) screens a sequent by its atom counts;
and (iv) [`tlg.discontinuity`](tlg/discontinuity.qvr.md),
[`tlg.displacement`](tlg/displacement.qvr.md),
[`tlg.hypersequent`](tlg/hypersequent.qvr.md), [`tlg.grishin`](tlg/grishin.qvr.md),
and [`tlg.first_order`](tlg/first_order.qvr.md) implement calculi for
discontinuous dependencies.

## The Lambek calculus

Formulas are built from atoms $p$ by two divisions and a product.

$$
A, B ::= p \mid A/B \mid B \backslash A \mid A \bullet B.
$$

An expression of category $A/B$ yields an $A$ when followed by a $B$, one of
category $B \backslash A$ yields an $A$ when preceded by a $B$, and one of
category $A \bullet B$ is an $A$ followed by a $B$. The constructors of the
category type, which is defined in
[`categorial`](../../categorial/src/categorial.qvr.md),
take the result first in both divisions, so that `Forward(Plain, A, B)` is
$A/B$ and `Backward(Plain, A, B)` is $B \backslash A$. The chart atoms `Fwd(A, B)` and `Bwd(A, B)`
follow the same convention.

The three connectives are related by the *residuation laws* of
[Lambek (1958)](https://doi.org/10.1080/00029890.1958.11989160).

$$
A \bullet B \vdash C \quad\iff\quad A \vdash C/B \quad\iff\quad B \vdash A \backslash C.
$$

That is, the product is a binary operation on types, ordered by derivability,
that has a [right adjoint](https://ncatlab.org/nlab/show/adjunction) in each
argument. An algebra with such an operation is a
[residuated](https://ncatlab.org/nlab/show/residuated+lattice) structure, and the
calculi of this package differ in what else they require of the product:
$\mathbf{NL}$ requires nothing, $\mathbf{L}$ requires associativity,
$\mathbf{NLP}$ requires commutativity, and $\mathbf{LP}$ requires both.

The intended models interpret a type as a set of strings. For languages
$X, Y \subseteq \Sigma^{+}$ over a vocabulary $\Sigma$, the three operations are
defined as follows.

$$
X \bullet Y = \lbrace xy \mid x \in X,\ y \in Y\rbrace , \qquad
X / Y = \lbrace z \mid \forall y \in Y.\ zy \in X\rbrace , \qquad
Y \backslash X = \lbrace z \mid \forall y \in Y.\ yz \in X\rbrace .
$$

With set inclusion as the order, the subsets of $\Sigma^{+}$ form a
[quantale](https://ncatlab.org/nlab/show/quantale) (without unit), and the three
operations satisfy the residuation laws. $\mathbf{L}$ is sound for this
interpretation and, by a result of [Pentus (1995)](https://doi.org/10.1016/0168-0072(94)00063-9), complete for
it: a sequent is derivable in $\mathbf{L}$ just in case it holds under every
assignment of languages to atoms.

Two further results delimit what the associative calculus can do. First,
[Lambek (1958)](https://doi.org/10.1080/00029890.1958.11989160) shows that the cut rule is admissible in the
sequent presentation, so that derivability is decidable by backward search over
rules whose premises contain only subformulas of the conclusion. Second,
[Pentus (1993)](https://doi.org/10.1109/LICS.1993.287565) shows that the grammars based on $\mathbf{L}$
generate exactly the
[context-free](https://en.wikipedia.org/wiki/Context-free_grammar) languages,
though deciding derivability is NP-complete ([Pentus, 2006](https://doi.org/10.1016/j.tcs.2006.03.018)).

The extensions in this package respond to both limits. Structural control by
[modes and modalities](tlg/structure.qvr.md#structural-permissions) restricts
the rebracketings and reorderings that a particular lexical item licenses. The
[displacement](tlg/hypersequent.qvr.md) and
[first-order](tlg/first_order.qvr.md) calculi derive dependencies, such as the
cross-serial pattern of the [Dutch verb
cluster](tlg/examples/first_order.qvr.md#a-dutch-verb-cluster), that are
standardly taken to lie beyond the context-free languages. The package states
none of these results as a checked property, and its tests bear only on
the particular sequents they name.

## Weighted fragments of type-logical grammar

A chart parser that applies rules forward from the lexicon can attach a weight
from a [semiring](https://quivers.dev/reference/qvr/semirings/) to each item, and
the weight of the goal then sums over derivations. With
[weighted deduction rules](https://quivers.dev/guides/deduction/), application,
composition, and currying each count as one step, so the goal weight in the
counting semiring is the number of ways the string can be derived with those
rules. This number does not settle whether the string has a proof at all, since
a proof may require a hypothetical argument that no forward rule introduces. To
decide derivability, use the [sequent chart](tlg/chart.qvr.md) or give the
[proof checker](tlg/proof.qvr.md) a sequent and an explicit proof.

The module imports `categorial` and re-exports two of its declarations: the
signature `Product` and the quotation clause `product_clause`, which quotes the
chart atom `Tns(A, B)` as `Times(A, B)`. Both are defined and explained in
[`categorial`](../../categorial/src/categorial.qvr.md).

```qvr
import categorial as C
export C.Product
export C.product_clause
```

## Application and composition

The application fragment $\mathbf{AB}$ has only the two elimination rules, in
which a functor combines with an adjacent argument.

$$
\frac{[i,k) : A/B \qquad [k,j) : B}{[i,j) : A}
\qquad\qquad
\frac{[i,k) : B \qquad [k,j) : B \backslash A}{[i,j) : A}
$$

Both are derivable in $\mathbf{NL}$, which also permits abstraction over an
argument. The signature `NonAssociative` is $\mathbf{AB}$, that is, the
fragment of $\mathbf{NL}$ without division introduction, and so a string whose
only proofs use the introduction rule is underivable from it. The
[lifting test](tlg/examples/lexicons.qvr.md#hypothetical-reasoning) compares
`NonAssociative` with $\mathbf{NL}$ on such a string.

`Associative` adds the harmonic composition rules of
[`categorial`](../../categorial/src/categorial.qvr.md).
Their forward instance, shown next, is (1b) generalized to a secondary functor
with $n$ arguments, for $1 \leq n \leq 3$.

$$
\frac{[i,k) : A/B \qquad [k,j) : (\cdots(B/C_n)\cdots)/C_1}{[i,j) : (\cdots(A/C_n)\cdots)/C_1}
$$

Each instance is a theorem of $\mathbf{L}$, though no finite set of such rules
exhausts $\mathbf{L}$, which is closed under hypothetical reasoning of every
order. The two signatures below add no rules of their own: `NonAssociative`
extends `C.Application`, and `Associative` extends `C.HarmonicComposition`.

```qvr
#! The application fragment of NL omits division introduction.
export deduction signature NonAssociative
    extends C.Application

#! Instantiate the signature at the desired degree of harmonic composition.
export deduction signature Associative
    extends C.HarmonicComposition
```

## Products

When a functor selects a product, `Lambek` offers two routes to the result: form
the product from adjacent constituents and apply the functor to it, or curry the
functor and apply it to each factor in turn. The three rules, which `C.Product`
contributes, are the following.

$$
\frac{[i,k) : A \qquad [k,j) : B}{[i,j) : A \bullet B}
\qquad
\frac{[i,j) : C/(A \bullet B)}{[i,j) : (C/B)/A}
\qquad
\frac{[i,j) : (A \bullet B) \backslash C}{[i,j) : B \backslash (A \backslash C)}
$$

The two currying rules are the residuation laws applied twice. A grammar that
counts derivations thus assigns two derivations to a string that can be analyzed
either way. Ambiguity can also arise when a word receives the same category in
two ways, as in the
[counting grammar](tlg/examples/lexicons.qvr.md#counting-derivations-instead).
The [weighted modal rules](tlg/multimodal.qvr.md) are a separate signature for
deductions that use marked arguments.

`Lambek` combines `Associative` with `C.Product` and declares no further rule.

```qvr
#! The bundled grammar combines composition with product introduction and
#! currying.
export deduction signature Lambek
    extends Associative, C.Product
```

The [worked grammars](tlg/examples/lexicons.qvr.md) hold one lexicon fixed
across several of these signatures, and the
[conformance tests](tlg/examples/conformance.qvr.md) isolate the contribution of
each rule of the sequent calculus.

## Choosing a module

Start with [one lexicon under several calculi](tlg/examples/lexicons.qvr.md).
This example extends different signatures from [`tlg.chart`](tlg/chart.qvr.md)
with the same lexical assignments, then varies association and exchange. Each
grammar names the category it seeks with a `goal_category` fact, such as
`rule requested_goal : |- goal_category(S)`. The sequent and
[Lambek–Grishin](tlg/grishin.qvr.md) charts use Boolean weights, since
several paths can lead to the same sequent.

To count or score derivations, use the
[application fragments](#application-and-composition) or
[`tlg.multimodal`](tlg/multimodal.qvr.md), whose forward rules each count as
one weighted step. The [proof checker](tlg/proof.qvr.md) also accepts
[structural postulates](tlg/postulate.qvr.md) over explicitly represented
antecedents, and the [semantic interpretation](tlg/semantics.qvr.md) reads a
lambda term off a checked proof.

To inspect a certificate, call
[`inspect`](tlg/proof.qvr.md#inspecting-a-proof) with its calculus and root
sequent. A valid certificate yields an ordered derivation tree that retains
the sequent and inference at each node. If an inference fails, `inspect` reports
the sequent, reason, and path to the first rejected step. The [worked
inspection](tlg/examples/inspection.qvr.md) also shows how to assign word
positions when a separate analysis identifies the lexical occurrences.

To learn whether a sequent can be refuted before searching for a proof, call
[`balance`](tlg/count.qvr.md#the-verdict). In a derivable sequent of a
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
expansion and for a sequent with an additive formula. The [worked comparison](tlg/examples/count.qvr.md) applies the count to relative
clauses with and without a gap.

For discontinuous expressions, the package includes a
[labeled calculus](tlg/discontinuity.qvr.md), a
[bounded displacement chart](tlg/displacement.qvr.md), and a
[checker for explicit displacement proofs](tlg/hypersequent.qvr.md). The [first-order module](tlg/first_order.qvr.md) checks natural deductions in which
predicates can take string endpoints as arguments. All three checkers take an
explicit proof.

In the labeled calculus, `accepts(p)` asks whether the proof has a reading
and `reads(p, a, l)` asks whether that reading has type `a` and label `l`.
In the displacement calculus, `accepts(p)` asks whether the proof concludes
any sequent and `check(p, x, a)` whether it concludes $x \vdash a$.
Each of these queries searches for a certificate and checks it before
returning `Proved`.

## References

- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154–170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
- Lambek, J. (1961). On the calculus of syntactic types. In *Structure of language and its mathematical aspects* (Proceedings of Symposia in Applied Mathematics, Vol. 12, pp. 166–178). American Mathematical Society. [doi:10.1090/psapm/012/9972](https://doi.org/10.1090/psapm/012/9972)
- Moortgat, M. (1997). Categorial type logics. In J. van Benthem & A. ter Meulen (Eds.), *Handbook of logic and language* (pp. 93–177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)
- Pentus, M. (1993). Lambek grammars are context free. In *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science* (pp. 429–433). IEEE. [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565)
- Pentus, M. (1995). Models for the Lambek calculus. *Annals of Pure and Applied Logic*, 75(1–2), 179–213. [doi:10.1016/0168-0072(94)00063-9](https://doi.org/10.1016/0168-0072(94)00063-9)
- Pentus, M. (2006). Lambek calculus is NP-complete. *Theoretical Computer Science*, 357(1–3), 186–201. [doi:10.1016/j.tcs.2006.03.018](https://doi.org/10.1016/j.tcs.2006.03.018)

## Package references

Each entry below links to the modules and examples that cite it.

- Hepple, M. (1994). Discontinuity and the Lambek calculus. In *COLING 1994 Volume 2: The 15th International Conference on Computational Linguistics* (pp. 1235–1239). [doi:10.3115/991250.991353](https://doi.org/10.3115/991250.991353)
  Cited in [`tlg.discontinuity`](tlg/discontinuity.qvr.md), [`tlg.examples.conformance`](tlg/examples/conformance.qvr.md).
- Hepple, M. (1995). Mixing modes of linguistic description in categorial grammar. In *Seventh Conference of the European Chapter of the Association for Computational Linguistics*. Association for Computational Linguistics. [doi:10.3115/976973.976992](https://doi.org/10.3115/976973.976992)
  Cited in [`tlg.chart`](tlg/chart.qvr.md), [`tlg.rules`](tlg/rules.qvr.md), [`tlg.semantics`](tlg/semantics.qvr.md), [`tlg.examples.conformance`](tlg/examples/conformance.qvr.md), [`tlg.examples.lexicons`](tlg/examples/lexicons.qvr.md).
- Jäger, G. (2002). Residuation, structural rules and context freeness. In *Proceedings of the Sixth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+6)* (pp. 151–158). Association for Computational Linguistics. [aclanthology.org/W02-2221](https://aclanthology.org/W02-2221/)
  Cited in [`tlg.chart`](tlg/chart.qvr.md), [`tlg.rules`](tlg/rules.qvr.md), [`tlg.structure`](tlg/structure.qvr.md).
- Kokke, W. (2017). Formalising type-logical grammars in Agda. *arXiv*. [doi:10.48550/arXiv.1709.00728](https://doi.org/10.48550/arXiv.1709.00728)
  Cited in [`tlg.grishin`](tlg/grishin.qvr.md), [`tlg.examples.grishin`](tlg/examples/grishin.qvr.md).
- Kuznetsov, S. (2017). Eliminating the unit constant in the Lambek calculus with brackets. *arXiv*. [doi:10.48550/arXiv.1711.06361](https://doi.org/10.48550/arXiv.1711.06361)
  Cited in [`tlg.chart`](tlg/chart.qvr.md), [`tlg.examples.conformance`](tlg/examples/conformance.qvr.md).
- Kuznetsov, S., & Okhotin, A. (2017). Conjunctive categorial grammars. In *Proceedings of the 15th Meeting on the Mathematics of Language* (pp. 140–151). Association for Computational Linguistics. [doi:10.18653/v1/W17-3414](https://doi.org/10.18653/v1/W17-3414)
  Cited in [`tlg.chart`](tlg/chart.qvr.md), [`tlg.rules`](tlg/rules.qvr.md), [`tlg.examples.conformance`](tlg/examples/conformance.qvr.md).
- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154–170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
  Cited in [README](../README.md), [`tlg`](tlg.qvr.md), [`tlg.chart`](tlg/chart.qvr.md), [`tlg.rules`](tlg/rules.qvr.md), [`tlg.examples.conformance`](tlg/examples/conformance.qvr.md).
- Lambek, J. (1961). On the calculus of syntactic types. In *Structure of language and its mathematical aspects* (Proceedings of Symposia in Applied Mathematics, Vol. 12, pp. 166–178). American Mathematical Society. [doi:10.1090/psapm/012/9972](https://doi.org/10.1090/psapm/012/9972)
  Cited in [`tlg`](tlg.qvr.md), [`tlg.chart`](tlg/chart.qvr.md), [`tlg.rules`](tlg/rules.qvr.md).
- Moortgat, M. (1996). Multimodal linguistic inference. *Journal of Logic, Language and Information*, 5(3–4), 349–385. [doi:10.1007/BF00159344](https://doi.org/10.1007/BF00159344)
  Cited in [`tlg.chart`](tlg/chart.qvr.md), [`tlg.multimodal`](tlg/multimodal.qvr.md), [`tlg.structure`](tlg/structure.qvr.md).
- Moortgat, M. (1997). Categorial type logics. In J. van Benthem & A. ter Meulen (Eds.), *Handbook of logic and language* (pp. 93–177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)
  Cited in [README](../README.md), [`tlg`](tlg.qvr.md), [`tlg.semantics`](tlg/semantics.qvr.md).
- Moortgat, M. (2009). Symmetric categorial grammar. *Journal of Philosophical Logic*, 38(6), 681–710. [doi:10.1007/s10992-009-9118-6](https://doi.org/10.1007/s10992-009-9118-6)
  Cited in [`tlg.grishin`](tlg/grishin.qvr.md).
- Moot, R. (2013). Extended Lambek calculi and first-order linear logic. *arXiv*. [doi:10.48550/arXiv.1305.6238](https://doi.org/10.48550/arXiv.1305.6238)
  Cited in [`tlg.first_order`](tlg/first_order.qvr.md), [`tlg.examples.first_order`](tlg/examples/first_order.qvr.md).
- Moot, R., & Piazza, M. (2001). Linguistic applications of first order intuitionistic linear logic. *Journal of Logic, Language and Information*, 10(2), 211–232. [doi:10.1023/A:1008399708659](https://doi.org/10.1023/A:1008399708659)
  Cited in [`tlg.first_order`](tlg/first_order.qvr.md).
- Morrill, G., & Valentín, O. (2010). On calculus of displacement. In *Proceedings of the 10th International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+10)* (pp. 45–52). Linguistic Department, Yale University. [aclanthology.org/W10-4406](https://aclanthology.org/W10-4406/)
  Cited in [`tlg.displacement`](tlg/displacement.qvr.md), [`tlg.hypersequent`](tlg/hypersequent.qvr.md), [`tlg.examples.conformance`](tlg/examples/conformance.qvr.md), [`tlg.examples.wrapping`](tlg/examples/wrapping.qvr.md).
- Morrill, G., Valentín, O., & Fadda, M. (2011). The displacement calculus. *Journal of Logic, Language and Information*, 20(1), 1–48. [doi:10.1007/s10849-010-9129-2](https://doi.org/10.1007/s10849-010-9129-2)
  Cited in [`tlg.displacement`](tlg/displacement.qvr.md), [`tlg.hypersequent`](tlg/hypersequent.qvr.md).
- Pentus, M. (1993). Lambek grammars are context free. In *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science* (pp. 429–433). IEEE. [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565)
  Cited in [`tlg`](tlg.qvr.md).
- Pentus, M. (1995). Models for the Lambek calculus. *Annals of Pure and Applied Logic*, 75(1–2), 179–213. [doi:10.1016/0168-0072(94)00063-9](https://doi.org/10.1016/0168-0072(94)00063-9)
  Cited in [`tlg`](tlg.qvr.md).
- Pentus, M. (2006). Lambek calculus is NP-complete. *Theoretical Computer Science*, 357(1–3), 186–201. [doi:10.1016/j.tcs.2006.03.018](https://doi.org/10.1016/j.tcs.2006.03.018)
  Cited in [`tlg`](tlg.qvr.md), [`tlg.count`](tlg/count.qvr.md), [`tlg.proof`](tlg/proof.qvr.md).
- Valentín, O., Serret, D., & Morrill, G. (2013). A count invariant for Lambek calculus with additives and bracket modalities. In G. Morrill & M.-J. Nederhof (Eds.), *Formal grammar* (Lecture Notes in Computer Science, pp. 263–276). Springer. [doi:10.1007/978-3-642-39998-5_17](https://doi.org/10.1007/978-3-642-39998-5_17)
  Cited in [`tlg.count`](tlg/count.qvr.md).
- van Benthem, J. (1991). *Language in action: Categories, lambdas and dynamic logic* (Studies in Logic and the Foundations of Mathematics, Vol. 130). North-Holland. [doi:10.1016/S0049-237X(09)X7024-2](https://doi.org/10.1016/S0049-237X%2809%29X7024-2)
  Cited in [`tlg.count`](tlg/count.qvr.md), [`tlg.semantics`](tlg/semantics.qvr.md), [`tlg.examples.count`](tlg/examples/count.qvr.md).

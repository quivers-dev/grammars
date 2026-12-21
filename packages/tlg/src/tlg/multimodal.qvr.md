---
title: "Weighted structural control"
description: "Compiles three patterns of modal structural control into weighted forward rules, so derivations with non-peripheral gaps can be counted."
---

How many derivations does a string have when one of its arguments is extracted
from a position that an ordinary division cannot reach? A relative pronoun
selects a clause that is missing an argument, and the missing argument is not
always at the edge of the clause. The multimodal analysis of
[Moortgat (1996)](https://doi.org/10.1007/BF00159344) marks the missing argument with a pair of
unary modalities and licenses a structural rule only for marked constituents.
The pronoun then selects a clause missing an argument of type
$\Diamond\Box^{\downarrow} B$. The marked hypothesis may move to a peripheral
position, and the law

$$
\Diamond\Box^{\downarrow} B \vdash B
$$

lets it occur where the verb requires a plain $B$. This law is the counit of
the [adjunction](https://ncatlab.org/nlab/show/adjunction) between $\Diamond$
and $\Box^{\downarrow}$.

The [sequent chart](chart.qvr.md#unary-adjoints) and the
[proof checker](proof.qvr.md) treat these steps as hypothetical reasoning, and
their reversible structural rules give several paths to one sequent, so neither
yields a count of derivations. This module compiles three derivable patterns of
structural control into forward rules over spans, each with a learnable weight,
for grammars that score or count derivations in the
[weighted fragment](../tlg.qvr.md#weighted-fragments-of-type-logical-grammar).
The only import is `categorial`, whose `Modalities` signature declares the
chart atoms `Dia` and `Box`.

```qvr
import categorial as C
```

## A marked gap

Each rule rewrites the category of a single span into one that seeks a marked
argument $\Diamond\Box^{\downarrow} B$ on its right, written
`Fwd(A, Dia(Box(B)))`. Every conclusion is derivable in the sequent calculus
from its premises under the structural assumption stated with it below. The
display gives the three rules.

$$
\frac{[i,j) : A/B}{[i,j) : A/\Diamond\Box^{\downarrow} B}\ \text{counit}
\qquad
\frac{[i,j) : B \backslash A}{[i,j) : A/\Diamond\Box^{\downarrow} B}\ \text{perm}
\qquad
\frac{[i,k) : A/B \qquad [k,j) : A \backslash C}{[i,j) : C/\Diamond\Box^{\downarrow} B}\ \text{x-comp}
$$

The first rule uses only the counit: a functor that takes $B$ on its right can
take a marked $B$ there, since the marked argument entails the plain one. The
second requires in addition that a marked constituent may move rightward past
its sister, so that a functor seeking its argument on the left finds it on the
right. The third composes a rightward functor with a leftward functor over its
result, which requires both association and the same movement of the marked
constituent across the second functor. The [corresponding sequent
tests](examples/conformance.qvr.md#checking-the-weighted-fragment) isolate these
conditions by varying the structural postulate and the presence of the mark.
Those tests check the named sequents, and this module contains no test of its
own.

The three rules cover only these configurations, and so they are weaker than
the postulates from which they follow. In exchange, each use of structural
control is one weighted step, which a grammar that scores derivations requires
and which the postulates in full generality do not provide. To specify which
constituents may move in the sequent chart, extend
[`Brackets`](chart.qvr.md#unary-adjoints) and declare a `rewrite` rule for the
mode that marks the constituent, or state the movement as a
[postulate](structure.qvr.md#presets) for the proof checker.

`Control` extends `C.Modalities` and declares the three rules, each marked
`#[learnable]`.

```qvr
export deduction signature Control
    extends C.Modalities
    rule counit_arg : span(I, J, Fwd(A, B)) |- span(I, J, Fwd(A, Dia(Box(B)))) #[learnable]
    rule perm_arg : span(I, J, Bwd(A, B)) |- span(I, J, Fwd(A, Dia(Box(B)))) #[learnable]
    rule x_comp : span(I, K, Fwd(A, B)), span(K, J, Bwd(C, A)) |- span(I, J, Fwd(C, Dia(Box(B)))) #[learnable]
```

## References

- Moortgat, M. (1996). Multimodal linguistic inference. *Journal of Logic, Language and Information*, 5(3–4), 349–385. [doi:10.1007/BF00159344](https://doi.org/10.1007/BF00159344)

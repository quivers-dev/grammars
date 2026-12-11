# Weighted fragments of type-logical grammar

How many proofs does a sentence have if a functor that selects a product can also
undergo currying? The answer depends in part on which operations the grammar
counts as steps in a proof. Here application, composition, and currying each
count as one step. In the [native sequent chart](tlg/chart.qvr.md) we ask whether
a proof exists, allowing, among other things, the introduction of a hypothetical
argument.

```qvr
import categorial as C
export C.Product
export C.product_clause
```

## Application and composition

The [lifting test](tlg/examples/lexicons.qvr.md) turns on a distinction between
two calculi that both lack a rule of association. In the application fragment
(AB), one can apply a functor to an argument. In nonassociative Lambek calculus
(NL), one can in addition abstract over that argument. We retain the name
`NonAssociative` for AB to preserve compatibility with the bundled grammar.

```qvr
#! The application fragment of NL omits division introduction.
export deduction signature NonAssociative
    extends C.Application

#! Instantiate the signature at the desired degree of harmonic composition.
export deduction signature Associative
    extends C.HarmonicComposition
```

## Products

With the shared product rules in `Lambek`, a functor that selects a product can
(i) apply to the product of its two arguments or (ii) undergo currying and apply
to each argument in turn. A grammar that counts these derivations separately
assigns two proofs to the same string. A second source of ambiguity arises in
[the local counting grammar](tlg/examples/lexicons.qvr.md), where the same word
can receive its category in two ways.

```qvr
#! The bundled grammar combines composition with product introduction and
#! currying.
export deduction signature Lambek
    extends Associative, C.Product
```

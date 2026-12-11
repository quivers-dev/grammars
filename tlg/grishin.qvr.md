# Lambek–Grishin calculus

What follows from a sequent with a product on the left and a coproduct on the
right? In the Lambek–Grishin calculus (LG), four interaction rules relate the two
families of connectives, each pairing a residual of the product with a difference
associated with the coproduct.

In the presentation of LG in [Kokke (2017,
§2)](https://arxiv.org/abs/1709.00728), residuation and monotonicity relate
formulas to one another directly. Given a request `need(A,B)`, the question is
thus whether A entails B. [The common chart rules](chart.qvr.md) record a proof
of this entailment as `done(A,B)`.

## Residuation

By residuation, `Times(A,B) ⇒ C`, `B ⇒ Bwd(C,A)`, and `A ⇒ Fwd(C,B)` are
interderivable. Both divisions preserve the order on the result category and
reverse it on the argument category. In applying identity to a compound type, we
appeal to the derived identity ax′ in §2.

```qvr
import tlg.chart as H

export deduction signature Residuation
    extends H.Obligations
    atoms Times
    rule axiom : need(A, A) |- done(A, A)
    rule to_left : need(Times(A, B), C) |- via(Times(A, B), C, B, Bwd(C, A))
    rule to_right : need(Times(A, B), C) |- via(Times(A, B), C, A, Fwd(C, B))
    rule from_left : need(B, Bwd(C, A)) |- via(B, Bwd(C, A), Times(A, B), C)
    rule from_right : need(A, Fwd(C, B)) |- via(A, Fwd(C, B), Times(A, B), C)
    rule product_order : need(Times(A, C), Times(B, D)) |- both(Times(A, C), Times(B, D), A, B, C, D)
    rule forward_order : need(Fwd(A, D), Fwd(B, C)) |- both(Fwd(A, D), Fwd(B, C), A, B, C, D)
    rule backward_order : need(Bwd(C, B), Bwd(D, A)) |- both(Bwd(C, B), Bwd(D, A), A, B, C, D)
```

## Coresiduation

By the dual equivalence for coproduct, `C ⇒ Plus(B,A)` holds just in case
`MinusLeft(C,B) ⇒ A` holds or, equivalently, just in case `MinusRight(C,A) ⇒ B`
holds. In both differences the minuend thus occurs first. The coproduct here is
multiplicative, whereas `Join` in [the sequent chart](chart.qvr.md) represents
additive disjunction.

```qvr
export deduction signature Coresiduation
    extends Residuation
    atoms Plus, MinusLeft, MinusRight
    rule co_left : need(C, Plus(B, A)) |- via(C, Plus(B, A), MinusLeft(C, B), A)
    rule co_right : need(C, Plus(B, A)) |- via(C, Plus(B, A), MinusRight(C, A), B)
    rule co_from_left : need(MinusLeft(C, B), A) |- via(MinusLeft(C, B), A, C, Plus(B, A))
    rule co_from_right : need(MinusRight(C, A), B) |- via(MinusRight(C, A), B, C, Plus(B, A))
    rule sum_order : need(Plus(A, C), Plus(B, D)) |- both(Plus(A, C), Plus(B, D), A, B, C, D)
    rule left_difference_order : need(MinusLeft(A, D), MinusLeft(B, C)) |- both(MinusLeft(A, D), MinusLeft(B, C), A, B, C, D)
    rule right_difference_order : need(MinusRight(A, D), MinusRight(B, C)) |- both(MinusRight(A, D), MinusRight(B, C), A, B, C, D)
```

## Interaction

From the same premise, `Times(A,B) ⇒ Plus(C,D)`, we obtain four conclusions
depending on (i) which factor of the product occurs in the difference and (ii)
which summand of the coproduct occurs in the division. Since `via` proceeds from
a conclusion to the premise needed to establish it, the common premise occurs
last in each clause. The rules license only the indicated direction of inference.

```qvr
export deduction signature Interaction
    extends Coresiduation
    rule left_forward : need(MinusLeft(A, C), Fwd(D, B)) |- via(MinusLeft(A, C), Fwd(D, B), Times(A, B), Plus(C, D))
    rule left_backward : need(MinusLeft(B, C), Bwd(D, A)) |- via(MinusLeft(B, C), Bwd(D, A), Times(A, B), Plus(C, D))
    rule right_backward : need(MinusRight(B, D), Bwd(C, A)) |- via(MinusRight(B, D), Bwd(C, A), Times(A, B), Plus(C, D))
    rule right_forward : need(MinusRight(A, D), Fwd(C, B)) |- via(MinusRight(A, D), Fwd(C, B), Times(A, B), Plus(C, D))
```

## Lexical hypotheses

For each binary bracketing of the words in a sentence, the chart asks whether the
product of the categories assigned by the lexicon entails S. To use both families
of connectives with interaction, extend `LG` and assign each word a category of
the form `Lex(A)`. Extending `Sentences` alone restricts the grammar to the
residuated family, while extending `Sentences` and `Coresiduation` makes both
families available independently.

As in [the sequent chart](chart.qvr.md), the bound on term depth must accommodate
the intermediate formulas in a proof. Use Boolean saturation, since residuation
can lead back to the same request and a count of paths would thus depend on how
often the chart revisited it.

```qvr
export deduction signature Sentences
    extends Residuation
    atoms phrase
    rule word : span(I, J, Lex(A)) |- phrase(I, J, A)
    rule product : phrase(I, K, A), phrase(K, J, B) |- phrase(I, J, Times(A, B))
    rule request : phrase(I, J, A) |- need(A, S)
    rule complete : phrase(I, J, A), done(A, S) |- span(I, J, S)

export deduction signature LG
    extends Sentences, Interaction
```

[The worked grammar](examples/grishin.qvr.md) illustrates why deriving a
transitive sentence with two quantified arguments need not test any of the four
interaction schemata. The chart establishes derivability, leaving open how many
scope readings the continuation translation in §§4–5 would yield.

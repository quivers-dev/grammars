---
title: "Directions of application"
description: "Counts derivations of two short sentences when a grammar admits backward application alone or both directions, over one lexicon."
---

The number of derivations that a grammar assigns a sentence depends on whether it admits one direction of application or both. In *Kim sleeps*,
the expression to the left of *sleeps* already has the category that the verb
requires of its subject. In *the dog sleeps*, an expression of that category
must be derived from *the* and *dog*, and the determiner seeks its noun on the
right. This example runs both sentences through two deductions built from the
[application
signatures](../rules.qvr.md#selecting-the-directions-of-application),
which share a lexicon and differ only in their rules.

## A lexicon of four words

The lexicon declares two atomic categories beyond `S` and assigns the verb the
category $S \backslash NP$ and the determiner the category $NP / N$. Each entry
pairs a word with its category and a [lexical
atom](https://quivers.dev/reference/qvr/lexical-entries/).

```qvr
import categorial as C
import std.semiring
import categorial.category as K

object Word : FinSet 4
object Score : Real 1

deduction signature Nominal
    extends C.Categorial
    atoms NP, N

lexicon Words for Nominal
    atoms kim, sleeps, the, dog
    "Kim" : NP = kim
    "sleeps" : Bwd(S, NP) = sleeps
    "the" : Fwd(NP, N) = the
    "dog" : N = dog
```

## Two choices of rules

The two deductions assign the same category to each word. `Subjects` admits
only backward application, while `BothWays` also admits forward application.
With both rules, *the dog sleeps* has the derivation in (1), whose first step
is an instance of forward application.

$$
\frac{\dfrac{\textit{the} : NP / N \qquad \textit{dog} : N}{\textit{the dog} : NP} \qquad \textit{sleeps} : S \backslash NP}{\textit{the dog sleeps} : S} \tag{1}
$$

Both deductions are interpreted in the [counting
semiring](https://quivers.dev/reference/stdlib/semiring.qvr/) $(\mathbb{N}, +,
\times, 0, 1)$. The weight of a derivation in a
[semiring](https://ncatlab.org/nlab/show/semiring) is the product of the weights
of its steps, and the weight of the goal is the sum over its derivations
([Goodman, 1999](https://aclanthology.org/J99-4004/)). Since every step here
has weight $1$, the weight of the goal is the number of ways in which each
deduction derives the sentence.

The programs `leftward` and `both` parse a sentence with `Subjects` and
`BothWays`, respectively, and return the weight of the goal item.

```qvr
deduction Subjects[W = std.semiring.Counting] : Word -> Word [start=S, depth=3]
    extends Nominal, C.BackwardApplication
    lexicon Words

deduction BothWays[W = std.semiring.Counting] : Word -> Word [start=S, depth=3]
    extends Nominal, C.Application
    lexicon Words

program leftward : Word -> Score
    let chart = parse(Subjects, sentence)
    score count = chart.goal_weight()
    return count

program both : Word -> Score
    let chart = parse(BothWays, sentence)
    score count = chart.goal_weight()
    return count
```

## Holding the words fixed

Both deductions should derive *Kim sleeps* exactly once, but only `BothWays`
should derive *the dog sleeps*. Adding forward application should still leave
*sleeps Kim* underivable, since the lexical entry for *sleeps* requires that
the subject precede the verb. The test below checks these five counts. The
tolerance of $10^{-9}$ only absorbs the floating-point representation of the
weights, which are whole numbers.

```qvr
test "only the determiner needs forward application" [numbers=float64] =
    expect leftward(sentence=["Kim", "sleeps"]) == 1 within 1e-9
    expect both(sentence=["Kim", "sleeps"]) == 1 within 1e-9
    expect leftward(sentence=["the", "dog", "sleeps"]) == 0 within 1e-9
    expect both(sentence=["the", "dog", "sleeps"]) == 1 within 1e-9
    expect both(sentence=["sleeps", "Kim"]) == 0 within 1e-9
```

The two deductions differ only in the signatures they extend. The [structure
examples](structure.qvr.md) return to this lexicon to ask which of these
outcomes could have been predicted from the categories alone.

## Quoting chart items

A deduction that extends [`Reified`](../rules.qvr.md#quoting-a-chart-item)
derives a quotation of its items as terms of
[`Categories`](../category.qvr.md#categories), given a clause for each atom
it declares. `named` builds the clauses for the atoms of `Nominal` and for
the four words with `C.atoms`. The test quotes a span of *sleeps*, a span of
*the*, a slash inside a slash and a word, and checks the direction of each
slash and the label of each atom.

```qvr
meta define named : Morph !{} =
    let categories <- C.atoms("Nominal", SeqCons("NP", SeqCons("N", SeqNil)))
    let words <- C.atoms("Words", SeqCons("kim", SeqCons("sleeps", SeqCons("the", SeqCons("dog", SeqNil)))))
    let clauses <- seq_append[MorphClause](categories, words)
    return Morph(clauses)

deduction Quoted[W = std.semiring.Boolean] : Word -> Word [start=S, depth=3] deriving (Quote[K.Category via named])
    extends Nominal, C.Reified, C.Application
    lexicon Words

test "a reified item quotes as its category" =
    let np = K.Atom("NP")
    let s = K.Atom("S")
    expect Quoted.Item.quote(Quoted.span(1, 2, Quoted.Bwd(Quoted.S, Quoted.NP))) == K.Backward(K.Plain, s, np)
    expect Quoted.Item.quote(Quoted.span(0, 1, Quoted.Fwd(Quoted.NP, Quoted.N))) == K.Forward(K.Plain, np, K.Atom("N"))
    expect Quoted.Item.quote(Quoted.Fwd(Quoted.Bwd(Quoted.S, Quoted.NP), Quoted.NP)) == K.Forward(K.Plain, K.Backward(K.Plain, s, np), np)
    expect Quoted.Item.quote(Quoted.dog) == K.Atom("dog")
    expect not (Quoted.Item.quote(Quoted.N) == np)
```

## References

- Goodman, J. (1999). Semiring parsing. *Computational Linguistics*, 25(4), 573–606. [aclanthology.org/J99-4004](https://aclanthology.org/J99-4004/)

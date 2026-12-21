---
title: "Directions of application"
description: "Counts derivations of two short sentences when a grammar admits backward application alone or both directions, over one lexicon."
---

How many derivations does a grammar assign a sentence when it admits one
direction of application, and how many when it admits both? In *Kim sleeps*,
the expression to the left of *sleeps* already has the category that the verb
requires of its subject. In *the dog sleeps*, an expression of that category
must be derived from *the* and *dog*, and the determiner seeks its noun on the
right. This example runs both sentences through two deductions built from the
[application
signatures](../../categorial.qvr.md#selecting-the-directions-of-application),
which share a lexicon and differ only in their rules.

## A lexicon of four words

The lexicon declares two atomic categories beyond `S` and assigns the verb the
category $S \backslash NP$ and the determiner the category $NP / N$. Each entry
pairs a word with its category and a [lexical
atom](https://quivers.dev/reference/qvr/lexical-entries/).

```qvr
import categorial as C
import std.semiring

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

## References

- Goodman, J. (1999). Semiring parsing. *Computational Linguistics*, 25(4), 573–606. [aclanthology.org/J99-4004](https://aclanthology.org/J99-4004/)

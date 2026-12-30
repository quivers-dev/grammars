---
title: "Directions of application"
description: "Counts derivations when a grammar admits backward application alone or both directions, harmonic composition or currying, quotes chart items as categories, and adds agreement by refinement."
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

## Quoting a marked slash

A slash can itself bear a restriction. `Marked` extends
[`SortedModalities`](../rules.qvr.md#quoting-a-marked-category) and declares
a mode `m` as an atom of sort `Mode`, and `modal` gives the image of `m` in the
second target of `Quote`, so that `Annotated` quotes an item as a `K.Category`
and a mode as a `K.Mode`. The same mode can then mark a slash and a unary
operator.

The test quotes the mode, a marked slash alone and inside a span, and a box at
that mode. It also quotes both plain slashes, though the lexicon contains only
a marked one. Each occurrence of `NP` quotes as the category `Atom("NP")`.

```qvr
deduction signature Marked
    extends C.SortedModalities
    atoms m : Mode
    atoms NP

meta define modal : Morph !{} =
    let restrictions <- C.modes("Marked", SeqCons("m", SeqNil))
    let category <- C.atom("Marked.NP", "NP")
    return Morph(SeqCons(category, restrictions))

deduction Annotated[W = std.semiring.Boolean] : Word -> Word [start=S] deriving (Quote[K.Category, K.Mode via modal])
    extends Marked, C.SortedReified
    lexicon
        "x" : ModeFwd(m, S, NP) = S

test "a modality and its argument have different images" =
    let m = Annotated.m
    let x = Annotated.NP
    let slash = Annotated.ModeFwd(m, Annotated.S, x)
    expect Annotated.Item.quote(Annotated.Fwd(Annotated.S, x)) == K.Forward(K.Plain, K.Atom("S"), K.Atom("NP"))
    expect Annotated.Item.quote(Annotated.Bwd(Annotated.S, x)) == K.Backward(K.Plain, K.Atom("S"), K.Atom("NP"))
    expect Annotated.Mode.quote(m) == K.Restricted("m")
    expect Annotated.Item.quote(slash) == K.Forward(K.Restricted("m"), K.Atom("S"), K.Atom("NP"))
    expect Annotated.Item.quote(Annotated.span(0, 1, slash)) == K.Forward(K.Restricted("m"), K.Atom("S"), K.Atom("NP"))
    expect Annotated.Item.quote(Annotated.Box(m, x)) == K.Boxed(K.Restricted("m"), K.Atom("NP"))
```

## Composition and products

[`HarmonicComposition`](../rules.qvr.md#composition) adds composition only where the two slashes have the same direction, and [`Product`](../rules.qvr.md#currying-a-product) adds products and the two currying rules. The lexicon below holds functors over three atoms. In *a b c*, with $a : x / y$, $b : y / z$ and $c : z$, the forward functors either apply in turn or compose first, so `Composing` derives $x$ twice, and *c r s* derives it twice in the mirror image with backward slashes. In *c a e*, the functor $e : y \backslash z$ would compose with $a$ only by crossed composition, which the signature excludes, so the sentence has no derivation.

`Currying` adds application to `Product` and takes a functor over the product $y \bullet z$ on either side. *v m n* and *m n u* each have two derivations, one that forms the product and one that curries the functor, while *v n m* and *n m u*, in which the components occur in the wrong order for currying, have none.

A currying step leaves the span and the number of connectives of a category
unchanged and removes one product. Every sequence of currying steps is thus
finite, though the size of the category does not decrease along it. `Currying`
sets `tolerance=0.0`, so that the chart stops only when successive counts agree
exactly.

```qvr
object Shape : FinSet 6
object Part : FinSet 4

deduction signature Atoms
    extends C.Categorial
    atoms x, y, z

lexicon Functors for Atoms
    atoms a, b, c, e, r, s
    "a" : Fwd(x, y) = a
    "b" : Fwd(y, z) = b
    "c" : z = c
    "e" : Bwd(y, z) = e
    "r" : Bwd(y, z) = r
    "s" : Bwd(x, y) = s

deduction Composing[W = std.semiring.Counting] : Shape -> Shape [start=x, depth=4]
    extends Atoms, C.HarmonicComposition
    lexicon Functors

deduction signature Products
    extends Atoms, C.Product

lexicon Parts for Products
    atoms v, u, m, n
    "v" : Fwd(x, Tns(y, z)) = v
    "u" : Bwd(x, Tns(y, z)) = u
    "m" : y = m
    "n" : z = n

deduction Currying[W = std.semiring.Counting] : Part -> Part [start=x, depth=4, tolerance=0.0]
    extends Products, C.Application
    lexicon Parts

program composed : Shape -> Score
    let chart = parse(Composing, sentence)
    score count = chart.goal_weight()
    return count

program curried : Part -> Score
    let chart = parse(Currying, sentence)
    score count = chart.goal_weight()
    return count

test "composition keeps the direction of both slashes" [numbers=float64] =
    expect composed(sentence=["a", "b", "c"]) == 2 within 1e-9
    expect composed(sentence=["c", "r", "s"]) == 2 within 1e-9
    expect composed(sentence=["c", "a", "e"]) == 0 within 1e-9

test "currying takes the components of a product in order" [numbers=float64] =
    expect curried(sentence=["v", "m", "n"]) == 2 within 1e-9
    expect curried(sentence=["v", "n", "m"]) == 0 within 1e-9
    expect curried(sentence=["m", "n", "u"]) == 2 within 1e-9
    expect curried(sentence=["n", "m", "u"]) == 0 within 1e-9
```

## Agreement by refinement

A refinement adds features to the categories of a grammar. `Agreeing` refines `Unmarked` by giving $NP$ and $N$ a number feature, so the determiner passes the number of its noun to the noun phrase and each verb form selects one number. `Unmarked` derives all four sentences below, and `Agreeing` derives only the two in which the subject and the verb agree.

```qvr
object Noun : FinSet 5

deduction Unmarked[W = std.semiring.Counting] : Noun -> Noun [start=S, depth=4]
    extends C.Application
    atoms NP, N, the, dog, sleeps
    lexicon
        "the" : Fwd(NP, N) = the
        "dog", "dogs" : N = dog
        "sleeps", "sleep" : Bwd(S, NP) = sleeps

deduction Agreeing[W = std.semiring.Counting] : Noun -> Noun [start=S, depth=4]
    refines Unmarked
    atoms NP[num : Num], N[num : Num], sg, pl
    categories Num = sg, pl
    lexicon
        "the" : ∀ n in Num. Fwd(NP[n], N[n]) = the
        "dog" : N[sg] = dog
        "dogs" : N[pl] = dog
        "sleeps" : Bwd(S, NP[sg]) = sleeps
        "sleep" : Bwd(S, NP[pl]) = sleeps

program unmarked : Noun -> Score
    let chart = parse(Unmarked, sentence)
    score count = chart.goal_weight()
    return count

program agreeing : Noun -> Score
    let chart = parse(Agreeing, sentence)
    score count = chart.goal_weight()
    return count

test "the refinement keeps only the sentences whose subject and verb agree" [numbers=float64] =
    expect unmarked(sentence=["the", "dog", "sleeps"]) == 1 within 1e-9
    expect unmarked(sentence=["the", "dog", "sleep"]) == 1 within 1e-9
    expect unmarked(sentence=["the", "dogs", "sleeps"]) == 1 within 1e-9
    expect unmarked(sentence=["the", "dogs", "sleep"]) == 1 within 1e-9
    expect agreeing(sentence=["the", "dog", "sleeps"]) == 1 within 1e-9
    expect agreeing(sentence=["the", "dogs", "sleep"]) == 1 within 1e-9
    expect agreeing(sentence=["the", "dog", "sleep"]) == 0 within 1e-9
    expect agreeing(sentence=["the", "dogs", "sleeps"]) == 0 within 1e-9
```

## References

- Goodman, J. (1999). Semiring parsing. *Computational Linguistics*, 25(4), 573–606. [aclanthology.org/J99-4004](https://aclanthology.org/J99-4004/)

---
title: "Persistent features in a chart"
description: "Graf and Kostyszyn's occurrence counts in a counting chart: multiple fronting with a persistent licensor and successive cyclic movement with a persistent licensee, each with counterparts in which one count fails."
---

A chart grammar with [persistent features](../chart/persistence.qvr.md)
counts the ordinary and extended occurrences at each licensor. This example
counts the derivations of two constructions that motivate persistent
features in [Graf & Kostyszyn (2021, §1)](https://doi.org/10.7275/2dfv-v219):
multiple fronting, in which one persistent licensor attracts every phrase
that bears the licensee, and successive cyclic movement, in which a phrase
with a persistent licensee is attracted by every licensor on its way and
pronounced at the last. The words are placeholders whose order shows the
derivation. The tests check some of the strings named on this page, and a
separate check in `checks/test_mg_persistence_chart.py` compares every one of
them with an independent recognizer.

`Word` indexes the vocabulary, and `Count` holds the number of derivations.

```qvr
import mg.chart as C
import mg.chart.persistence as P
import mg.chains as M
import mg.dependencies as G
import mg.derivations as T
import std.data as D
import std.semiring

object Word : FinSet 13
object Count : Real 1
```

## The grammar

The head *Q* attracts every phrase with ${-}\mathit{wh}$ through a persistent
licensor, and *q* through an ordinary one. The subject *who* and the object
*whom* bear an ordinary ${-}\mathit{wh}$, and the object *whoever* a persistent
one; objects have the category $o$, so that a verb cannot take a subject in
their place. The verbs *sees* and *saw* take an object and a subject, *that* heads an embedded clause with an
ordinary licensor, *think* takes such a clause and a subject, and *do* heads a
main clause with an ordinary licensor. The grammar `Fronting` has the words of
the first test below and `Cyclic` those of the second.

```qvr
deduction signature Shared
    extends C.Structural, C.Transparent, P.Counting, P.Checking
    rule requested_goal : |- goal_category(S)
    atoms D, O, V, E, Wh, word

deduction Fronting[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends Shared
    lexicon
        "who" : next(Cat(D), next(Lce(Wh), end)) = word
        "whom" : next(Cat(O), next(Lce(Wh), end)) = word
        "mary" : next(Cat(D), end) = word
        "him" : next(Cat(O), end) = word
        "sees" : next(Sel(O), next(Sel(D), next(Cat(V), end))) = word
        "Q" : next(Sel(V), next(Every(Wh), next(Cat(S), end))) = word
        "q" : next(Sel(V), next(Lic(Wh), next(Cat(S), end))) = word

program fronting : Word -> Count
    let chart = parse(Fronting, sentence)
    score count = chart.goal_weight()
    return count

deduction Cyclic[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends Shared
    lexicon
        "whom" : next(Cat(O), next(Lce(Wh), end)) = word
        "whoever" : next(Cat(O), next(Again(Wh), end)) = word
        "mary" : next(Cat(D), end) = word
        "saw" : next(Sel(O), next(Sel(D), next(Cat(V), end))) = word
        "that" : next(Sel(V), next(Lic(Wh), next(Cat(E), end))) = word
        "think" : next(Sel(E), next(Sel(D), next(Cat(V), end))) = word
        "do" : next(Sel(V), next(Lic(Wh), next(Cat(S), end))) = word
        "you" : next(Cat(D), end) = word

program cyclic : Word -> Count
    let chart = parse(Cyclic, sentence)
    score count = chart.goal_weight()
    return count
```

## A persistent licensor

*Sees* takes the object *whom* and the subject *who*, which both enter the store, and the persistent
licensor of *Q* is an occurrence of both and lands them in either order. The
ordinary licensor of *q* would be an occurrence of both, which its count of
exactly one excludes, and it attracts a single *whom*. A persistent licensor
with no mover in its store has no occurrence.

```qvr
test "a persistent licensor attracts every mover and an ordinary one exactly one" [numbers=float64, fuel=60000000] =
    expect fronting(sentence=["who", "whom", "Q", "sees"]) == 1 within 1e-9
    expect fronting(sentence=["who", "whom", "q", "sees"]) == 0 within 1e-9
    expect fronting(sentence=["Q", "mary", "sees", "him"]) == 0 within 1e-9
```

## A persistent licensee

*Whoever* is first attracted by *that*, its ordinary occurrence, and stays
active for ${-}\mathit{wh}$; *do* is then its extended occurrence and the
last, where it is pronounced. The ordinary *whom* is attracted by *that* alone
and cannot be pronounced at the front of the main clause, and *whoever* cannot
be pronounced at the embedded licensor either, since *do* would attract it
again.

```qvr
test "a persistent licensee is attracted by every licensor on its way and pronounced at the last" [numbers=float64, fuel=60000000] =
    expect cyclic(sentence=["whoever", "do", "you", "think", "that", "mary", "saw"]) == 1 within 1e-9
    expect cyclic(sentence=["do", "you", "think", "whoever", "that", "mary", "saw"]) == 0 within 1e-9
```

With a second embedded clause, the higher *that* is an extended occurrence
below the last, and *whoever* waits there to be pronounced at *do*: *whoever do
you think that you think that mary saw* has one derivation.

## The bounds of an extended occurrence

A licensor of ${-}f$ above a persistent mover's occurrence is an extended
occurrence of that mover until the mover meets its next occurrence or a lower
occurrence of another mover's ${-}f$. Two strings of the grammar `Bounds`
below each place an ordinary wh phrase *who* at such a licensor, and neither
has a derivation.

1. *x* is attracted by *that* and pronounced there, and *who* is then attracted
   by *dw*. Since *dw* is also an extended occurrence of *x*, which must be
   pronounced at its last occurrence, *who dw x that saw* is rejected. The
   chart records the landing of *x* with a `landed` entry that no licensor of
   ${-}\mathit{wh}$ can read. With *dv*, which takes no specifier, *x* is
   pronounced at its last occurrence, and *x dv that saw* has one derivation.
2. *xt* has the persistent ${-}\mathit{wh}$ and then ${-}\mathit{top}$. The
   ordinary licensor of *do* is an occurrence of *who* and an extended
   occurrence of *xt*, and its count of exactly one excludes *xt who do that
   saw*. *xt dt that saw*, with a topic licensor alone above *that*, has one
   derivation.

```qvr
deduction Bounds[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends Shared
    atoms Top
    lexicon
        "x" : next(Cat(O), next(Again(Wh), end)) = word
        "xt" : next(Cat(O), next(Again(Wh), next(Lce(Top), end))) = word
        "who" : next(Cat(D), next(Lce(Wh), end)) = word
        "saw" : next(Sel(O), next(Cat(V), end)) = word
        "that" : next(Sel(V), next(Lic(Wh), next(Cat(E), end))) = word
        "dv" : next(Sel(E), next(Lic(Wh), next(Cat(S), end))) = word
        "dw" : next(Sel(E), next(Sel(D), next(Lic(Wh), next(Cat(S), end)))) = word
        "dt" : next(Sel(E), next(Lic(Top), next(Cat(S), end))) = word
        "do" : next(Sel(E), next(Sel(D), next(Lic(Wh), next(Lic(Top), next(Cat(S), end))))) = word

program bounds : Word -> Count
    let chart = parse(Bounds, sentence)
    score count = chart.goal_weight()
    return count

test "a mover pronounced at its first occurrence blocks a higher occurrence of the same licensee" [numbers=float64, fuel=60000000] =
    expect bounds(sentence=["x", "dv", "that", "saw"]) == 1 within 1e-9
    expect bounds(sentence=["who", "dw", "x", "that", "saw"]) == 0 within 1e-9

test "an ordinary licensor counts an extended occurrence toward its one mover" [numbers=float64, fuel=60000000] =
    expect bounds(sentence=["xt", "dt", "that", "saw"]) == 1 within 1e-9
    expect bounds(sentence=["xt", "who", "do", "that", "saw"]) == 0 within 1e-9
```

## The same trees over dependencies

The function [`accepts`](../dependencies.qvr.md#the-root-condition) checks
Graf and Kostyszyn's conditions on dependency trees. Over the same lexicon,
it accepts the trees of the strings that the chart derives and rejects those
of the strings that it does not. A tree is written with the indices of its
words in the list `words` below.

```qvr
define words() : D.List[T.Entry] !{} =
    let subject = M.Cat("d", M.Lce("wh", M.End))
    let object = M.Cat("o", M.Lce("wh", M.End))
    let plain = M.Cat("d", M.End)
    let pronoun = M.Cat("o", M.End)
    let transitive = M.Sel(M.ByStatus, M.Separate, "o", M.Sel(M.ByStatus, M.Separate, "d", M.Cat("v", M.End)))
    let every = M.Sel(M.ByStatus, M.Separate, "v", M.All("wh", M.Cat("s", M.End)))
    let one = M.Sel(M.ByStatus, M.Separate, "v", M.Lic(M.Overt, "wh", M.Cat("s", M.End)))
    let persistent = M.Cat("o", M.Repeat("wh", M.End))
    let embedded = M.Sel(M.ByStatus, M.Separate, "v", M.Lic(M.Overt, "wh", M.Cat("e", M.End)))
    let think = M.Sel(M.ByStatus, M.Separate, "e", M.Sel(M.ByStatus, M.Separate, "d", M.Cat("v", M.End)))
    let first = D.Cons(T.Item("who", subject), D.Cons(T.Item("whom", object), D.Cons(T.Item("sees", transitive), D.Cons(T.Item("Q", every), D.Cons(T.Item("q", one), D.Cons(T.Item("mary", plain), D.Cons(T.Item("him", pronoun), D.Nil)))))))
    let second = D.Cons(T.Item("whoever", persistent), D.Cons(T.Item("saw", transitive), D.Cons(T.Item("that", embedded), D.Cons(T.Item("think", think), D.Cons(T.Item("do", one), D.Cons(T.Item("you", plain), D.Nil))))))
    D.append[T.Entry](first, second)

define clause(head : Int, object : Int, subject : Int) : Bool !{} =
    let lexicon <- words()
    G.accepts(lexicon, "s", G.Node(head, D.Cons(G.Node(2, D.Cons(G.Node(subject, D.Nil), D.Cons(G.Node(object, D.Nil), D.Nil))), D.Nil)))

define successive(mover : Int) : Bool !{} =
    let lexicon <- words()
    let lower = G.Node(8, D.Cons(G.Node(5, D.Nil), D.Cons(G.Node(mover, D.Nil), D.Nil)))
    let middle = G.Node(10, D.Cons(G.Node(12, D.Nil), D.Cons(G.Node(9, D.Cons(lower, D.Nil)), D.Nil)))
    G.accepts(lexicon, "s", G.Node(11, D.Cons(middle, D.Nil)))

test "the dependency trees agree with the chart" =
    expect clause(head=3, object=1, subject=0)
    expect not clause(head=4, object=1, subject=0)
    expect clause(head=4, object=1, subject=5)
    expect not clause(head=3, object=6, subject=5)
    expect successive(mover=7)
    expect not successive(mover=1)
```

## References

- Graf, T., & Kostyszyn, K. (2021). Multiple wh-movement is not special: The subregular complexity of persistent features in Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2021*, 275–285. [doi:10.7275/2dfv-v219](https://doi.org/10.7275/2dfv-v219)

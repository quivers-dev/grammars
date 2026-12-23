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
derivation, and the tests check the strings they list.

The fence below imports the signatures and declares the vocabulary object
`Word` and the object `Count` in which a count is returned.

```qvr
import mg.chart as C
import mg.chart.persistence as P
import std.semiring

object Word : FinSet 12
object Count : Real 1
```

## The grammar

The head *Q* attracts every phrase with ${-}\mathit{wh}$ through a persistent
licensor, and *q* through an ordinary one. *Who* and *whom* bear an ordinary
${-}\mathit{wh}$, and *whoever* a persistent one. The verbs *sees* and *saw*
take an object and a subject, *that* heads an embedded clause with an
ordinary licensor, *think* takes such a clause and a subject, and *do* heads a
main clause with an ordinary licensor.

```qvr
deduction Fronting[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends C.Structural, C.Transparent, P.Counting, P.Checking
    rule requested_goal : |- goal_category(S)
    atoms D, V, E, Wh, word
    lexicon
        "who" : next(Cat(D), next(Lce(Wh), end)) = word
        "whom" : next(Cat(D), next(Lce(Wh), end)) = word
        "mary" : next(Cat(D), end) = word
        "sees" : next(Sel(D), next(Sel(D), next(Cat(V), end))) = word
        "Q" : next(Sel(V), next(Every(Wh), next(Cat(S), end))) = word
        "q" : next(Sel(V), next(Lic(Wh), next(Cat(S), end))) = word
        "whoever" : next(Cat(D), next(Again(Wh), end)) = word
        "saw" : next(Sel(D), next(Sel(D), next(Cat(V), end))) = word
        "that" : next(Sel(V), next(Lic(Wh), next(Cat(E), end))) = word
        "think" : next(Sel(E), next(Sel(D), next(Cat(V), end))) = word
        "do" : next(Sel(V), next(Lic(Wh), next(Cat(S), end))) = word
        "you" : next(Cat(D), end) = word

program fronting : Word -> Count
    let chart = parse(Fronting, sentence)
    score count = chart.goal_weight()
    return count
```

## A persistent licensor

*Sees* takes *whom* and *who*, which both enter the store, and the persistent
licensor of *Q* is an occurrence of both and lands them in either order. The
ordinary licensor of *q* would be an occurrence of both, which its count of
exactly one excludes, and it attracts a single *whom*. A persistent licensor
with no mover in its store has no occurrence.

```qvr
test "a persistent licensor attracts every mover and an ordinary one exactly one" [numbers=float64, fuel=60000000] =
    expect fronting(sentence=["who", "whom", "Q", "sees"]) == 1 within 1e-9
    expect fronting(sentence=["whom", "who", "Q", "sees"]) == 1 within 1e-9
    expect fronting(sentence=["who", "whom", "q", "sees"]) == 0 within 1e-9
    expect fronting(sentence=["whom", "q", "mary", "sees"]) == 1 within 1e-9
    expect fronting(sentence=["Q", "mary", "sees", "mary"]) == 0 within 1e-9
```

## A persistent licensee

*Whoever* is first attracted by *that*, its ordinary occurrence, and stays
active for ${-}\mathit{wh}$; *do* is then its extended occurrence and the
last, where it is pronounced. The ordinary *who* is attracted by *that* alone
and cannot be pronounced at the front of the main clause, and *whoever* cannot
be pronounced at the embedded licensor either, since *do* would attract it
again.

```qvr
test "a persistent licensee is attracted by every licensor on its way and pronounced at the last" [numbers=float64, fuel=60000000] =
    expect fronting(sentence=["whoever", "do", "you", "think", "that", "mary", "saw"]) == 1 within 1e-9
    expect fronting(sentence=["who", "do", "you", "think", "that", "mary", "saw"]) == 0 within 1e-9
    expect fronting(sentence=["do", "you", "think", "whoever", "that", "mary", "saw"]) == 0 within 1e-9
```

## References

- Graf, T., & Kostyszyn, K. (2021). Multiple wh-movement is not special: The subregular complexity of persistent features in Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2021*, 275–285. [doi:10.7275/2dfv-v219](https://doi.org/10.7275/2dfv-v219)

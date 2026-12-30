---
title: "Amalgams and parasitic gaps in a chart"
description: "Schneider's Third Merge in a counting chart: bare pivots, a Horn amalgam on either side of its selector, extraction out of a pivot, and a parasitic gap, each with a counterpart that fails one requirement."
---

A chart grammar with [Third Merge](../chart/secondary.qvr.md) relates a
selector in the main clause to a pivot in a secondary root in three ways: a
bare pivot is selected directly, a pivot that stays in place inside a completed
clause is pronounced with that clause as an amalgam, and a pivot that moves is
linked to its host, which the main clause reintroduces before the pivot
finishes moving. This example counts the derivations of strings of each kind,
following [Schneider (2023, §3)](https://doi.org/10.7275/vdc6-2286), and
of counterparts in which one requirement fails. The words are placeholders
chosen to make the order of the output legible. The tests below check some of
the strings named on this page, and a separate check in
`checks/test_mg_third_merge.py` compares every one of them with an independent
recognizer.

`Word` indexes the vocabulary, and `Count` holds the number of derivations.

```qvr
import mg.chart as C
import mg.chart.secondary as Third
import std.semiring

object Word : FinSet 24
object Count : Real 1
```

## The grammars

Every nominal that a $\#n$ selector can reach bears ${\neq}n$ after its category,
as Schneider assumes. Nominals and clauses can host a moving pivot, and the
clause category $s$ is the goal. Each section below declares its own grammar
over the words it tests, with the order of selection `Structural`,
transparent specifiers, and the Shortest Move Constraint. Each grammar has a
program of the same name in lower case that counts the derivations of a
sentence.

```qvr
deduction signature Shared
    extends C.Structural, C.Transparent, C.Shortest, C.Movement, Third.Hiding, Third.Connection, Third.Reintroduction
    atoms N, D, Tn, Pp, Case, Wh, word
    rule requested_goal : |- goal_category(S)
    rule nominal_host : |- root_category(N)
    rule clausal_host : |- root_category(S)
```

## Bare pivots

A pivot on which no secondary root has grown is selected like an ordinary
argument (3merge-1), or stored and attracted when it has a licensee
(3merge-3). A nominal without ${\neq}n$ cannot be reached by $\#n$, and neither can
an argument of another category.

```qvr
deduction Bare[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends Shared
    lexicon
        "adores" : next(Seek(N), next(Cat(S), end)) = word
        "adoresk" : next(Seek(N), next(Lic(Case), next(Cat(S), end))) = word
        "cats" : next(Cat(N), next(Pivot(N), end)) = word
        "catsk" : next(Cat(N), next(Pivot(N), next(Lce(Case), end))) = word
        "dogs" : next(Cat(N), end) = word
        "mice" : next(Cat(D), end) = word

program bare : Word -> Count
    let chart = parse(Bare, sentence)
    score count = chart.goal_weight()
    return count
```

The test counts one derivation of *adores cats*, in which the selector takes the bare pivot as its complement.

```qvr
test "a third selector takes a bare pivot as an ordinary argument" [numbers=float64, fuel=60000000] =
    expect bare(sentence=["adores", "cats"]) == 1 within 1e-9
```

## A stationary pivot

*Was* hides *cats* by Merge4 and grows the secondary root *I think it was*,
which is complete at category $s$ but cannot be accepted while it holds the
pivot. A lexical $\#n$ selector takes the clause and its pivot as one
complement, *adores I think it was cats* (3merge-1′), and a derived one takes
them as its specifier, *I think it was cats chase mice* (3merge-2′). A
secondary root of category $t$ does not dock.

```qvr
deduction Amalgam[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends Shared
    lexicon
        "adores" : next(Seek(N), next(Cat(S), end)) = word
        "I" : next(Cat(D), end) = word
        "think" : next(Sel(Tn), next(Sel(D), next(Cat(S), end))) = word
        "thinks" : next(Sel(Tn), next(Sel(D), next(Cat(Tn), end))) = word
        "it" : next(Cat(D), end) = word
        "was" : next(Sel(N), next(Sel(D), next(Cat(Tn), end))) = word
        "cats" : next(Cat(N), next(Pivot(N), end)) = word
        "chase" : next(Sel(D), next(Seek(N), next(Cat(S), end))) = word
        "mice" : next(Cat(D), end) = word

program amalgam : Word -> Count
    let chart = parse(Amalgam, sentence)
    score count = chart.goal_weight()
    return count
```

The test counts one derivation of each amalgam, and none when *thinks* gives the secondary root the category $t$.

```qvr
test "a complete secondary clause docks with its pivot on either side of a selector" [numbers=float64, fuel=200000000] =
    expect amalgam(sentence=["adores", "I", "think", "it", "was", "cats"]) == 1 within 1e-9
    expect amalgam(sentence=["I", "think", "it", "was", "cats", "chase", "mice"]) == 1 within 1e-9
    expect amalgam(sentence=["adores", "I", "thinks", "it", "was", "cats"]) == 0 within 1e-9
```

## Extraction out of a pivot

The pivot *painting* contains the mover *ofwhom*. While the pivot is hidden,
its movers are hidden with it, and a wh licensor in the secondary root cannot
attract *ofwhom*. When *has* docks the completed clause, the pivot's movers
join its store, and its licensor attracts *ofwhom* into the main root.

```qvr
deduction Extraction[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends Shared
    lexicon
        "ofwhom" : next(Cat(Pp), next(Lce(Wh), end)) = word
        "has" : next(Seek(N), next(Lic(Wh), next(Cat(S), end))) = word
        "I" : next(Cat(D), end) = word
        "think" : next(Sel(Tn), next(Sel(D), next(Cat(S), end))) = word
        "thinkwh" : next(Sel(Tn), next(Sel(D), next(Lic(Wh), next(Cat(S), end)))) = word
        "it" : next(Cat(D), end) = word
        "was" : next(Sel(N), next(Sel(D), next(Cat(Tn), end))) = word
        "painting" : next(Sel(Pp), next(Cat(N), next(Pivot(N), end))) = word

program extraction : Word -> Count
    let chart = parse(Extraction, sentence)
    score count = chart.goal_weight()
    return count
```

The test counts one derivation when *has* attracts *ofwhom* into the main root, and none when the secondary root holds the wh licensor of *thinkwh*.

```qvr
test "only a licensor of the main root attracts out of a hidden pivot" [numbers=float64, fuel=200000000] =
    expect extraction(sentence=["ofwhom", "has", "I", "think", "it", "was", "painting"]) == 1 within 1e-9
    expect extraction(sentence=["ofwhom", "has", "I", "thinkwh", "it", "was", "painting"]) == 0 within 1e-9
```

## A parasitic gap

The host *H* hides the pivot *W*, whose licensees are ${-}\mathit{case}\
{-}\mathit{wh}$. *V* links them (3merge-4), checks *case* on the bound pivot
(move3), reintroduces *H* with its selector for $s$ (chain-merge1), and
attracts the released pivot with ${+}\mathit{wh}$, which gives *W H V*. A
nominal host *Hn* is linked and reintroduced in the same way by *Vn*, which
selects $n$. A host of category $d$ cannot be linked, a pivot whose only licensee is *case* would
have to finish moving while bound, and a selector for $n$ does not reintroduce
a clausal host.

```qvr
deduction Gap[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends Shared
    lexicon
        "W" : next(Cat(N), next(Pivot(N), next(Lce(Case), next(Lce(Wh), end)))) = word
        "Wk" : next(Cat(N), next(Pivot(N), next(Lce(Case), end))) = word
        "H" : next(Sel(N), next(Cat(S), end)) = word
        "Hd" : next(Sel(N), next(Cat(D), end)) = word
        "Hn" : next(Sel(N), next(Cat(N), end)) = word
        "V" : next(Seek(N), next(Lic(Case), next(Sel(S), next(Lic(Wh), next(Cat(S), end))))) = word
        "Vd" : next(Seek(N), next(Lic(Case), next(Sel(D), next(Lic(Wh), next(Cat(S), end))))) = word
        "Vn" : next(Seek(N), next(Lic(Case), next(Sel(N), next(Lic(Wh), next(Cat(S), end))))) = word

program gap : Word -> Count
    let chart = parse(Gap, sentence)
    score count = chart.goal_weight()
    return count
```

The test counts one derivation of *W H V*, and none with the host *Hd* of category $d$ or with the pivot *Wk*, whose only licensee is *case*.

```qvr
test "a bound pivot moves once before its host is reintroduced" [numbers=float64, fuel=60000000] =
    expect gap(sentence=["W", "H", "V"]) == 1 within 1e-9
    expect gap(sentence=["W", "Hd", "Vd"]) == 0 within 1e-9
    expect gap(sentence=["Wk", "H", "V"]) == 0 within 1e-9
```

## References

- Schneider, J. (2023). A third structure building operation for Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2023*, 6–14. [doi:10.7275/vdc6-2286](https://doi.org/10.7275/vdc6-2286)

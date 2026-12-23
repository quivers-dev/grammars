---
title: "Adjective order in a chart"
description: "Fowlie's grammar of strictly ordered prenominal adjectives and an unordered prepositional phrase, stated with the ordered adjunction signature and counted in a chart."
---

A chart grammar with [ordered adjunction](../chart/ordered.qvr.md) derives
modifiers in the order that a partial order on categories allows and no other.
This example states the grammar of
[Fowlie (2013, §5.1)](https://aclanthology.org/W13-3002/) and counts the
derivations of her examples, then gives the host and the modifier licensees of
their own. Each test checks the strings it lists.

The fence below imports the signatures and declares the vocabulary object
`Word` and the object `Count` in which a count is returned.

```qvr
import mg.chart as C
import mg.chart.ordered as O
import std.semiring

object Word : FinSet 10
object Count : Real 1
```

## Fowlie's grammar

Fowlie's set of categories is $\{D, S, G, M, N, P, C, T, V\}$, ordered by
$D \geq S \geq G \geq M \geq N$ and $C \geq T \geq V$, with $P$ incomparable to
every other category, and the adjuncts of $N$ are $S$, $G$, $M$, $P$, and $C$.
Her lexicon is

$$
\textit{bad} :: [G, G]
\quad
\textit{big} :: [S, S]
\quad
\textit{the} :: {=}N\,[D, D]
\quad
\textit{wolf} :: [N, N]
\quad
\textit{woods} :: [N, N]
\quad
\textit{in} :: {=}D\,[P, P]
$$

The grammar below writes the size category $S$ as `Size` and the goodness
category $G$ as `Good`, since `S` is the start atom of the
[shared chart](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar.qvr.md).
It states the nominal part of Fowlie's order, which is all that her examples
use: the fifteen pairs of $\geq$ on the chain $D \geq S \geq G \geq M \geq N$,
reflexive pairs included, the pair $P \geq P$, and the incomparability of $P$
with each nominal category in both directions. The clausal categories $C$,
$T$, and $V$ have no lexical items here and are left out. The goal category is
$D$, and the order of selection is head-initial.

```qvr
deduction Fowlie[W = std.semiring.Counting] : Word -> Word [start=D, tolerance=0.0]
    extends C.HeadInitial, C.Transparent, C.Shortest, O.Ordered
    rule requested_goal : |- goal_category(D)
    atoms D, Size, Good, M, N, P, word
    rule d_above_d : |- above(D, D)
    rule d_above_size : |- above(D, Size)
    rule d_above_good : |- above(D, Good)
    rule d_above_m : |- above(D, M)
    rule d_above_n : |- above(D, N)
    rule size_above_size : |- above(Size, Size)
    rule size_above_good : |- above(Size, Good)
    rule size_above_m : |- above(Size, M)
    rule size_above_n : |- above(Size, N)
    rule good_above_good : |- above(Good, Good)
    rule good_above_m : |- above(Good, M)
    rule good_above_n : |- above(Good, N)
    rule m_above_m : |- above(M, M)
    rule m_above_n : |- above(M, N)
    rule n_above_n : |- above(N, N)
    rule p_above_p : |- above(P, P)
    rule d_apart_p : |- apart(D, P)
    rule p_apart_d : |- apart(P, D)
    rule size_apart_p : |- apart(Size, P)
    rule p_apart_size : |- apart(P, Size)
    rule good_apart_p : |- apart(Good, P)
    rule p_apart_good : |- apart(P, Good)
    rule m_apart_p : |- apart(M, P)
    rule p_apart_m : |- apart(P, M)
    rule n_apart_p : |- apart(N, P)
    rule p_apart_n : |- apart(P, N)
    rule size_adjoins_n : |- adjoins(Size, N)
    rule good_adjoins_n : |- adjoins(Good, N)
    rule m_adjoins_n : |- adjoins(M, N)
    rule p_adjoins_n : |- adjoins(P, N)
    lexicon
        "bad" : next(Pair(Good, Good), end) = word
        "big" : next(Pair(Size, Size), end) = word
        "the" : next(Sel(N), next(Pair(D, D), end)) = word
        "wolf" : next(Pair(N, N), end) = word
        "woods" : next(Pair(N, N), end) = word
        "in" : next(Sel(D), next(Pair(P, P), end)) = word
        "near" : next(Pair(P, P), next(Sel(D), end)) = word

program fowlie : Word -> Count
    let chart = parse(Fowlie, sentence)
    score count = chart.goal_weight()
    return count
```

## Strictly ordered adjectives and an unordered phrase

*The big bad wolf* has one derivation (Fowlie's Figure 7): *bad* adjoins to
*wolf* and raises the level to $G$, and *big*, at $S \geq G$, adjoins above
it. *The bad big wolf* has none (her Figure 8), since once *big* has raised the
level to $S$, the lower *bad* cannot adjoin. *The wolf in the woods* has one:
$P$ is incomparable with $N$, so the phrase *in the woods* adjoins on the
right and leaves the level at $N$.

*The big wolf in the woods* has two derivations, one in which the
prepositional phrase adjoins before *big* and one in which it adjoins after,
since an incomparable modifier leaves the level as it is. For the same reason
*the bad big wolf in the woods* still has none. The entry *near* bears its
selector after its category pair, so it selects its object only after it has
adjoined, as Fowlie's $\alpha$ allows, and *the wolf near the woods* has one
derivation.

```qvr
test "adjectives attach in the order of the hierarchy and an incomparable phrase anywhere on the right" [numbers=float64, fuel=60000000] =
    expect fowlie(sentence=["the", "big", "bad", "wolf"]) == 1 within 1e-9
    expect fowlie(sentence=["the", "bad", "big", "wolf"]) == 0 within 1e-9
    expect fowlie(sentence=["the", "wolf", "in", "the", "woods"]) == 1 within 1e-9
    expect fowlie(sentence=["the", "big", "wolf", "in", "the", "woods"]) == 2 within 1e-9
    expect fowlie(sentence=["the", "bad", "big", "wolf", "in", "the", "woods"]) == 0 within 1e-9
    expect fowlie(sentence=["the", "wolf", "near", "the", "woods"]) == 1 within 1e-9
```

## A host or a modifier that moves

When the host still has licensees, Fowlie's third case puts it in the store
and makes the modifier the head; when the modifier has them, her fourth case
stores the modifier and keeps the host as the head. The grammar below adds a
clausal head *c* that attracts a wh phrase, a host *wolfwh* with the licensee
${-}\mathit{wh}$, and a modifier *badwh* with the same licensee. In
*wolfwh c the bad*, the host has left its modifier behind, and in
*badwh c the wolf*, the modifier has left its host. Neither string is derived
with the mover in place.

```qvr
deduction Moving[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends C.Structural, C.Transparent, C.Shortest, C.Movement, O.Ordered
    rule requested_goal : |- goal_category(S)
    atoms D, N, Good, Wh, word
    rule good_order : |- above(Good, N)
    rule good_self : |- above(Good, Good)
    rule noun_self : |- above(N, N)
    rule good_modifies : |- adjoins(Good, N)
    lexicon
        "the" : next(Sel(N), next(Pair(D, D), end)) = word
        "wolf" : next(Pair(N, N), end) = word
        "bad" : next(Pair(Good, Good), end) = word
        "wolfwh" : next(Pair(N, N), next(Lce(Wh), end)) = word
        "badwh" : next(Pair(Good, Good), next(Lce(Wh), end)) = word
        "c" : next(Sel(D), next(Lic(Wh), next(Cat(S), end))) = word

program moving : Word -> Count
    let chart = parse(Moving, sentence)
    score count = chart.goal_weight()
    return count

test "a host or a modifier with a licensee moves and leaves the other in place" [numbers=float64, fuel=60000000] =
    expect moving(sentence=["wolfwh", "c", "the", "bad"]) == 1 within 1e-9
    expect moving(sentence=["c", "the", "bad", "wolfwh"]) == 0 within 1e-9
    expect moving(sentence=["badwh", "c", "the", "wolf"]) == 1 within 1e-9
    expect moving(sentence=["c", "the", "badwh", "wolf"]) == 0 within 1e-9
```

## References

- Fowlie, M. (2013). Order and optionality: Minimalist Grammars with adjunction. *Proceedings of the 13th Meeting on the Mathematics of Language (MoL 13)*, 12–20. [aclanthology.org/W13-3002](https://aclanthology.org/W13-3002/)

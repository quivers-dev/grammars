---
title: "Ordered adjunction in the chart"
description: "A chart signature for Fowlie's minimalist grammars with adjunction, in which category pairs record the last comparable modifier and a partial order decides which modifier may attach next."
---

Adjectives and adverbs attach in a fixed relative order, as in *the big bad
wolf* against *the bad big wolf*, and a chart grammar must enforce that order
without making the modifiers arguments. In the minimalist grammars with
adjunction of [Fowlie (2013, §5)](https://aclanthology.org/W13-3002/), every
category is a pair $[X, Y]$: Merge reads only the first element $X$, and the
second element $Y$ records the category of the last modifier that changed the
level of the phrase. A partial order $\geq$ on categories and a relation
$\mathrm{ad}$, which says which categories may modify which, decide whether a
modifier may attach. This module states Fowlie's operations as rules over the
items of [the chart](../chart.qvr.md). The [function
`ordered`](../adjunction.qvr.md#the-partial-order) states the same proposal
over chains.

The module imports the chart signatures as `C`.

```qvr
import mg.chart as C
```

## Category pairs

A category pair $[X, Z]$ is the feature `Pair(X, Z)`. A lexical item of
category $X$ is written with the pair $[X, X]$, so that *wolf* is
`next(Pair(N, N), end)`. Merge treats `Pair(F, Z)` exactly as it treats
`Cat(F)` ([Fowlie, 2013, Definition 5.4](https://aclanthology.org/W13-3002/)):
the three rules below give a pair the same `argument` items that `complement`,
`specifier`, and `island_specifier` give a category, and the level $Z$ plays no
part. A completed phrase of a goal category $c$ is accepted at a level $Z$
only when $Z \geq c$, which is Fowlie's condition on the types $[c, x]$ of
complete sentences (Definition 5.1).

The grammar supplies the two relations as premise-free rules:
$\mathrm{adjoins}(W, Y)$ when $W \in \mathrm{ad}(Y)$, $\mathrm{above}(W, Z)$
when $W \geq Z$, and $\mathrm{apart}(W, Z)$ when $W$ and $Z$ are
incomparable. Since the rules read `above` and `apart` as given, the grammar
must state $\geq$ as a partial order, reflexive pairs included, and `apart`
as its incomparable pairs. A pair that is in neither relation is one with
$W < Z$, at which adjunction is undefined.

## Adjunction

Fowlie's Adjoin (Definition 5.3) combines a modifier with features
$[W, X]\,\alpha\,\gamma$, where $\alpha$ is a sequence of selectors and
licensors and $\gamma$ a sequence of licensees, with a host whose features are
$[Y, Z]\,\beta$, where $\beta$ is a sequence of licensees, when
$W \in \mathrm{ad}(Y)$. The result has the features $\alpha\,C$, where $C$ is
$[Y, W]$ if $W \geq Z$ and $[Y, Z]$ if $W$ and $Z$ are incomparable
(Definition 5.2). The modifier's selectors and licensors $\alpha$ thus apply
to the phrase that adjunction builds. Of the five cases of Definition 5.3,
this module states the first four, in which the result has a pronounced head:

1. $\gamma = \beta = \epsilon$ and $W \geq Z$: the modifier precedes the host,
   and the level becomes $W$;
2. $\gamma = \beta = \epsilon$ and $W$ and $Z$ are incomparable: the modifier
   follows the host, and the level stays $Z$;
3. $\gamma = \epsilon$ and $\beta \neq \epsilon$: the host enters the store
   with its licensees $\beta$, and the modifier is the head;
4. $\gamma \neq \epsilon$ and $\beta = \epsilon$: the modifier enters the store
   with its licensees $\gamma$, and the host is the head.

In the last two cases the level condition is $W \not< Z$, that is, $W \geq Z$
or $W$ and $Z$ incomparable, and each case thus has one rule for each. As in
Merge, a mover that adjunction creates goes in front of the head's store, and
the two stores are combined by the same `pool`, so that the [Shortest Move
Constraint](../chart.qvr.md#items-and-stores) applies. Fowlie's fifth case,
where both the modifier and the host still have licensees, is stated by the
signature `EmptyHead` below.

The rules read the modifier in two passes. The first, `assemble`, collects
$\alpha$ in reverse order and stops at the first licensee or at the end of the
sequence, giving an `adjunct` item that records $W$, the reversed $\alpha$,
and $\gamma$. An adjunction rule then pairs the adjunct with a host, and
`unwind` moves the reversed $\alpha$ onto the front of $C$, so that the
result's features are $\alpha\,C$ in their original order:

$$
\frac{\mathrm{adjunct}(i, h, W, \alpha^{R}, \epsilon, \mu) \qquad [\,h, j\,]\ [Y, Z];\ \nu \qquad \mathrm{adjoins}(W, Y) \qquad \mathrm{above}(W, Z)}
     {[\,i, j\,]^{\mathrm{derived}}\ \alpha\,[Y, W];\ \mu \sqcup \nu}\ \texttt{adjoin\_ordered}
$$

Each step of both passes is determined by the item it reads, so every
adjunction has one derivation for each choice of its premises.

```qvr
#! Fowlie's minimalist grammars with adjunction: category pairs whose second
#! element records the last comparable modifier, and Adjoin under a partial
#! order of categories.
export deduction signature Ordered
    extends C.Selection
    atoms Pair, adjoins, above, apart, assemble, adjunct, unwind
    rule pair_complement : state(I, J, Kind, next(Pair(F, Z), T), Ys) |- argument(I, J, simple, F, T, Ys)
    rule pair_specifier : state(I, J, Kind, next(Pair(F, Z), T), Ys), specifiers(transparent) |- argument(I, J, derived, F, T, Ys)
    rule pair_island_specifier : state(I, J, Kind, next(Pair(F, Z), T), nil), specifiers(island) |- argument(I, J, derived, F, T, nil)
    rule pair_accept : state(I, J, Kind, next(Pair(Goal, Z), end), nil), goal_category(Goal), above(Z, Goal) |- span(I, J, Goal)
    rule modify : state(I, J, Kind, next(Pair(W, X), A), Xs) |- assemble(I, J, W, end, A, Xs)
    rule assemble_select : assemble(I, J, W, Acc, next(Sel(F), A), Xs) |- assemble(I, J, W, next(Sel(F), Acc), A, Xs)
    rule assemble_left : assemble(I, J, W, Acc, next(LeftSel(F), A), Xs) |- assemble(I, J, W, next(LeftSel(F), Acc), A, Xs)
    rule assemble_right : assemble(I, J, W, Acc, next(RightSel(F), A), Xs) |- assemble(I, J, W, next(RightSel(F), Acc), A, Xs)
    rule assemble_license : assemble(I, J, W, Acc, next(Lic(F), A), Xs) |- assemble(I, J, W, next(Lic(F), Acc), A, Xs)
    rule assembled : assemble(I, J, W, Acc, end, Xs) |- adjunct(I, J, W, Acc, end, Xs)
    rule assembled_moving : assemble(I, J, W, Acc, next(Lce(G), T), Xs) |- adjunct(I, J, W, Acc, next(Lce(G), T), Xs)
    rule adjoin_ordered : adjunct(I, H, W, Acc, end, Xs), state(H, J, Host, next(Pair(Y, Z), end), Ys), adjoins(W, Y), above(W, Z) |- unwind(I, J, Acc, next(Pair(Y, W), end), Xs, Ys)
    rule adjoin_unordered : state(I, H, Host, next(Pair(Y, Z), end), Ys), adjunct(H, J, W, Acc, end, Xs), adjoins(W, Y), apart(W, Z) |- unwind(I, J, Acc, next(Pair(Y, Z), end), Xs, Ys)
    rule host_moves_ordered : adjunct(I, J, W, Acc, end, Xs), state(K, L, Host, next(Pair(Y, Z), next(Lce(G), T)), Ys), adjoins(W, Y), above(W, Z) |- unwind(I, J, Acc, next(Pair(Y, W), end), hold(K, L, pending, G, T, Xs), Ys)
    rule host_moves_unordered : adjunct(I, J, W, Acc, end, Xs), state(K, L, Host, next(Pair(Y, Z), next(Lce(G), T)), Ys), adjoins(W, Y), apart(W, Z) |- unwind(I, J, Acc, next(Pair(Y, Z), end), hold(K, L, pending, G, T, Xs), Ys)
    rule adjunct_moves_ordered : adjunct(K, L, W, Acc, next(Lce(G), T), Xs), state(I, J, Host, next(Pair(Y, Z), end), Ys), adjoins(W, Y), above(W, Z) |- unwind(I, J, Acc, next(Pair(Y, W), end), hold(K, L, pending, G, T, Ys), Xs)
    rule adjunct_moves_unordered : adjunct(K, L, W, Acc, next(Lce(G), T), Xs), state(I, J, Host, next(Pair(Y, Z), end), Ys), adjoins(W, Y), apart(W, Z) |- unwind(I, J, Acc, next(Pair(Y, Z), end), hold(K, L, pending, G, T, Ys), Xs)
    rule unwind_step : unwind(I, J, next(F, Acc), Built, Xs, Ys) |- unwind(I, J, Acc, next(F, Built), Xs, Ys)
    rule unwound : unwind(I, J, end, Built, Xs, Ys) |- pool(I, J, Built, join, Xs, Ys)
```

## An empty head

In Fowlie's fifth case both the modifier and the host still have licensees,
so both enter the store, and the result $\langle \epsilon, \alpha C \rangle$
has an empty head:

$$
\frac{\langle s, [W, X]\,\alpha\gamma \rangle :: \mu \qquad \langle t, [Y, Z]\,\beta \rangle :: \nu}
     {\langle \epsilon, \alpha C \rangle :: \langle s, \gamma \rangle :: \langle t, \beta \rangle :: \mu \cdot \nu}
\quad \gamma, \beta \neq \epsilon,\ W \not< Z
$$

Every other item of the chart has its head at an interval of the input. An
empty head has no position until it combines with something pronounced, and
the chart records it at the interval $[-1, -1]$, which no word occupies. The
rules of the base chart combine adjacent intervals, so they combine an
unplaced item only with another unplaced one, and the result is again
unplaced, as it should be, since its head is still empty. The rules below
place an unplaced item when it combines with a placed one: an unplaced
argument or host sits at the edge of the selector or the modifier next to it,
an unplaced selector or modifier at the edge of its argument or host, and an
unplaced head that a mover lands in front of at the mover's right edge. Each
placing rule requires its partner to be placed, so that two unplaced items are
combined by the base rule alone.

```qvr
#! Fowlie's fifth case: when both the modifier and the host move, the result has
#! an empty head, which is placed when it combines with a pronounced item.
export deduction signature EmptyHead
    extends Ordered, C.Movement
    rule both_move_ordered : adjunct(K, L, W, Acc, next(Lce(G), T), Xs), state(U, V, Host, next(Pair(Y, Z), next(Lce(G2), T2)), Ys), adjoins(W, Y), above(W, Z) |- unwind(-1, -1, Acc, next(Pair(Y, W), end), hold(K, L, pending, G, T, hold(U, V, pending, G2, T2, Xs)), Ys)
    rule both_move_unordered : adjunct(K, L, W, Acc, next(Lce(G), T), Xs), state(U, V, Host, next(Pair(Y, Z), next(Lce(G2), T2)), Ys), adjoins(W, Y), apart(W, Z) |- unwind(-1, -1, Acc, next(Pair(Y, Z), end), hold(K, L, pending, G, T, hold(U, V, pending, G2, T2, Xs)), Ys)
    rule place_complement_right : selects(I, Edge, Kind, right, F, R, Xs), argument(-1, -1, Kind, F, end, Ys) |- pool(I, Edge, R, join, Xs, Ys) when Edge != -1
    rule place_complement_left : selects(Edge, J, Kind, left, F, R, Xs), argument(-1, -1, Kind, F, end, Ys) |- pool(Edge, J, R, join, Xs, Ys) when Edge != -1
    rule place_selector_right : selects(-1, -1, Kind, right, F, R, Xs), argument(Edge, J, Kind, F, end, Ys) |- pool(Edge, J, R, join, Xs, Ys) when Edge != -1
    rule place_selector_left : selects(-1, -1, Kind, left, F, R, Xs), argument(I, Edge, Kind, F, end, Ys) |- pool(I, Edge, R, join, Xs, Ys) when Edge != -1
    rule place_host_ordered : adjunct(I, Edge, W, Acc, end, Xs), state(-1, -1, Host, next(Pair(Y, Z), end), Ys), adjoins(W, Y), above(W, Z) |- unwind(I, Edge, Acc, next(Pair(Y, W), end), Xs, Ys) when Edge != -1
    rule place_modifier_ordered : adjunct(-1, -1, W, Acc, end, Xs), state(Edge, J, Host, next(Pair(Y, Z), end), Ys), adjoins(W, Y), above(W, Z) |- unwind(Edge, J, Acc, next(Pair(Y, W), end), Xs, Ys) when Edge != -1
    rule place_host_unordered : state(-1, -1, Host, next(Pair(Y, Z), end), Ys), adjunct(Edge, J, W, Acc, end, Xs), adjoins(W, Y), apart(W, Z) |- unwind(Edge, J, Acc, next(Pair(Y, Z), end), Xs, Ys) when Edge != -1
    rule place_modifier_unordered : state(I, Edge, Host, next(Pair(Y, Z), end), Ys), adjunct(-1, -1, W, Acc, end, Xs), adjoins(W, Y), apart(W, Z) |- unwind(I, Edge, Acc, next(Pair(Y, Z), end), Xs, Ys) when Edge != -1
    rule place_landing : found(-1, -1, overt, F, R, I, Edge, pending, end, Xs) |- state(I, Edge, derived, R, Xs) when Edge != -1
    rule place_mover : found(Edge, J, overt, F, R, -1, -1, pending, end, Xs) |- state(Edge, J, derived, R, Xs) when Edge != -1
```

The [ordered adjunction examples](../examples/ordered.qvr.md) derive Fowlie's
*the big bad wolf* and *wolf in the woods*, reject *the bad big wolf*, and
check the third, fourth, and fifth cases.

## References

- Fowlie, M. (2013). Order and optionality: Minimalist Grammars with adjunction. *Proceedings of the 13th Meeting on the Mathematics of Language (MoL 13)*, 12–20. [aclanthology.org/W13-3002](https://aclanthology.org/W13-3002/)

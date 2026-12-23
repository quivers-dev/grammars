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
empty head has no position until it combines with something pronounced, so
the chart marks its features as `unplaced(αC)` and gives it the interval
$[0, 0]$, which none of the rules below reads. No rule of the base chart reads
features that begin with `unplaced`, so the base rules leave such an item to
the rules below, except for the walks of the store, which carry the features
unread. The rules below restate, for an unplaced item, each step that a
result of adjunction can take: it selects with a selector of $\alpha$, attracts
with a licensor of $\alpha$, and is then an argument, a host, or a modifier
of category $C$. A step that combines it with a pronounced item places it at
the edge of that item: an unplaced argument or host sits at the edge of the
selector or the modifier next to it, an unplaced selector or modifier at the
edge of its argument or host, and an unplaced head that a mover lands in
front of at the mover's right edge. A step that combines it with another
unplaced item, or that stores what it combines with, leaves it unplaced.

```qvr
#! Fowlie's fifth case: when both the modifier and the host move, the result has
#! an empty head, which is placed when it combines with a pronounced item.
export deduction signature EmptyHead
    extends Ordered, C.Movement
    atoms unplaced, unplaced_unwind, unplaced_selects, unplaced_argument, unplaced_adjunct
    rule both_move_ordered : adjunct(K, L, W, Acc, next(Lce(G), T), Xs), state(U, V, Host, next(Pair(Y, Z), next(Lce(G2), T2)), Ys), adjoins(W, Y), above(W, Z) |- unplaced_unwind(Acc, next(Pair(Y, W), end), hold(K, L, pending, G, T, hold(U, V, pending, G2, T2, Xs)), Ys)
    rule both_move_unordered : adjunct(K, L, W, Acc, next(Lce(G), T), Xs), state(U, V, Host, next(Pair(Y, Z), next(Lce(G2), T2)), Ys), adjoins(W, Y), apart(W, Z) |- unplaced_unwind(Acc, next(Pair(Y, Z), end), hold(K, L, pending, G, T, hold(U, V, pending, G2, T2, Xs)), Ys)
    rule unplaced_step : unplaced_unwind(next(F, Acc), Built, Xs, Ys) |- unplaced_unwind(Acc, next(F, Built), Xs, Ys)
    rule unplaced_unwound : unplaced_unwind(end, Built, Xs, Ys) |- pool(0, 0, unplaced(Built), join, Xs, Ys)
    rule unplaced_select_by_status : state(0, 0, Kind, unplaced(next(Sel(F), R)), Xs), direction(Kind, by_status, Side) |- unplaced_selects(Kind, Side, F, R, Xs)
    rule unplaced_select_on_left : state(0, 0, Kind, unplaced(next(LeftSel(F), R)), Xs), direction(Kind, on_left, Side) |- unplaced_selects(Kind, Side, F, R, Xs)
    rule unplaced_select_on_right : state(0, 0, Kind, unplaced(next(RightSel(F), R)), Xs), direction(Kind, on_right, Side) |- unplaced_selects(Kind, Side, F, R, Xs)
    rule unplaced_complement : state(0, 0, Kind, unplaced(next(Pair(F, Z), end)), Ys) |- unplaced_argument(simple, F, Ys)
    rule unplaced_specifier : state(0, 0, Kind, unplaced(next(Pair(F, Z), end)), Ys), specifiers(transparent) |- unplaced_argument(derived, F, Ys)
    rule unplaced_island_specifier : state(0, 0, Kind, unplaced(next(Pair(F, Z), end)), nil), specifiers(island) |- unplaced_argument(derived, F, nil)
    rule place_selector : unplaced_selects(Kind, Side, F, R, Xs), argument(I, J, Kind, F, end, Ys) |- pool(I, J, R, join, Xs, Ys)
    rule unplaced_selects_moving : unplaced_selects(Kind, Side, F, R, Xs), moving(U, V, Kind, F, G, T, Ys) |- pool(0, 0, unplaced(R), join, hold(U, V, pending, G, T, Xs), Ys)
    rule unplaced_selects_unplaced : unplaced_selects(Kind, Side, F, R, Xs), unplaced_argument(Kind, F, Ys) |- pool(0, 0, unplaced(R), join, Xs, Ys)
    rule place_argument : selects(I, J, Kind, Side, F, R, Xs), unplaced_argument(Kind, F, Ys) |- pool(I, J, R, join, Xs, Ys)
    rule unplaced_attract : state(0, 0, derived, unplaced(next(Lic(F), R)), Xs) |- seek(0, 0, overt, F, unplaced(R), Xs, nil)
    rule place_landing : found(0, 0, overt, F, unplaced(R), I, J, pending, end, Xs) |- state(I, J, derived, R, Xs)
    rule unplaced_modify : state(0, 0, Kind, unplaced(next(Pair(W, X), end)), Xs) |- unplaced_adjunct(W, Xs)
    rule place_host_ordered : adjunct(I, J, W, Acc, end, Xs), state(0, 0, Host, unplaced(next(Pair(Y, Z), end)), Ys), adjoins(W, Y), above(W, Z) |- unwind(I, J, Acc, next(Pair(Y, W), end), Xs, Ys)
    rule place_host_unordered : state(0, 0, Host, unplaced(next(Pair(Y, Z), end)), Ys), adjunct(I, J, W, Acc, end, Xs), adjoins(W, Y), apart(W, Z) |- unwind(I, J, Acc, next(Pair(Y, Z), end), Xs, Ys)
    rule unplaced_host_adjunct_moves_ordered : adjunct(K, L, W, Acc, next(Lce(G), T), Xs), state(0, 0, Host, unplaced(next(Pair(Y, Z), end)), Ys), adjoins(W, Y), above(W, Z) |- unplaced_unwind(Acc, next(Pair(Y, W), end), hold(K, L, pending, G, T, Ys), Xs)
    rule unplaced_host_adjunct_moves_unordered : adjunct(K, L, W, Acc, next(Lce(G), T), Xs), state(0, 0, Host, unplaced(next(Pair(Y, Z), end)), Ys), adjoins(W, Y), apart(W, Z) |- unplaced_unwind(Acc, next(Pair(Y, Z), end), hold(K, L, pending, G, T, Ys), Xs)
    rule place_modifier_ordered : unplaced_adjunct(W, Xs), state(I, J, Host, next(Pair(Y, Z), end), Ys), adjoins(W, Y), above(W, Z) |- pool(I, J, next(Pair(Y, W), end), join, Xs, Ys)
    rule place_modifier_unordered : unplaced_adjunct(W, Xs), state(I, J, Host, next(Pair(Y, Z), end), Ys), adjoins(W, Y), apart(W, Z) |- pool(I, J, next(Pair(Y, Z), end), join, Xs, Ys)
    rule unplaced_modifier_host_moves_ordered : unplaced_adjunct(W, Xs), state(K, L, Host, next(Pair(Y, Z), next(Lce(G), T)), Ys), adjoins(W, Y), above(W, Z) |- pool(0, 0, unplaced(next(Pair(Y, W), end)), join, hold(K, L, pending, G, T, Xs), Ys)
    rule unplaced_modifier_host_moves_unordered : unplaced_adjunct(W, Xs), state(K, L, Host, next(Pair(Y, Z), next(Lce(G), T)), Ys), adjoins(W, Y), apart(W, Z) |- pool(0, 0, unplaced(next(Pair(Y, Z), end)), join, hold(K, L, pending, G, T, Xs), Ys)
    rule unplaced_both_ordered : unplaced_adjunct(W, Xs), state(0, 0, Host, unplaced(next(Pair(Y, Z), end)), Ys), adjoins(W, Y), above(W, Z) |- pool(0, 0, unplaced(next(Pair(Y, W), end)), join, Xs, Ys)
    rule unplaced_both_unordered : unplaced_adjunct(W, Xs), state(0, 0, Host, unplaced(next(Pair(Y, Z), end)), Ys), adjoins(W, Y), apart(W, Z) |- pool(0, 0, unplaced(next(Pair(Y, Z), end)), join, Xs, Ys)
    rule unplaced_accept : state(0, 0, Kind, unplaced(next(Pair(Goal, Z), end)), nil), goal_category(Goal), above(Z, Goal) |- span(0, 0, Goal)
```

An unplaced item has no licensee, since in Fowlie's fifth case both licensee
sequences go to the store and $C$ is a bare category pair, so no rule stores
an unplaced item as a mover. The base rule `move_final` would land a mover in
front of an unplaced head only if the mover ended at position 0, which a
pronounced mover never does, and `place_landing` lands it instead.

The [ordered adjunction examples](../examples/ordered.qvr.md) derive Fowlie's
*the big bad wolf* and *wolf in the woods*, reject *the bad big wolf*, and
check the third, fourth, and fifth cases.

## References

- Fowlie, M. (2013). Order and optionality: Minimalist Grammars with adjunction. *Proceedings of the 13th Meeting on the Mathematics of Language (MoL 13)*, 12–20. [aclanthology.org/W13-3002](https://aclanthology.org/W13-3002/)

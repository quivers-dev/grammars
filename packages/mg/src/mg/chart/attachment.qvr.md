---
title: "Adjuncts, conjuncts, incorporation, and hypotheses"
description: "Chart signatures for operations that are not driven by an ordinary selector: adjunction, coordination with shared movers, head movement, and missing expressions."
---

The rules of [the chart](../chart.qvr.md) check a selector against a category
and a licensor against a licensee. The operations in this module each leave
part of an item unchanged. An adjunct preserves the category of its host,
coordination keeps one copy of the movers that two conjuncts share, head
movement joins two heads while a complement stays in place, and a hypothesis
holds the place of an expression that a later filler supplies. All of them
build their stores with the same `pool` as Merge, and so the
[Shortest Move Constraint](../chart.qvr.md#items-and-stores) applies to every
store they build.

```qvr
import mg.chart as C
```

## Adjuncts

An adjunct checks its own feature and preserves the category of its host. For
an adjunct bearing `AdjLeft(f)` and nothing else,

$$
\frac{[\,i, h\,]\ \mathrm{adj}^{\mathrm{left}}(f);\ \epsilon \qquad [\,h, j\,]\ f\,\delta;\ \mu}
     {[\,i, j\,]^{\mathrm{derived}}\ f\,\delta;\ \mu}\ \texttt{left\_adjunct}
$$

and symmetrically on the right. The adjunct's store must be empty, so nothing
can be extracted from it, though an adjunct that bears a licensee of its own
enters the host's store as a whole by `moving_adjunct`.

```qvr
#! A modifier can move as a whole, though its internal movers cannot escape. The
#! host retains its category and remaining licensees.
export deduction signature AdjunctIsland
    extends C.Stores
    atoms AdjLeft, AdjRight, modifier
    rule left_adjunct : state(I, H, Kind, next(AdjLeft(F), end), nil), state(H, J, Host, next(Cat(F), T), Xs) |- state(I, J, derived, next(Cat(F), T), Xs)
    rule right_adjunct : state(H, J, Kind, next(AdjRight(F), end), nil), state(I, H, Host, next(Cat(F), T), Xs) |- state(I, J, derived, next(Cat(F), T), Xs)
    rule mobile_left : state(I, J, Kind, next(AdjLeft(F), next(Lce(G), R)), nil) |- modifier(I, J, F, G, R)
    rule mobile_right : state(I, J, Kind, next(AdjRight(F), next(Lce(G), R)), nil) |- modifier(I, J, F, G, R)
    rule moving_adjunct : modifier(U, V, F, G, R), state(I, J, Host, next(Cat(F), T), Xs) |- pool(I, J, next(Cat(F), T), join, Xs, hold(U, V, pending, G, R, nil))
```

## Conjuncts

Coordination requires that the two conjuncts have the same category and no
licensees, and that their stores hold the same movers. Writing
$\mu \approx \nu$ when $\nu$ is a permutation of $\mu$,

$$
\frac{[\,i, h\,]\ f;\ \mu \qquad \mathrm{span}(h, n, \mathrm{Conj}(f)) \qquad [\,n, j\,]\ f;\ \nu \qquad \mu \approx \nu}
     {[\,i, j\,]^{\mathrm{derived}}\ f;\ \mu}\ \texttt{paired}
$$

The rules decide $\mu \approx \nu$ by removing each entry of $\mu$ from $\nu$,
with a walk like that of Move, until both are empty. Two entries correspond
only if they agree in interval, pronunciation, and features. Agreement in
interval means that the two gaps correspond to one occurrence of the filler in
the input, which is the across-the-board configuration tested in
[a single wh phrase for two gaps](../examples/charts.qvr.md#a-single-wh-phrase-for-two-gaps).
The result keeps one copy of each mover. Under the SMC, no two entries of $\nu$
expose the same licensee, and so each entry of $\mu$ has at most one partner
and the correspondence has at most one derivation. The
[chain operations for coordination](../coordination.qvr.md), which have no
intervals to compare, identify chains on the basis of their features alone.

```qvr
#! Coordinate saturated phrases whose stores hold the same pending movers at
#! the same intervals, keeping one copy of each.
export deduction signature Coordination
    extends C.Stores
    atoms Conj, pairing, locate, unlocate
    rule conjoin : state(I, H, X, next(Cat(F), end), Xs), span(H, N, Conj(F)), state(N, J, Y, next(Cat(F), end), Ys) |- pairing(I, J, F, Xs, Xs, Ys)
    rule paired : pairing(I, J, F, Xs, nil, nil) |- state(I, J, derived, next(Cat(F), end), Xs)
    rule share : pairing(I, J, F, Xs, hold(K, L, pending, G, T, Rest), Ys) |- locate(I, J, F, Xs, Rest, K, L, pending, G, T, Ys, nil)
    rule locate_skip : locate(I, J, F, Xs, Rest, K, L, P, G, T, hold(A, B, Q, H, U, Ys), Zs) |- locate(I, J, F, Xs, Rest, K, L, P, G, T, Ys, hold(A, B, Q, H, U, Zs)) when G != H
    rule locate_match : locate(I, J, F, Xs, Rest, K, L, P, G, T, hold(K, L, P, G, T, Ys), Zs) |- unlocate(I, J, F, Xs, Rest, Zs, Ys)
    rule unlocate_step : unlocate(I, J, F, Xs, Rest, hold(A, B, Q, H, U, Zs), Ys) |- unlocate(I, J, F, Xs, Rest, Zs, hold(A, B, Q, H, U, Ys))
    rule unlocated : unlocate(I, J, F, Xs, Rest, nil, Ys) |- pairing(I, J, F, Xs, Rest, Ys)
```

## The domain of head movement

A selector marked `Prefix` or `Suffix` incorporates the head of its argument.
The signature covers two cases. In the first, the argument is a lexical head,
and the two heads form one interval. In the second, the argument is a lexical
head that has taken one saturated complement on its right. The `split`
judgment keeps the intervals of that head and its complement distinct, so that
the head can prefix or suffix the higher head while the complement stays in
place:

$$
\frac{[\,h, k\,]^{\mathrm{simple}}\ \mathrm{Prefix}(g)\,\gamma;\ \epsilon \qquad \mathrm{split}([i, h], [k, j], g, \mu)}
     {[\,i, j\,]^{\mathrm{derived}}\ \gamma;\ \mu}\ \texttt{prefix\_phrase}
$$

where $\mathrm{split}([i, h], [k, j], g, \mu)$ holds when a lexical head of
category $g$ that selects on the right occupies $[i, h]$ and its complement,
with store $\mu$, occupies $[k, j]$. The incorporated head thus precedes the
higher head at $[h, k]$, and the stranded complement follows it. For
incorporation out of a more deeply embedded phrase, use
[`merge`](../operations.qvr.md#merge), which keeps the head of every expression
separate from its dependents.

```qvr
#! A bare lexical X or an X with a single saturated complement can incorporate.
#! In the latter case the complement stays in place.
export deduction signature Incorporation
    extends C.Selection
    atoms Prefix, Suffix, split
    rule prefix_word : state(H, J, simple, next(Prefix(F), R), nil), state(I, H, simple, next(Cat(F), end), nil) |- state(I, J, derived, R, nil)
    rule suffix_word : state(I, H, simple, next(Suffix(F), R), nil), state(H, J, simple, next(Cat(F), end), nil) |- state(I, J, derived, R, nil)
    rule split_head : selects(I, J, simple, right, F, next(Cat(G), end), nil), argument(K, L, simple, F, end, Xs) |- split(I, J, K, L, G, Xs)
    rule prefix_phrase : state(H, K, simple, next(Prefix(G), R), nil), split(I, H, K, J, G, Xs) |- state(I, J, derived, R, Xs)
    rule suffix_phrase : state(I, H, simple, next(Suffix(G), R), nil), split(H, K, K, J, G, Xs) |- state(I, J, derived, R, Xs)
```

## Slash features

In the analysis of across-the-board extraction in
[Kobele (2008, §2)](https://aclanthology.org/W08-2315/), a gap is an assumption
that some expression is missing, and two such assumptions can be identified if
they have the same type and have checked the same features. The selector
`Gap(D, U)` takes a hypothetical argument of category `D` with licensees `U`.
Since the argument is missing, it has no interval, and its store entry has the
endpoints $(0, 0)$ and the status $\mathrm{missing}(d, \upsilon)$ in place of
`pending`:

$$
\frac{[\,i, j\,]^{\mathrm{simple}}\ \mathrm{Gap}(d, {-}f\,\delta)\,\gamma;\ \epsilon}
     {[\,i, j\,]^{\mathrm{derived}}\ \gamma;\ (0, 0)\ \mathrm{missing}(d, {-}f\,\delta){:}{-}f\,\delta}\ \texttt{assume}
$$

An intermediate Move changes the exposed feature of the entry while retaining
the full type in its mark. When the last licensee is checked, `discharge`
requires an overt filler, adjacent on the left, whose category and licensees
are exactly those of the mark:

$$
\frac{[\,k, j\,]^{\mathrm{derived}}\ {+}f\,\gamma;\ \mu,\ \mathrm{missing}(d, \upsilon){:}{-}f,\ \mu' \qquad [\,i, k\,]\ d\,\upsilon;\ \epsilon}
     {[\,i, j\,]^{\mathrm{derived}}\ \gamma;\ \mu\,\mu'}\ \texttt{discharge}
$$

The filler must thus match the gap's category and all of its original
licensees, including any that intermediate movement has already checked.
Two hypotheses are identified by `identify` when Merge pools two stores and by
`share_gap` in coordination, in both cases only when their marks, exposed
features, and remaining licensees coincide. The rule `identify` applies during
a probe of mode `join` and drops the incoming entry in place of admitting it.
When an intermediate Move exposes a licensee that an identical hypothesis
already exposes, the pool has mode `land`, and the SMC excludes the
derivation. The [chain operations](../hypotheses.qvr.md) make the same
distinction, and the
[chart tests](../examples/charts.qvr.md#requiring-the-same-history-at-both-gaps)
vary the history of each gap.

```qvr
export deduction signature Hypotheses
    extends C.Movement, Coordination
    atoms Gap, missing
    rule assume : state(I, J, simple, next(Gap(D, next(Lce(F), T)), R), nil) |- state(I, J, derived, R, hold(0, 0, missing(D, next(Lce(F), T)), F, T, nil))
    rule identify : probe(I, J, R, join, K, L, missing(D, U), F, T, Acc, Ys, hold(K, L, missing(D, U), F, T, Zs), N) |- push(I, J, R, join, Acc, Ys)
    rule share_gap : pairing(I, J, F, Xs, hold(K, L, missing(D, U), G, T, Rest), Ys) |- locate(I, J, F, Xs, Rest, K, L, missing(D, U), G, T, Ys, nil)
    rule advance_gap : found(I, J, overt, F, R, K, L, missing(D, U), next(Lce(G), T), Xs) |- pool(I, J, R, land, hold(K, L, missing(D, U), G, T, nil), Xs)
    rule discharge : found(K, J, overt, F, R, A, B, missing(D, U), end, Xs), state(I, K, Kind, next(Cat(D), U), nil) |- state(I, J, derived, R, Xs)
```

For lexicons that extend these signatures, see the
[chart examples](../examples/charts.qvr.md).

## References

- Kobele, G. M. (2008). Across-the-board extraction in minimalist grammars. *Proceedings of the Ninth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+9)*, 113–120. [aclanthology.org/W08-2315](https://aclanthology.org/W08-2315/)

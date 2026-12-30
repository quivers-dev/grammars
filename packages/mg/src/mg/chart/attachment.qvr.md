---
title: "Adjuncts, conjuncts, incorporation, and hypotheses"
description: "Chart signatures for operations that are not driven by an ordinary selector: adjunction, coordination with shared movers, head movement, and missing expressions."
---

Some operations are driven by neither a selector nor a licensor, and a chart grammar must still state them. The rules of [the chart](../chart.qvr.md) check a selector
against a category and a licensor against a licensee. The four operations in
this module each leave part of an item unchanged. An adjunct preserves the
category of its host, coordination keeps one copy of the movers that two
conjuncts share, head movement joins two heads while the rest of the lower phrase stays in
place, and a hypothesis holds the place of an expression that a later filler
provides.

Each operation is a deduction signature that a grammar extends together with
the signatures of the chart. The rules that add an entry to a store do so
through the same `pool` as Merge, and so the
[Shortest Move Constraint](../chart.qvr.md#items-and-stores) applies to those
stores. The signatures declare no effects. The tests that exercise them are
those of the [chart examples](../examples/charts.qvr.md), which check
particular sentences.

The module imports the chart signatures as `C` and the
[pronunciation options](spellout.qvr.md) as `Spellout`.

```qvr
import mg.chart as C
import mg.chart.spellout as Spellout
```

## Adjuncts

An adjunct checks its own feature and preserves the category of its host. For
an adjunct whose feature sequence is `AdjLeft(f)` alone, the rule is

$$
\frac{[\,i, h\,]\ \mathrm{adj}^{\mathrm{left}}(f);\ \epsilon \qquad [\,h, j\,]\ f\,\delta;\ \mu}
     {[\,i, j\,]^{\mathrm{derived}}\ f\,\delta;\ \mu}\ \texttt{left\_adjunct}
$$

and symmetrically on the right, where `AdjRight(f)` follows its host. The
adjunct's store must be empty, and so nothing can be extracted from it. An
adjunct that has a licensee of its own after the adjunction feature enters
the host's store as a whole by `moving_adjunct`, behind the host's movers and
without an adjacency requirement. The signature `AdjunctIsland` has these
five rules. Three more, `keep_left_adjunct`, `keep_right_adjunct`, and
`keep_moving_adjunct`, attach an adjunct to a phrase whose
[head is kept apart](#the-domain-of-head-movement), and the adjunct stays
with what the head leaves behind.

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
    rule keep_left_adjunct : state(K, L, Kind, next(AdjLeft(F), end), nil), state(I, J, derived, kept(P, next(Cat(F), T)), Xs) |- placing(I, J, P, left, K, L, next(Cat(F), T), join, nil, Xs)
    rule keep_right_adjunct : state(K, L, Kind, next(AdjRight(F), end), nil), state(I, J, derived, kept(P, next(Cat(F), T)), Xs) |- placing(I, J, P, right, K, L, next(Cat(F), T), join, nil, Xs)
    rule keep_moving_adjunct : modifier(U, V, F, G, R), state(I, J, derived, kept(P, next(Cat(F), T)), Xs) |- pool(I, J, kept(P, next(Cat(F), T)), join, Xs, hold(U, V, pending, G, R, nil))
```

## Conjuncts

Coordination requires that the two conjuncts have the same category and no
licensees, and that their stores hold the same movers. The coordinator is a
`span` of category `Conj(f)` between them. With $\mu \approx \nu$ when $\nu$
is a permutation of $\mu$, the rule is

$$
\frac{[\,i, h\,]\ f;\ \mu \qquad \mathrm{span}(h, n, \mathrm{Conj}(f)) \qquad [\,n, j\,]\ f;\ \nu \qquad \mu \approx \nu}
     {[\,i, j\,]^{\mathrm{derived}}\ f;\ \nu}\ \texttt{paired}
$$

The rules decide $\mu \approx \nu$ by removing each entry of $\mu$ from $\nu$,
with a walk like that of Move, until both are empty. Two entries correspond
only if they agree in interval, pronunciation, and features. Agreement in
interval means that the two gaps correspond to one occurrence of the filler in
the input, which is the across-the-board configuration tested in
[a single wh phrase for two gaps](../examples/charts.qvr.md#a-single-wh-phrase-for-two-gaps).
The result has the store $\nu$ of the second conjunct, and the movers of the
first are dropped, as in [Torr & Stabler (2016, §4.1)](https://aclanthology.org/W16-3301/),
where the coordinator already holds the movers of the second conjunct when
the first is merged.

`Coordination` pairs `pending` entries, by `share`, and `silent` entries, by
`share_silent`, and it starts no walk for an entry of the first conjunct that
has another status. The walk itself passes
every entry of $\nu$ that differs from the sought entry in any component and
stops at the first identical one. The rules thus decide $\mu \approx \nu$
for stores in any order and under any capacity, with one derivation for each
pair of corresponding stores.

Torr & Stabler (2016, Appendix A) also let the mover of the second conjunct be
pronounced in place and move covertly, which is their focus analysis of right
node raising, as in *Jack likes and Mary hates Pete's sister*.
`CovertCoordination` extends `Coordination` and
[`EarlySpellout`](spellout.qvr.md) with two correspondences for this case. By
`share_covert`, a `pending` entry of the first conjunct also corresponds to a `fixed` entry of
the second that has the same interval and the same features. Agreement in
interval here means that the phrase pronounced in the second conjunct is the
one missing from the first. By `share_silent_covert`, a `silent` entry of the
first conjunct corresponds to a `fixed` entry of the second that has the same
features, whatever the interval of the latter, and `counterpart_skip` and
`counterpart_match` find that entry. The same appendix bars dropping a covertly moving
element, and accordingly no rule drops a `fixed` entry of the first conjunct.

The [chain operations for coordination](../coordination.qvr.md), which have no
intervals to compare, identify chains on the basis of their features alone.
The signature `Coordination` states the pairing and the walk, and
`CovertCoordination` adds the rules for a mover pronounced in place. A
coordinator heads its phrase (Torr & Stabler, 2016, §3), and so head movement
applies to it: when the fact `enabled(heads)` holds, `keep_conjoin` keeps the
coordinator apart from the two conjuncts, and a higher head can incorporate
it out of the coordination.

```qvr
#! Coordinate saturated phrases whose stores hold the same pending movers at
#! the same intervals, keeping the store of the second.
export deduction signature Coordination
    extends C.Stores
    atoms Conj, pairing, locate, unlocate
    rule conjoin : state(I, H, X, next(Cat(F), end), Xs), span(H, N, Conj(F)), state(N, J, Y, next(Cat(F), end), Ys) |- pairing(I, J, next(Cat(F), end), Ys, Xs, Ys)
    rule keep_conjoin : state(K, M, X, next(Cat(F), end), Xs), span(I, J, Conj(F)), state(M, N, Y, next(Cat(F), end), Ys), enabled(heads) |- pairing(I, J, kept(resting(K, N), next(Cat(F), end)), Ys, Xs, Ys)
    rule paired : pairing(I, J, R, Xs, nil, nil) |- state(I, J, derived, R, Xs)
    rule share : pairing(I, J, F, Xs, hold(K, L, pending, G, T, Rest), Ys) |- locate(I, J, F, Xs, Rest, K, L, pending, G, T, Ys, nil)
    rule share_silent : pairing(I, J, F, Xs, hold(K, L, silent, G, T, Rest), Ys) |- locate(I, J, F, Xs, Rest, K, L, silent, G, T, Ys, nil)
    rule locate_skip : locate(I, J, F, Xs, Rest, K, L, P, G, T, hold(A, B, Q, H, U, Ys), Zs) |- locate(I, J, F, Xs, Rest, K, L, P, G, T, Ys, hold(A, B, Q, H, U, Zs)) when A != K || B != L || Q != P || H != G || U != T
    rule locate_match : locate(I, J, F, Xs, Rest, K, L, P, G, T, hold(K, L, P, G, T, Ys), Zs) |- unlocate(I, J, F, Xs, Rest, Zs, Ys)
    rule unlocate_step : unlocate(I, J, F, Xs, Rest, hold(A, B, Q, H, U, Zs), Ys) |- unlocate(I, J, F, Xs, Rest, Zs, hold(A, B, Q, H, U, Ys))
    rule unlocated : unlocate(I, J, F, Xs, Rest, nil, Ys) |- pairing(I, J, F, Xs, Rest, Ys)

#! A pending mover of the first conjunct also corresponds to a mover of the
#! second that is pronounced at the same interval and has the same features.
export deduction signature CovertCoordination
    extends Coordination, Spellout.EarlySpellout
    atoms counterpart
    rule share_covert : pairing(I, J, F, Xs, hold(K, L, pending, G, T, Rest), Ys) |- locate(I, J, F, Xs, Rest, K, L, fixed, G, T, Ys, nil)
    rule share_silent_covert : pairing(I, J, F, Xs, hold(K, L, silent, G, T, Rest), Ys) |- counterpart(I, J, F, Xs, Rest, G, T, Ys, nil)
    rule counterpart_skip : counterpart(I, J, F, Xs, Rest, G, T, hold(A, B, Q, H, U, Ys), Zs) |- counterpart(I, J, F, Xs, Rest, G, T, Ys, hold(A, B, Q, H, U, Zs)) when Q != fixed || H != G || U != T
    rule counterpart_match : counterpart(I, J, F, Xs, Rest, G, T, hold(K, L, fixed, G, T, Ys), Zs) |- unlocate(I, J, F, Xs, Rest, Zs, Ys)
```

## The domain of head movement

An incorporating selector joins the head of its argument to its own head. It
is written as a plain selector around an affix: `Sel(Prefix(g))`,
`LeftSel(Prefix(g))`, or `RightSel(Prefix(g))`, and the same with `Suffix`.
`Prefix` and `Suffix` say where the incorporated head goes in the union of the
two heads, and the selector around them says on which side of that union the
other material of the lower phrase stands. The side is read through the
`direction` facts of the
[order of selection](../chart.qvr.md#the-domain-of-merge), and so an order
that gives a selector no direction derives nothing with it: under
`Directional`, `Sel(Prefix(g))` is inert, as `Sel(g)` is.

The rules are in the signature `HeadMovement`, and the fact `enabled(heads)`
turns them on, as `enabled(covert)` does for
[`EarlySpellout`](spellout.qvr.md). `CovertHeadMovement` adds the case of an
argument that is pronounced in place. `Incorporation` extends `HeadMovement`
with the fact, and `CovertIncorporation` extends `Incorporation` and
`CovertHeadMovement`. A chart thus extends one of these two, and without the
fact the rules derive no incorporated string.

A head that can be incorporated is kept apart from the rest of its phrase, in
the item $[\,i, j\,]^{\mathrm{derived}}\ \mathrm{kept}(P, \gamma);\ \mu$ of
[the chart](../chart.qvr.md#items-and-stores), where $[i, j]$ is the head alone
and $P$ is the place of the other material. Three rules open such an item on a
lexical head: `open_bare` when the head takes no argument, `open_beside`
when its first argument stays in place, and `open_moving` when its first
argument moves. `CovertHeadMovement` adds `open_fixed`, for a first argument
that is pronounced in place and moves covertly. After that, every step of
Merge and Move applies to the kept head, and so the lower head can take any
number of arguments, check licensors, host adjuncts, and hold hypotheses.

The rule `offer` makes a kept head with only its category left available to a
selector. If the head has licensees left, `strand`, `strand_silent`,
`strand_fixed`, and `strand_silent_fixed` first send them into the store on
what the head leaves behind, as `merge_hm2` of Torr & Stabler (2016, §2.3.3
and Figure 7) does. `prefix` and `suffix` then join the two heads. With
$\mathrm{sel}^{d}$ for a selector that the order assigns to the side $d$, the
rule for a prefix is

$$
\frac{[\,h, j\,]^{\mathrm{simple}}\ \mathrm{sel}^{d}(\mathrm{Prefix}(g))\,\gamma;\ \epsilon \qquad \mathrm{offered}([i, h], P, g, \mu)}
     {\mathrm{amalgam}([i, j], d, P, \gamma, \mu)}\ \texttt{prefix}
$$

The incorporated head at $[i, h]$ thus precedes the higher head at $[h, j]$,
and under `Suffix` the higher head comes first. From the `amalgam` item,
`amalgam_alone` gives the phrase when the lower head has left nothing behind,
`amalgam_first` when the rest follows the two heads, and `amalgam_last` when
it precedes them. `amalgam_kept` keeps the union as a head that can be
incorporated in turn, which gives successive head movement.

In every rule the higher head is lexical, and the result has the store of the
lower phrase. The [chain operations](../operations.qvr.md#merge) state the
same head movement over chains.

```qvr
#! A lexical head can be kept apart from the rest of its phrase and join the
#! head that selects the phrase. The fact enabled(heads) turns these rules on.
export deduction signature HeadMovement
    extends C.Selection, C.Movement
    atoms Prefix, Suffix, offering, offered, amalgam
    rule open_bare : state(I, J, simple, next(Cat(G), T), nil), enabled(heads) |- state(I, J, derived, kept(nothing, next(Cat(G), T)), nil)
    rule open_beside : selects(I, J, simple, Side, F, next(G, R), nil), argument(K, L, simple, F, end, Xs), enabled(heads) |- state(I, J, derived, kept(resting(K, L), next(G, R)), Xs)
    rule open_moving : selects(I, J, simple, Side, F, next(G, R), nil), moving(U, V, simple, F, A, B, Ys), enabled(heads) |- pool(I, J, kept(nothing, next(G, R)), join, hold(U, V, pending, A, B, nil), Ys)
    rule offer : state(I, J, derived, kept(P, next(Cat(G), end)), Xs) |- offered(I, J, P, G, Xs)
    rule strand : state(I, J, derived, kept(resting(K, L), next(Cat(G), next(Lce(H), T))), Xs) |- pool(I, J, offering(nothing, G), join, hold(K, L, pending, H, T, nil), Xs)
    rule strand_silent : state(I, J, derived, kept(nothing, next(Cat(G), next(Lce(H), T))), Xs) |- pool(I, J, offering(nothing, G), join, hold(0, 0, silent, H, T, nil), Xs)
    rule stranded : state(I, J, derived, offering(P, G), Xs) |- offered(I, J, P, G, Xs)
    rule prefix : selects(H, J, simple, Side, Prefix(G), R, nil), offered(I, H, P, G, Xs) |- amalgam(I, J, Side, P, R, Xs)
    rule suffix : selects(I, H, simple, Side, Suffix(G), R, nil), offered(H, J, P, G, Xs) |- amalgam(I, J, Side, P, R, Xs)
    rule amalgam_alone : amalgam(I, J, Side, nothing, R, Xs) |- state(I, J, derived, R, Xs)
    rule amalgam_first : amalgam(I, K, right, resting(K, J), R, Xs) |- state(I, J, derived, R, Xs)
    rule amalgam_last : amalgam(K, J, left, resting(I, K), R, Xs) |- state(I, J, derived, R, Xs)
    rule amalgam_kept : amalgam(I, J, Side, P, next(G, R), Xs) |- state(I, J, derived, kept(P, next(G, R)), Xs)

#! An argument of the lower head can also be pronounced in place and keep a
#! licensee, which a covert licensor checks later.
export deduction signature CovertHeadMovement
    extends HeadMovement, Spellout.EarlySpellout
    rule open_fixed : selects(I, J, simple, Side, F, next(G, R), nil), pronounced(K, L, simple, F, A, B, Ys), enabled(heads) |- pool(I, J, kept(resting(K, L), next(G, R)), join, hold(K, L, fixed, A, B, nil), Ys)
    rule strand_fixed : state(I, J, derived, kept(resting(K, L), next(Cat(G), next(Lce(H), T))), Xs), enabled(covert) |- pool(I, J, offering(resting(K, L), G), join, hold(K, L, fixed, H, T, nil), Xs)
    rule strand_silent_fixed : state(I, J, derived, kept(nothing, next(Cat(G), next(Lce(H), T))), Xs), enabled(covert) |- pool(I, J, offering(nothing, G), join, hold(0, 0, fixed, H, T, nil), Xs)

#! Head movement in a grammar whose lexicon is part of the deduction.
export deduction signature Incorporation
    extends HeadMovement
    rule heads_enabled : |- enabled(heads)

export deduction signature CovertIncorporation
    extends Incorporation, CovertHeadMovement
```

## Slash features

In the analysis of across-the-board extraction in
[Kobele (2008, §2)](https://aclanthology.org/W08-2315/), a gap is an assumption
that some expression is missing, and two such assumptions can be identified if
they have the same type and have checked the same features. The selector
`Gap(D, U)` takes a hypothetical argument of category `D` with licensees `U`,
of which there must be at least one. Since the argument is missing, it has no
interval, and its store entry has the endpoints $(0, 0)$ and the status
$\mathrm{missing}(d, \upsilon)$ in place of `pending`. The rule `assume`
applies to a lexical head whose first feature is the `Gap` selector:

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
licensees, including any that intermediate movement has already checked, and
its own store must be empty.

Two hypotheses are identified by `identify` when Merge pools two stores and by
`share_gap` in coordination, in both cases only when their marks, exposed
features, and remaining licensees coincide. The rule `identify` applies during
a probe of mode `join` and drops the incoming entry, so that the store keeps
one copy. When an intermediate Move exposes a licensee that an identical
hypothesis already exposes, the pool has mode `land`, and the SMC excludes the
derivation. The [chain operations](../hypotheses.qvr.md) make the same
distinction, and the
[chart tests](../examples/charts.qvr.md#requiring-the-same-history-at-both-gaps)
vary the history of each gap.

The signature `Hypotheses` extends `Movement` for the walk of the licensor
and `Coordination` for the pairing of two conjuncts. `keep_assume`,
`keep_advance_gap`, and `keep_discharge` state the three steps for a head
kept apart, and `keep_assume`, like `keep_conjoin`, requires the fact
`enabled(heads)`.

```qvr
export deduction signature Hypotheses
    extends C.Movement, Coordination
    atoms Gap, missing
    rule assume : state(I, J, simple, next(Gap(D, next(Lce(F), T)), R), nil) |- state(I, J, derived, R, hold(0, 0, missing(D, next(Lce(F), T)), F, T, nil))
    rule keep_assume : state(I, J, simple, next(Gap(D, next(Lce(F), T)), R), nil), enabled(heads) |- state(I, J, derived, kept(nothing, R), hold(0, 0, missing(D, next(Lce(F), T)), F, T, nil))
    rule identify : probe(I, J, R, join, K, L, missing(D, U), F, T, Acc, Ys, hold(K, L, missing(D, U), F, T, Zs), N) |- push(I, J, R, join, Acc, Ys)
    rule share_gap : pairing(I, J, F, Xs, hold(K, L, missing(D, U), G, T, Rest), Ys) |- locate(I, J, F, Xs, Rest, K, L, missing(D, U), G, T, Ys, nil)
    rule advance_gap : found(I, J, overt, F, R, K, L, missing(D, U), next(Lce(G), T), Xs) |- pool(I, J, R, land, hold(K, L, missing(D, U), G, T, nil), Xs)
    rule keep_advance_gap : found(I, J, beside(overt), F, R, K, L, missing(D, U), next(Lce(G), T), Xs) |- pool(I, J, R, land, hold(K, L, missing(D, U), G, T, nil), Xs)
    rule discharge : found(K, J, overt, F, R, A, B, missing(D, U), end, Xs), state(I, K, Kind, next(Cat(D), U), nil) |- state(I, J, derived, R, Xs)
    rule keep_discharge : found(I, J, beside(overt), F, kept(P, R), A, B, missing(D, U), end, Xs), state(K, L, Kind, next(Cat(D), U), nil) |- placing(I, J, P, left, K, L, R, land, nil, Xs)
```

For lexicons that extend these signatures, see the
[chart examples](../examples/charts.qvr.md).

## References

- Kobele, G. M. (2008). Across-the-board extraction in minimalist grammars. *Proceedings of the Ninth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+9)*, 113–120. [aclanthology.org/W08-2315](https://aclanthology.org/W08-2315/)
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

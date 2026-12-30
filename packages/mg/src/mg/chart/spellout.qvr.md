---
title: "Where a mover is pronounced"
description: "Chart signatures for covert checking, pronunciation at an intermediate landing site, rightward movement, and successive-cyclic licensors."
---

A chart must fix where in the input a moved phrase is pronounced. The rules of
[the chart](../chart.qvr.md) pronounce a mover at the position where it checks
its last licensee. The options that
[Torr & Stabler (2016, §§2.3.2 and 2.3.4)](https://aclanthology.org/W16-3301/)
add change where a mover is pronounced, and the nondeleting licensor of their
footnote 33 moves a phrase through an intermediate position without checking a
feature. This module states each option as rules over the same items and
stores: covert checking, pronunciation at an intermediate landing site,
rightward movement, and successive-cyclic licensors.

An option that the rules of a grammar may or may not include is switched on by
a fact `enabled(o)`. The signatures `Covert` and `Rightward` provide that fact
for a grammar that wants the option, and the
[recognizer](../recognizer.qvr.md) provides it at run time from the `covert`
and `rightward` fields of a [`Rules`](../chains.qvr.md#choosing-the-rules)
record. The rules themselves are stated once, in `EarlySpellout` and
`Extraposition`, and without the fact they derive no `state` beyond those of
the chart. Head movement is switched on in the same way, by the fact
`enabled(heads)`. `Incorporation` and `CovertIncorporation` of
[`mg.chart.attachment`](attachment.qvr.md#the-domain-of-head-movement)
provide it for a grammar that wants the option, and the recognizer provides
it from the `heads` field when the lexicon has an incorporating selector. The
rules are stated once, in `HeadMovement`, `CovertHeadMovement`, and, for
marked features, [`MarkedHeadMovement`](subcategories.qvr.md), and without
the fact they derive no incorporated string, which the
[head movement examples](../examples/heads.qvr.md) test.
The signatures declare no effects, and the tests that exercise them check the
particular sentences of the [chart examples](../examples/charts.qvr.md) and
the [recognition examples](../examples/recognition.qvr.md).

The module imports the chart signatures as `C`.

```qvr
import mg.chart as C
```

## Pronouncing a mover early

In `EarlySpellout`, a moving argument can be pronounced in its Merge position
or at an intermediate landing site, after which its store entry is `fixed`. A
fixed argument is adjacent to its selector, as a saturated argument is, and its
entry enters the store at the front, as a pending mover does. The rule for an
argument on the right is

$$
\frac{[\,i, h\,]^{\tau}\ \mathrm{sel}^{\mathrm{right}}(f)\,\gamma;\ \mu \qquad [\,h, j\,]\ f\ {-}g\,\delta;\ \nu \qquad \mathrm{enabled}(\mathrm{covert})}
     {[\,i, j\,]^{\mathrm{derived}}\ \gamma;\ ((h, j)\ \mathrm{fixed}{:}{-}g\,\delta\ \mu) \sqcup \nu}\ \texttt{fixed\_right}
$$

and symmetrically on the left. The rule `pronounce_high` pronounces a mover
that still has a licensee at the landing site where it checks the current one.
The mover must end where the head begins, as in `move_final`, and its entry
returns to the store as `fixed`. A `Weak` licensor attracts only a fixed entry
and leaves the head interval unchanged,

$$
\frac{[\,i, j\,]^{\mathrm{derived}}\ {+}f_{\mathrm{weak}}\,\gamma;\ \mu,\ (k, l)\ \mathrm{fixed}{:}{-}f,\ \mu'}
     {[\,i, j\,]^{\mathrm{derived}}\ \gamma;\ \mu\,\mu'}\ \texttt{covert\_final}
$$

while the overt licensor of
[`move_final`](../chart.qvr.md#the-domain-of-move) requires a pending entry. A
phrase pronounced early thus cannot satisfy an overt licensor, and a phrase that
has not been pronounced cannot satisfy a covert one. The
[pronunciation tests](../examples/charts.qvr.md#pronunciation-sites) check each
case on one lexicon.

`silent_high` is the counterpart of `pronounce_high` for a `silent` mover, and
a `Weak` licensor still attracts `fixed` entries only. For a
[head kept apart](../chart.qvr.md#items-and-stores) from the rest of its
phrase, `keep_fixed`, `keep_high`, `keep_silent_high`, and `keep_weak` state
the same steps.

`EarlySpellout` contains these rules, and `Covert` adds the fact
`enabled(covert)` to them.

```qvr
#! An argument pronounced in situ or at an intermediate landing site remains
#! available for syntactic checking with its pronunciation fixed.
export deduction signature EarlySpellout
    extends C.Selection, C.Movement
    atoms Weak, fixed, covert, pronounced
    rule pronounce : moving(I, J, Kind, F, G, T, Ys), enabled(covert) |- pronounced(I, J, Kind, F, G, T, Ys)
    rule fixed_right : selects(I, H, Kind, right, F, R, Xs), pronounced(H, J, Kind, F, G, T, Ys) |- pool(I, J, R, join, hold(H, J, fixed, G, T, Xs), Ys)
    rule fixed_left : selects(H, J, Kind, left, F, R, Xs), pronounced(I, H, Kind, F, G, T, Ys) |- pool(I, J, R, join, hold(I, H, fixed, G, T, Xs), Ys)
    rule keep_fixed : keeps(I, J, Side, F, P, R, Xs), pronounced(K, L, derived, F, G, T, Ys) |- placing(I, J, P, Side, K, L, R, join, hold(K, L, fixed, G, T, Xs), Ys)
    rule pronounce_high : found(K, J, overt, F, R, I, K, pending, next(Lce(G), T), Xs), enabled(covert) |- pool(I, J, R, land, hold(I, K, fixed, G, T, nil), Xs)
    rule silent_high : found(I, J, overt, F, R, K, L, silent, next(Lce(G), T), Xs), enabled(covert) |- pool(I, J, R, land, hold(K, L, fixed, G, T, nil), Xs)
    rule keep_high : found(I, J, beside(overt), F, kept(P, R), K, L, pending, next(Lce(G), T), Xs), enabled(covert) |- placing(I, J, P, left, K, L, R, land, hold(K, L, fixed, G, T, nil), Xs)
    rule keep_silent_high : found(I, J, beside(overt), F, R, K, L, silent, next(Lce(G), T), Xs), enabled(covert) |- pool(I, J, R, land, hold(K, L, fixed, G, T, nil), Xs)
    rule weak_attract : state(I, J, derived, next(Weak(F), R), Xs) |- seek(I, J, covert, F, R, Xs, nil)
    rule keep_weak : state(I, J, derived, kept(P, next(Weak(F), R)), Xs) |- seek(I, J, covert, F, kept(P, R), Xs, nil)
    rule covert_final : found(I, J, covert, F, R, K, L, fixed, end, Xs) |- state(I, J, derived, R, Xs)
    rule covert_again : found(I, J, covert, F, R, K, L, fixed, next(Lce(G), T), Xs) |- pool(I, J, R, land, hold(K, L, fixed, G, T, nil), Xs)

export deduction signature Covert
    extends EarlySpellout
    rule covert_enabled : |- enabled(covert)
```

## Rightward movement

In `Extraposition`, a category $f$ on a derived head is a target for a pending
mover whose last licensee is `Post(f)`. The mover lands to the right of the
head, and the category is not consumed:

$$
\frac{[\,i, k\,]^{\mathrm{derived}}\ f\,\delta;\ \mu,\ (k, j)\ \mathrm{pending}{:}{-}\mathrm{Post}(f),\ \mu' \qquad \mathrm{enabled}(\mathrm{rightward})}
     {[\,i, j\,]^{\mathrm{derived}}\ f\,\delta;\ \mu\,\mu'}\ \texttt{land\_right}
$$

The phrase that hosts the moved constituent thus remains available for
selection, or as the goal. `silent_right` is the counterpart of `land_right`
for a `silent` mover, and `keep_target`, `keep_right`, and
`keep_silent_right` state the rules for a head kept apart. `Rightward` extends `Extraposition` with the fact `enabled(rightward)`.

```qvr
#! After a rightward licensee Lce(Post(F)) targets F, that category can still be
#! selected or serve as a goal.
export deduction signature Extraposition
    extends C.Movement
    atoms Post, extrapose, rightward
    rule target : state(I, J, derived, next(Cat(F), T), Xs), enabled(rightward) |- seek(I, J, extrapose, Post(F), next(Cat(F), T), Xs, nil)
    rule land_right : found(I, K, extrapose, F, R, K, J, pending, end, Xs) |- state(I, J, derived, R, Xs)
    rule silent_right : found(I, J, extrapose, F, R, K, L, silent, end, Xs) |- state(I, J, derived, R, Xs)
    rule keep_target : state(I, J, derived, kept(P, next(Cat(F), T)), Xs), enabled(rightward) |- seek(I, J, beside(extrapose), Post(F), kept(P, next(Cat(F), T)), Xs, nil)
    rule keep_right : found(I, J, beside(extrapose), F, kept(P, R), K, L, pending, end, Xs) |- placing(I, J, P, right, K, L, R, land, nil, Xs)
    rule keep_silent_right : found(I, J, beside(extrapose), F, R, K, L, silent, end, Xs) |- state(I, J, derived, R, Xs)

export deduction signature Rightward
    extends Extraposition
    rule rightward_enabled : |- enabled(rightward)
```

## Movement through an intermediate position

The licensor ${+}f?$, written `Cycle(F)`, attracts a pending mover that
exposes ${-}f$ to the front of the store without checking its licensee, and
deletes itself when no entry of the store exposes ${-}f$. Two rules cover the
two cases, and they never both apply to the same state. The first walks the
store as an ordinary licensor does and returns the chosen mover to the front
with its features unchanged. The second walks the entire store, requiring
every entry to expose a different licensee, and keeps the store as it is.
Neither applies when the only entry that exposes ${-}f$ is not pending. In
the display, $\mathrm{exp}(\mu)$ is the set of licensees that the entries of
$\mu$ expose.

$$
\frac{[\,i, j\,]^{\mathrm{derived}}\ {+}f?\,\gamma;\ \mu,\ (k, l)\ \mathrm{pending}{:}{-}f\,\delta,\ \mu'}
     {[\,i, j\,]^{\mathrm{derived}}\ \gamma;\ ((k, l)\ \mathrm{pending}{:}{-}f\,\delta) \sqcup \mu\,\mu'}\ \texttt{raise}
\qquad
\frac{[\,i, j\,]^{\mathrm{derived}}\ {+}f?\,\gamma;\ \mu \qquad {-}f \notin \mathrm{exp}(\mu)}
     {[\,i, j\,]^{\mathrm{derived}}\ \gamma;\ \mu}\ \texttt{vacated}
$$

The [recognition examples](../examples/recognition.qvr.md#movement-through-an-intermediate-position)
test, on one lexicon, that the phrase must still check its licensee at a later
position. `raise_silent` is the counterpart of `raise` for a `silent` mover,
and `keep_visit` and `keep_unattended` state the two cases for a head kept
apart. The signature `Cycles` contains the two walks.

```qvr
#! A nondeleting optional licensor: raise a matching pending mover to the front
#! of the store, or delete the licensor when no entry matches.
export deduction signature Cycles
    extends C.Movement
    atoms Cycle, cycle, vacant
    rule visit : state(I, J, derived, next(Cycle(F), R), Xs) |- seek(I, J, cycle, F, R, Xs, nil)
    rule raise : found(I, J, cycle, F, R, K, L, pending, T, Xs) |- pool(I, J, R, land, hold(K, L, pending, F, T, nil), Xs)
    rule raise_silent : found(I, J, cycle, F, R, K, L, silent, T, Xs) |- pool(I, J, R, land, hold(K, L, silent, F, T, nil), Xs)
    rule unattended : state(I, J, derived, next(Cycle(F), R), Xs) |- vacant(I, J, F, R, Xs, Xs)
    rule vacant_step : vacant(I, J, F, R, Xs, hold(K, L, P, G, T, Ys)) |- vacant(I, J, F, R, Xs, Ys) when F != G
    rule vacated : vacant(I, J, F, R, Xs, nil) |- state(I, J, derived, R, Xs)
    rule keep_visit : state(I, J, derived, kept(P, next(Cycle(F), R)), Xs) |- seek(I, J, cycle, F, kept(P, R), Xs, nil)
    rule keep_unattended : state(I, J, derived, kept(P, next(Cycle(F), R)), Xs) |- vacant(I, J, F, kept(P, R), Xs, Xs)
```

## References

- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

---
title: "Persistent features in the chart"
description: "A chart signature for persistent licensors and licensees: a licensor counts the ordinary and extended occurrences in its store, and a persistent mover is pronounced at its last landing."
---

A persistent licensor can check several movers, and a persistent licensee can
be checked by several successive licensors. [Graf & Kostyszyn (2021,
§2)](https://doi.org/10.7275/2dfv-v219) state both as conditions on
dependency trees. A licensor $x$ for $f$ is an occurrence of an item $y$,
which we call an *ordinary occurrence*, when it is the closest licensor for
the next licensee of $y$ above $y$. If
that licensee was persistent, $y$ stays active for $f$, and the later
licensors for $f$ above it are its *extended occurrences*, until $y$ reaches
the occurrence of its own next licensee or a licensor for $f$ that is an
ordinary occurrence of some other item, which is its last extended occurrence.
Their Figure 4 then replaces the Shortest Move Constraint by a count: an
ordinary licensor is an occurrence of exactly one item, and a persistent
licensor of at least one. This module states those conditions over the items
of [the chart](../chart.qvr.md), and it pronounces a persistent mover at its
last landing. The functions of
[`mg.dependencies`](../dependencies.qvr.md) state them over dependency trees.

The module imports the chart signatures as `C`.

```qvr
import mg.chart as C
```

## Store entries

A grammar writes a persistent licensor as `Every(f)` and a persistent
licensee as `Again(f)`. A store entry `hold(k, l, p, g, τ, μ)` records the
mover's interval $[k, l]$, its next licensee $g$, and the licensees $\tau$
after it, and its status $p$ says how the licensors above it treat it:

- `pending`: the next licensee is ordinary;
- `lasting`: the next licensee is persistent and has not been checked;
- `active(f, q)`: the mover has checked a persistent ${-}f$ and stays active
  for $f$, and $q$ is the status of its next licensee;
- `spent(f)`: the mover has checked a persistent ${-}f$, stays active for
  $f$, and has no licensee left, so that $g$ is `finished`;
- `landed(f)`: the mover is pronounced and has no licensee left, but is still
  active for $f$.

The chart cannot know, when a licensor attracts a `spent` mover, whether a higher licensor will attract it again. It lands the
mover at one of these licensors and leaves the entry `landed(f)` in the store.
A later licensor for $f$ would have the entry as an extended occurrence, and
no rule lets a licensor read a landed entry, so a derivation in which the
mover lands below its last occurrence has no completion, and the mover is
pronounced at its last occurrence, as in the [functions over dependency
trees](../dependencies.qvr.md#dependency-trees-and-what-moves). Landed
entries are discarded when the clause is accepted.

The Shortest Move Constraint of the base chart bounds the store when two
stores are combined. Graf and Kostyszyn's conditions are stated at the
licensor instead, so the store of a grammar that extends `Occurrences` admits
any number of entries for a licensee, and the grammar does not extend
`Shortest`. Nor does it extend `Movement`, whose licensors find a single
mover.

```qvr
#! Graf and Kostyszyn's occurrences: an ordinary licensor is an occurrence of
#! exactly one mover, a persistent one of at least one, and a persistent mover
#! is pronounced at its last occurrence.
export deduction signature Occurrences
    extends C.Selection
    atoms Every, Again, lasting, active, spent, landed, finished, many, one, every, none, some, tally, sweep, landing, regroup, lasting_argument, quiet
    rule unbounded : |- capacity(many)
    rule share : probe(I, J, R, M, K, L, P, F, T, Acc, Ys, hold(A, B, Q, F, U, Zs), many) |- probe(I, J, R, M, K, L, P, F, T, Acc, Ys, Zs, many)
    rule admit_any : probe(I, J, R, M, K, L, P, F, T, Acc, Ys, nil, many) |- push(I, J, R, M, Acc, hold(K, L, P, F, T, Ys))
    rule store_lasting : argument(I, J, Kind, F, next(Again(G), T), Ys) |- lasting_argument(I, J, Kind, F, G, T, Ys)
    rule merge_lasting : selects(I, J, Kind, Side, F, R, Xs), lasting_argument(U, V, Kind, F, G, T, Ys) |- pool(I, J, R, join, hold(U, V, lasting, G, T, Xs), Ys)
    rule accept_quiet : state(I, J, Kind, next(Cat(Goal), end), hold(K, L, landed(Owner), Name, T, Xs)), goal_category(Goal) |- quiet(I, J, Goal, Xs)
    rule quiet_step : quiet(I, J, Goal, hold(K, L, landed(Owner), Name, T, Xs)) |- quiet(I, J, Goal, Xs)
    rule quiet_done : quiet(I, J, Goal, nil) |- span(I, J, Goal)
```

## Counting the occurrences at a licensor

A licensor for $f$ first walks its store and counts its occurrences. A
`pending` or `lasting` entry whose next licensee is $f$ is an ordinary
occurrence, and so is an `active` entry whose next licensee is $f$, which
ends its extension. An entry `active(f, q)` whose next licensee is another is
an extended occurrence. Every other entry is not an occurrence, and a
`landed(f)` entry stops the walk. The walk records whether some occurrence is
ordinary, and the count $m$ in unary:

$$
m = 1 \ \text{ for } \mathrm{Lic}(f),
\qquad
m \geq 1 \ \text{ for } \mathrm{Every}(f).
$$

```qvr
#! A licensor counts the ordinary and extended occurrences in its store.
export deduction signature Counting
    extends Occurrences
    rule attract_one : state(I, J, derived, next(Lic(Want), R), Xs) |- tally(I, J, Want, R, one, Xs, Xs, none, zero)
    rule attract_every : state(I, J, derived, next(Every(Want), R), Xs) |- tally(I, J, Want, R, every, Xs, Xs, none, zero)
    rule count_pending : tally(I, J, Want, R, Mode, Store, hold(K, L, pending, Want, T, Rest), O, N) |- tally(I, J, Want, R, Mode, Store, Rest, some, succ(N))
    rule count_lasting : tally(I, J, Want, R, Mode, Store, hold(K, L, lasting, Want, T, Rest), O, N) |- tally(I, J, Want, R, Mode, Store, Rest, some, succ(N))
    rule count_reached : tally(I, J, Want, R, Mode, Store, hold(K, L, active(Owner, Q), Want, T, Rest), O, N) |- tally(I, J, Want, R, Mode, Store, Rest, some, succ(N))
    rule count_extended : tally(I, J, Want, R, Mode, Store, hold(K, L, active(Want, Q), Name, T, Rest), O, N) |- tally(I, J, Want, R, Mode, Store, Rest, O, succ(N)) when Name != Want
    rule count_spent : tally(I, J, Want, R, Mode, Store, hold(K, L, spent(Want), Name, T, Rest), O, N) |- tally(I, J, Want, R, Mode, Store, Rest, O, succ(N))
    rule skip_pending : tally(I, J, Want, R, Mode, Store, hold(K, L, pending, Name, T, Rest), O, N) |- tally(I, J, Want, R, Mode, Store, Rest, O, N) when Name != Want
    rule skip_lasting : tally(I, J, Want, R, Mode, Store, hold(K, L, lasting, Name, T, Rest), O, N) |- tally(I, J, Want, R, Mode, Store, Rest, O, N) when Name != Want
    rule skip_active : tally(I, J, Want, R, Mode, Store, hold(K, L, active(Owner, Q), Name, T, Rest), O, N) |- tally(I, J, Want, R, Mode, Store, Rest, O, N) when Name != Want && Owner != Want
    rule skip_spent : tally(I, J, Want, R, Mode, Store, hold(K, L, spent(Owner), Name, T, Rest), O, N) |- tally(I, J, Want, R, Mode, Store, Rest, O, N) when Owner != Want
    rule skip_landed : tally(I, J, Want, R, Mode, Store, hold(K, L, landed(Owner), Name, T, Rest), O, N) |- tally(I, J, Want, R, Mode, Store, Rest, O, N) when Owner != Want
    rule exactly_one : tally(I, J, Want, R, one, Store, nil, O, succ(zero)) |- sweep(I, J, Want, R, O, Store, nil, nil)
    rule at_least_one : tally(I, J, Want, R, every, Store, nil, O, succ(N)) |- sweep(I, J, Want, R, O, Store, nil, nil)
```

## Checking the occurrences

A second walk checks each occurrence. A mover at its ordinary occurrence
moves on to its next licensee, or lands if it has none. A `lasting` mover
becomes active for $f$ at its first occurrence; if it has no licensee left, it
either lands here and leaves a `landed(f)` entry, or waits for a higher
occurrence. An active mover at an extended occurrence stays active, unless
some ordinary occurrence is counted at the same licensor, in which case the
licensor is its last extended occurrence: it lands if it has no licensee left
and otherwise stops being active. The movers that land are collected and land
one after another in front of the licensor, each adjacent to what has been
built, in any order. Graf and Kostyszyn (2021, §4) leave open how phrases that
land at one licensor are ordered, and so the chart derives every order; the
[functions over dependency trees](../dependencies.qvr.md#dependency-trees-and-what-moves)
instead order them by the tree or by a rank of the lexical entries.

```qvr
#! Each occurrence advances, activates, deactivates, or lands its mover.
export deduction signature Checking
    extends Occurrences
    rule reach : sweep(I, J, Want, R, O, hold(K, L, active(Owner, Q), Want, T, Rest), Acc, Ls) |- sweep(I, J, Want, R, O, hold(K, L, Q, Want, T, Rest), Acc, Ls)
    rule ordinary_lands : sweep(I, J, Want, R, O, hold(K, L, pending, Want, end, Rest), Acc, Ls) |- sweep(I, J, Want, R, O, Rest, Acc, hold(K, L, pending, Want, end, Ls))
    rule ordinary_moves : sweep(I, J, Want, R, O, hold(K, L, pending, Want, next(Lce(G), T), Rest), Acc, Ls) |- sweep(I, J, Want, R, O, Rest, hold(K, L, pending, G, T, Acc), Ls)
    rule ordinary_persists : sweep(I, J, Want, R, O, hold(K, L, pending, Want, next(Again(G), T), Rest), Acc, Ls) |- sweep(I, J, Want, R, O, Rest, hold(K, L, lasting, G, T, Acc), Ls)
    rule first_lands : sweep(I, J, Want, R, O, hold(K, L, lasting, Want, end, Rest), Acc, Ls) |- sweep(I, J, Want, R, O, Rest, hold(K, L, landed(Want), finished, end, Acc), hold(K, L, pending, Want, end, Ls))
    rule first_waits : sweep(I, J, Want, R, O, hold(K, L, lasting, Want, end, Rest), Acc, Ls) |- sweep(I, J, Want, R, O, Rest, hold(K, L, spent(Want), finished, end, Acc), Ls)
    rule first_moves : sweep(I, J, Want, R, O, hold(K, L, lasting, Want, next(Lce(G), T), Rest), Acc, Ls) |- sweep(I, J, Want, R, O, Rest, hold(K, L, active(Want, pending), G, T, Acc), Ls)
    rule first_persists : sweep(I, J, Want, R, O, hold(K, L, lasting, Want, next(Again(G), T), Rest), Acc, Ls) |- sweep(I, J, Want, R, O, Rest, hold(K, L, active(Want, lasting), G, T, Acc), Ls)
    rule extended_lands : sweep(I, J, Want, R, none, hold(K, L, spent(Want), Name, T, Rest), Acc, Ls) |- sweep(I, J, Want, R, none, Rest, hold(K, L, landed(Want), finished, end, Acc), hold(K, L, pending, Want, end, Ls))
    rule extended_waits : sweep(I, J, Want, R, none, hold(K, L, active(Want, Q), Name, T, Rest), Acc, Ls) |- sweep(I, J, Want, R, none, Rest, hold(K, L, active(Want, Q), Name, T, Acc), Ls) when Name != Want
    rule extended_waits_spent : sweep(I, J, Want, R, none, hold(K, L, spent(Want), Name, T, Rest), Acc, Ls) |- sweep(I, J, Want, R, none, Rest, hold(K, L, spent(Want), Name, T, Acc), Ls)
    rule last_lands : sweep(I, J, Want, R, some, hold(K, L, spent(Want), Name, T, Rest), Acc, Ls) |- sweep(I, J, Want, R, some, Rest, Acc, hold(K, L, pending, Want, end, Ls))
    rule last_moves : sweep(I, J, Want, R, some, hold(K, L, active(Want, Q), Name, T, Rest), Acc, Ls) |- sweep(I, J, Want, R, some, Rest, hold(K, L, Q, Name, T, Acc), Ls) when Name != Want
    rule keep_pending : sweep(I, J, Want, R, O, hold(K, L, pending, Name, T, Rest), Acc, Ls) |- sweep(I, J, Want, R, O, Rest, hold(K, L, pending, Name, T, Acc), Ls) when Name != Want
    rule keep_lasting : sweep(I, J, Want, R, O, hold(K, L, lasting, Name, T, Rest), Acc, Ls) |- sweep(I, J, Want, R, O, Rest, hold(K, L, lasting, Name, T, Acc), Ls) when Name != Want
    rule keep_active : sweep(I, J, Want, R, O, hold(K, L, active(Owner, Q), Name, T, Rest), Acc, Ls) |- sweep(I, J, Want, R, O, Rest, hold(K, L, active(Owner, Q), Name, T, Acc), Ls) when Name != Want && Owner != Want
    rule keep_spent : sweep(I, J, Want, R, O, hold(K, L, spent(Owner), Name, T, Rest), Acc, Ls) |- sweep(I, J, Want, R, O, Rest, hold(K, L, spent(Owner), Name, T, Acc), Ls) when Owner != Want
    rule keep_landed : sweep(I, J, Want, R, O, hold(K, L, landed(Owner), Name, T, Rest), Acc, Ls) |- sweep(I, J, Want, R, O, Rest, hold(K, L, landed(Owner), Name, T, Acc), Ls) when Owner != Want
    rule checked : sweep(I, J, Want, R, O, nil, Acc, Ls) |- landing(I, J, R, Ls, nil, Acc)
    rule land_skip : landing(I, J, R, hold(K, L, P, G, T, Ls), Sk, Store) |- landing(I, J, R, Ls, hold(K, L, P, G, T, Sk), Store)
    rule land_take : landing(I, J, R, hold(K, I, P, G, T, Ls), Sk, Store) |- regroup(K, J, R, Ls, Sk, Store)
    rule regroup_step : regroup(I, J, R, Ls, hold(K, L, P, G, T, Sk), Store) |- regroup(I, J, R, hold(K, L, P, G, T, Ls), Sk, Store)
    rule regrouped : regroup(I, J, R, Ls, nil, Store) |- landing(I, J, R, Ls, nil, Store)
    rule landed_all : landing(I, J, R, nil, nil, Store) |- state(I, J, derived, R, Store)
```

A grammar extends `Counting` and `Checking`. The [examples of persistent
features in the chart](../examples/occurrences.qvr.md) derive multiple
fronting with a persistent licensor and successive cyclic movement with a
persistent licensee, each with counterparts in which one count fails.

## References

- Graf, T., & Kostyszyn, K. (2021). Multiple wh-movement is not special: The subregular complexity of persistent features in Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2021*, 275–285. [doi:10.7275/2dfv-v219](https://doi.org/10.7275/2dfv-v219)

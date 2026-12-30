---
title: "A chart with a store of movers"
description: "Deduction signatures for Merge and Move over input positions, with a recursive store that holds any number of movers under the Shortest Move Constraint."
---

A chart parser must keep track of several phrases that are waiting to move at once. Remnant movement requires two: a phrase moves out of a larger phrase,
and the larger phrase then moves in turn. A clause in which a subject, an
object, and a wh phrase all move requires three. This module states Merge and
Move as rules of a [deduction](https://quivers.dev/guides/deduction/) whose
items contain a *store* of movers, that is, a list with one entry for each
phrase that is still waiting to move. The rules place no bound on the length
of the list. The Shortest Move Constraint sets the bound, and the rules
check it whenever they build a store.

The representation follows the recognizer of
[Harkema (2000, §§2–3)](https://aclanthology.org/2000.iwpt-1.13/), which
associates each chain with the interval it occupies after all of its moving
subparts have left. This interval delimits the chain's *narrow yield*. Harkema
shows that, for a grammar with $k$ licensees and an input of length $n$, there
are $O(n^{2k+2})$ such items and recognition takes $O(n^{4k+4})$ time, since
the Shortest Move Constraint allows at most $k$ chains to move at once. The
same count applies to the `state` items of this module under the signature
`Shortest`, since every entry of a store records one interval and the
constraint limits a store to $k$ entries. The module does not prove a time
bound for its auxiliary items, and a capacity above one admits more entries.

The signatures in this module cover selection, extraction, and overt movement.
[`mg.chart.spellout`](chart/spellout.qvr.md) adds covert, rightward, and
successive-cyclic movement, and
[`mg.chart.attachment`](chart/attachment.qvr.md) adds adjunction, coordination,
head movement, and hypotheses. A grammar extends the signatures it needs, and
the [recognizer](recognizer.qvr.md) uses the same rules with a lexicon and a
choice of rules given at run time.

Every signature below is a set of rules and declares no effects. The checker
establishes that each rule is well formed over the declared atoms and
constructors. The claims about which strings a grammar derives, and how many
derivations each has, are checked on particular sentences by the tests of the
[chart examples](examples/charts.qvr.md).

The module imports the shared chart as `G` and the feature constructors of
[`mg`](../mg.qvr.md#features-in-the-chart) as `M`.

```qvr
import grammar as G
import mg as M
```

## Items and stores

The principal item is a `state`, written

$$
[\,i, j\,]^{\tau}\ \gamma;\ \mu ,
$$

where $[i, j]$ delimits the narrow yield of the head, $\tau$ is `simple` for a
lexical expression and `derived` otherwise, $\gamma$ is the head's remaining
feature sequence, and $\mu$ is the store. A store is either `nil` or
`hold(K, L, P, F, T, Xs)`, an entry followed by the rest of the store. The entry
records the interval $[k, l]$ of a mover, its pronunciation status $\pi$
(`pending` until it is pronounced, or `silent` for a mover with no string),
its exposed licensee ${-}f$, and the rest
$\delta$ of its licensees. The entry is written $(k, l)\ \pi{:}{-}f\,\delta$. A `silent` entry has the
endpoints $(0, 0)$, which no rule reads.

The order of the entries follows the
[chain operations](operations.qvr.md#merge): a new mover enters at the front, and
Merge places the store of the selector before that of its argument. The order
does not affect which strings are derived. But an explicit proof depends on
it, since a proof identifies the mover that Move selects by its position among
the matching entries.

Every rule that builds a derived state does so through a `pool` item, which
combines two stores and enforces the *Shortest Move Constraint* (SMC). Under
the SMC of [Stabler (1997)](https://doi.org/10.1007/BFb0052152), no two entries
of a store may expose the same licensee. The judgment `capacity(N)`
generalizes the bound to at most $N$ entries per exposed licensee, where $N$ is
written in unary with `zero` and `succ`, and the signature `Shortest` provides
the bound of one. A grammar that extends `Stores` without `Shortest` must
provide exactly one `capacity` fact, since `check` has no conclusion without
one. With $\mathrm{exp}(\alpha)$ for the exposed licensee of an entry $\alpha$
and $\mu \sqcup \nu$ for the combination of the stores $\mu$ and $\nu$,

$$
\mu \sqcup \nu = \mu\,\nu
\quad \text{provided that} \quad
\bigl|\{\, \alpha \in \mu\,\nu : \mathrm{exp}(\alpha) = {-}f \,\}\bigr| \leq N
\ \text{for every } f ,
$$

and $\mu \sqcup \nu$ is undefined otherwise. When $\mu$ is empty, the
result is $\nu$, which already satisfies the bound, and `direct` returns it.
Otherwise the rules compute the concatenation in two passes. The first
reverses $\mu$ into an accumulator, and the second moves each entry of the
accumulator onto the front of $\nu$, after a `probe` has compared its exposed
licensee with every entry already there. A probe starts with the budget $N$,
spends one unit on each entry that exposes the same licensee, and admits the
new entry only if a unit remains. Each step is determined by the store it
reads, and so every combination of two stores has at most one derivation. A
semiring that counts derivations thus counts each derived state once per
choice of premises.

Since each argument enters a store only after both stores satisfy the bound, it
suffices to compare each new entry with the entries already present. The first
entry of $\mu$ to expose a given licensee is moved last, and so it is compared
with every other entry that exposes it.

The rules `seed` and `accept` connect states to the `span` items of the
[shared chart](../../../grammar/src/grammar.qvr.md).
The first turns a lexical `span` into a simple state with an empty store, and
the second turns a completed state into a `span` of its category:

$$
\frac{\mathrm{span}(i, j, \gamma)}{[\,i, j\,]^{\mathrm{simple}}\ \gamma;\ \epsilon}\ \texttt{seed}
\qquad
\frac{[\,i, j\,]^{\tau}\ c;\ \epsilon \qquad \mathrm{goal\_category}(c)}{\mathrm{span}(i, j, c)}\ \texttt{accept}
$$

The premise $\mathrm{goal\_category}(c)$ is a fact that the grammar provides,
and so only a completed state of a declared goal category becomes a `span`.

A signature for [head movement](chart/attachment.qvr.md#the-domain-of-head-movement)
keeps a head apart from the rest of its phrase until the head is incorporated.
In `state(i, j, derived, kept(P, R), Xs)`, the interval $[i, j]$ is that of the
head alone, `R` is its feature sequence, and `P` is the place of the other
material of the phrase: `nothing`, or `resting(k, l)` for the interval
$[k, l]$. One interval is enough, since what a head leaves behind is
contiguous in the end. A `placing` item adds an interval to `P` on one side:
`place_first`, `place_left`, and `place_right` compute the new place, and
`placed_join` and `placed_land` pass the result to `pool`, so that the
capacity applies. No kept item arises without the fact `enabled(heads)`,
which every rule that opens one requires: the opening rules of `HeadMovement`
and `MarkedHeadMovement`, `keep_conjoin` of `Coordination`, and `keep_assume`
of `Hypotheses`. A chart without the fact has the items described above and
no others.

The signature `Stores` contains the items, `seed`, `accept`, the rules
that combine two stores, and the rules that place material beside a kept
head, and `Shortest` fixes the capacity at one.

```qvr
#! Combine two stores in order, admitting each entry only while fewer than the
#! capacity of the entries already present expose the same licensee.
export deduction signature Stores deriving (Eq)
    extends M.Features, G.Goals
    atoms state, simple, derived, nil, pending, silent, kept, nothing, resting, placing, placed, beside, pool, rev, push, probe, capacity, zero, succ, join, land, enabled, heads, left, right
    constructor hold : Nat, Nat, Item, Item, Item, Item -> Item
    rule seed : span(I, J, next(F, R)) |- state(I, J, simple, next(F, R), nil)
    rule accept : state(I, J, Kind, next(Cat(Goal), end), nil), goal_category(Goal) |- span(I, J, Goal)
    rule direct : pool(I, J, R, M, nil, Ys) |- state(I, J, derived, R, Ys)
    rule gather : pool(I, J, R, M, hold(K, L, P, F, T, Xs), Ys) |- rev(I, J, R, M, Xs, hold(K, L, P, F, T, nil), Ys)
    rule reverse : rev(I, J, R, M, hold(K, L, P, F, T, Xs), Acc, Ys) |- rev(I, J, R, M, Xs, hold(K, L, P, F, T, Acc), Ys)
    rule reversed : rev(I, J, R, M, nil, Acc, Ys) |- push(I, J, R, M, Acc, Ys)
    rule settle : push(I, J, R, M, nil, Ys) |- state(I, J, derived, R, Ys)
    rule check : push(I, J, R, M, hold(K, L, P, F, T, Acc), Ys), capacity(N) |- probe(I, J, R, M, K, L, P, F, T, Acc, Ys, Ys, N)
    rule distinct : probe(I, J, R, M, K, L, P, F, T, Acc, Ys, hold(A, B, Q, G, U, Zs), N) |- probe(I, J, R, M, K, L, P, F, T, Acc, Ys, Zs, N) when F != G
    rule compete : probe(I, J, R, M, K, L, P, F, T, Acc, Ys, hold(A, B, Q, F, U, Zs), succ(N)) |- probe(I, J, R, M, K, L, P, F, T, Acc, Ys, Zs, N)
    rule admit : probe(I, J, R, M, K, L, P, F, T, Acc, Ys, nil, succ(N)) |- push(I, J, R, M, Acc, hold(K, L, P, F, T, Ys))
    rule place_first : placing(I, J, nothing, Side, K, L, R, M, Xs, Ys) |- placed(I, J, kept(resting(K, L), R), M, Xs, Ys)
    rule place_left : placing(I, J, resting(L, N), left, K, L, R, M, Xs, Ys) |- placed(I, J, kept(resting(K, N), R), M, Xs, Ys)
    rule place_right : placing(I, J, resting(N, K), right, K, L, R, M, Xs, Ys) |- placed(I, J, kept(resting(N, L), R), M, Xs, Ys)
    rule placed_join : placed(I, J, R, join, Xs, Ys) |- pool(I, J, R, join, Xs, Ys)
    rule placed_land : placed(I, J, R, land, Xs, Ys) |- pool(I, J, R, land, Xs, Ys)

#! The Shortest Move Constraint: one entry per exposed licensee.
export deduction signature Shortest
    extends Stores
    rule smc : |- capacity(succ(zero))
```

The mode `M` of a pool is `join` when Merge builds it and `land` when Move
builds it. The rules above treat both modes alike. The mode exists for the
[hypotheses](chart/attachment.qvr.md#slash-features), which identify two
missing expressions only when they are pooled at Merge.

## The domain of Merge

A complement or specifier that stays in its Merge position must be adjacent to
its selector. With $\mathrm{sel}^{d}(f)$ for a selector that the order of
selection assigns to the side $d$, the rule for an argument on the right is

$$
\frac{[\,i, h\,]^{\tau}\ \mathrm{sel}^{\mathrm{right}}(f)\,\gamma;\ \mu \qquad [\,h, j\,]\ f;\ \nu}
     {[\,i, j\,]^{\mathrm{derived}}\ \gamma;\ \mu \sqcup \nu}\ \texttt{merge\_right}
$$

and symmetrically for `merge_left`, where the argument occupies $[i, h]$ and
the selector $[h, j]$. In both rules the argument has no licensee left after
its category. A moving argument can be pronounced elsewhere, and so
`merge_moving` imposes no adjacency. The argument enters the store in front of
the selector's movers:

$$
\frac{[\,i, j\,]^{\tau}\ \mathrm{sel}^{d}(f)\,\gamma;\ \mu \qquad [\,u, v\,]\ f\ {-}g\,\delta;\ \nu}
     {[\,i, j\,]^{\mathrm{derived}}\ \gamma;\ ((u, v)\ \mathrm{pending}{:}{-}g\,\delta\ \mu) \sqcup \nu}\ \texttt{merge\_moving}
$$

If $\nu$ is not empty, the argument is a remnant: the phrase at $(u, v)$ will
move, and so will the phrases that have already left it. The
[remnant-movement grammar](examples/charts.qvr.md#remnant-movement) builds
such a store.

The order of selection is a relation `direction(τ, s, d)` between the status
$\tau$ of a selector, the form $s$ of its selector feature, and a side $d$. The
three forms are `Sel` (written `by_status`), `LeftSel` (`on_left`), and
`RightSel` (`on_right`). One rule for each form reads the relation, and the
order signatures below provide it as premise-free rules. The table gives the
side that each signature assigns to each combination of form and status, with
"(none)" where the signature has no rule and Merge thus cannot apply. The
sides are those of the `order` field of the
[chain operations](chains.qvr.md#choosing-the-rules).

| Signature | `Sel`, simple | `Sel`, derived | `LeftSel` | `RightSel`, simple | `RightSel`, derived |
|---|---|---|---|---|---|
| `Structural` | right | left | (none) | (none) | (none) |
| `HeadInitial` | right | right | (none) | (none) | (none) |
| `Directional` | (none) | (none) | left | right | (none) |
| `Flexible` | right | left | left | right | right |

The `argument` judgment records the status of the selector that may take an
argument. A lexical selector takes a complement with any store. A derived
selector takes a specifier according to the extraction policy, a fact
`specifiers(p)`. Under `transparent`, the specifier may contain movers, and
under `island`, its store must be empty, though the specifier itself can still
move. A grammar extends one order signature and one extraction signature.
Extending two order signatures that share an entry of the table would derive
the same `selects` item twice, and a semiring that counts derivations would
then count the derivation twice.

For a head kept apart, `keep_by_status`, `keep_on_left`, and `keep_on_right`
read the same relation, `keep_merge` puts an argument that stays in its Merge
position beside what the head has left, and `keep_moving` stores a moving
argument.

The rules of Merge are in `Selection`. The four order signatures and the two
extraction signatures, `Transparent` and `SpecifierIsland`, follow it and
each add only premise-free rules.

```qvr
#! The status of the selector determines which arguments it can take. A moving
#! argument enters the store with its submovers behind it.
export deduction signature Selection
    extends Stores
    atoms selects, argument, moving, keeps, direction, by_status, on_left, on_right, specifiers, transparent, island
    rule select_by_status : state(I, J, Kind, next(Sel(F), R), Xs), direction(Kind, by_status, Side) |- selects(I, J, Kind, Side, F, R, Xs)
    rule select_on_left : state(I, J, Kind, next(LeftSel(F), R), Xs), direction(Kind, on_left, Side) |- selects(I, J, Kind, Side, F, R, Xs)
    rule select_on_right : state(I, J, Kind, next(RightSel(F), R), Xs), direction(Kind, on_right, Side) |- selects(I, J, Kind, Side, F, R, Xs)
    rule complement : state(I, J, Kind, next(Cat(F), T), Ys) |- argument(I, J, simple, F, T, Ys)
    rule specifier : state(I, J, Kind, next(Cat(F), T), Ys), specifiers(transparent) |- argument(I, J, derived, F, T, Ys)
    rule island_specifier : state(I, J, Kind, next(Cat(F), T), nil), specifiers(island) |- argument(I, J, derived, F, T, nil)
    rule merge_right : selects(I, H, Kind, right, F, R, Xs), argument(H, J, Kind, F, end, Ys) |- pool(I, J, R, join, Xs, Ys)
    rule merge_left : selects(H, J, Kind, left, F, R, Xs), argument(I, H, Kind, F, end, Ys) |- pool(I, J, R, join, Xs, Ys)
    rule store_argument : argument(I, J, Kind, F, next(Lce(G), T), Ys) |- moving(I, J, Kind, F, G, T, Ys)
    rule merge_moving : selects(I, J, Kind, Side, F, R, Xs), moving(U, V, Kind, F, G, T, Ys) |- pool(I, J, R, join, hold(U, V, pending, G, T, Xs), Ys)
    rule keep_by_status : state(I, J, derived, kept(P, next(Sel(F), R)), Xs), direction(derived, by_status, Side) |- keeps(I, J, Side, F, P, R, Xs)
    rule keep_on_left : state(I, J, derived, kept(P, next(LeftSel(F), R)), Xs), direction(derived, on_left, Side) |- keeps(I, J, Side, F, P, R, Xs)
    rule keep_on_right : state(I, J, derived, kept(P, next(RightSel(F), R)), Xs), direction(derived, on_right, Side) |- keeps(I, J, Side, F, P, R, Xs)
    rule keep_merge : keeps(I, J, Side, F, P, R, Xs), argument(K, L, derived, F, end, Ys) |- placing(I, J, P, Side, K, L, R, join, Xs, Ys)
    rule keep_moving : keeps(I, J, Side, F, P, R, Xs), moving(U, V, derived, F, G, T, Ys) |- pool(I, J, kept(P, R), join, hold(U, V, pending, G, T, Xs), Ys)

#! A lexical head takes its first argument on the right and a derived head each
#! later argument on the left.
export deduction signature Structural
    extends Selection
    rule structural_complement : |- direction(simple, by_status, right)
    rule structural_specifier : |- direction(derived, by_status, left)

export deduction signature HeadInitial
    extends Selection
    rule initial_complement : |- direction(simple, by_status, right)
    rule initial_specifier : |- direction(derived, by_status, right)

export deduction signature Directional
    extends Selection
    rule directed_lexical_left : |- direction(simple, on_left, left)
    rule directed_derived_left : |- direction(derived, on_left, left)
    rule directed_lexical_right : |- direction(simple, on_right, right)

export deduction signature Flexible
    extends Selection
    rule flexible_complement : |- direction(simple, by_status, right)
    rule flexible_specifier : |- direction(derived, by_status, left)
    rule flexible_lexical_left : |- direction(simple, on_left, left)
    rule flexible_derived_left : |- direction(derived, on_left, left)
    rule flexible_lexical_right : |- direction(simple, on_right, right)
    rule flexible_derived_right : |- direction(derived, on_right, right)

export deduction signature Transparent
    extends Selection
    rule transparent_specifiers : |- specifiers(transparent)

export deduction signature SpecifierIsland
    extends Selection
    rule island_specifiers : |- specifiers(island)
```

## The domain of Move

A licensor on a derived head finds its licensee by walking the store. The
walk is a `seek` item, which holds the entries it has passed in reverse
order. It passes an entry that exposes another licensee (`bypass`), and at an
entry that exposes the licensor's feature it can either take the entry
(`take`) or pass it (`pass`). The walk then returns the passed entries to the
store in their original order (`restore`), and the resulting `found` item
records the head, the chosen mover, and the remaining store. Under the SMC a
store has at most one matching entry, and no rule applies to a walk that has
passed it. Under a larger capacity, each matching entry gives a separate
derivation, and the number of matching entries passed is the index that an
explicit proof records.

For a mover that has a string, Move has two rules, one for a mover that checks
its last licensee and one for a mover that has a further licensee. In both, the found entry is written
between the entries $\mu$ before it and the entries $\mu'$ after it:

$$
\frac{[\,k, j\,]^{\mathrm{derived}}\ {+}f\,\gamma;\ \mu,\ (i, k)\ \mathrm{pending}{:}{-}f,\ \mu'}
     {[\,i, j\,]^{\mathrm{derived}}\ \gamma;\ \mu\,\mu'}\ \texttt{move\_final}
$$

$$
\frac{[\,i, j\,]^{\mathrm{derived}}\ {+}f\,\gamma;\ \mu,\ (k, l)\ \mathrm{pending}{:}{-}f\,{-}g\,\delta,\ \mu'}
     {[\,i, j\,]^{\mathrm{derived}}\ \gamma;\ ((k, l)\ \mathrm{pending}{:}{-}g\,\delta) \sqcup \mu\,\mu'}\ \texttt{move\_again}
$$

A mover that checks its last licensee must end where the head begins, and the
resulting head interval covers both. A mover with a further licensee keeps its
interval and returns to the front of the store under its new exposed feature,
through the same pool that Merge uses. An intermediate Move can thus violate
the constraint. If another entry already exposes the newly exposed ${-}g$,
the pool admits the mover only under a larger capacity. The
[chain operations](locality.qvr.md#locality) enforce this restriction at the
same step.

Both rules require a `pending` mover and the mode `overt`. `silent_final` and
`silent_again` are their counterparts for a `silent` mover, which needs no
adjacency. For a head kept apart, `keep_attract`, `keep_final`, `keep_again`,
`keep_silent_final`, and `keep_silent_again` state the same steps in the mode
`beside(overt)`, in which a mover that checks its last licensee lands at the
left edge of the rest of the phrase and not of the head. The other modes and
the status `fixed` belong to
[`mg.chart.spellout`](chart/spellout.qvr.md).

```qvr
#! Walk the store to an entry that exposes the licensor's feature. The entries
#! passed on the way return to the store in their original order.
export deduction signature Movement
    extends Stores
    atoms seek, found, restore, overt
    rule attract : state(I, J, derived, next(Lic(F), R), Xs) |- seek(I, J, overt, F, R, Xs, nil)
    rule bypass : seek(I, J, Mode, F, R, hold(K, L, P, G, T, Xs), Ys) |- seek(I, J, Mode, F, R, Xs, hold(K, L, P, G, T, Ys)) when F != G
    rule pass : seek(I, J, Mode, F, R, hold(K, L, P, F, T, Xs), Ys) |- seek(I, J, Mode, F, R, Xs, hold(K, L, P, F, T, Ys))
    rule take : seek(I, J, Mode, F, R, hold(K, L, P, F, T, Xs), Ys) |- restore(I, J, Mode, F, R, K, L, P, T, Ys, Xs)
    rule put_back : restore(I, J, Mode, F, R, K, L, P, T, hold(A, B, Q, G, U, Ys), Xs) |- restore(I, J, Mode, F, R, K, L, P, T, Ys, hold(A, B, Q, G, U, Xs))
    rule restored : restore(I, J, Mode, F, R, K, L, P, T, nil, Xs) |- found(I, J, Mode, F, R, K, L, P, T, Xs)
    rule move_final : found(K, J, overt, F, R, I, K, pending, end, Xs) |- state(I, J, derived, R, Xs)
    rule move_again : found(I, J, overt, F, R, K, L, pending, next(Lce(G), T), Xs) |- pool(I, J, R, land, hold(K, L, pending, G, T, nil), Xs)
    rule silent_final : found(I, J, overt, F, R, K, L, silent, end, Xs) |- state(I, J, derived, R, Xs)
    rule silent_again : found(I, J, overt, F, R, K, L, silent, next(Lce(G), T), Xs) |- pool(I, J, R, land, hold(K, L, silent, G, T, nil), Xs)
    rule keep_attract : state(I, J, derived, kept(P, next(Lic(F), R)), Xs) |- seek(I, J, beside(overt), F, kept(P, R), Xs, nil)
    rule keep_final : found(I, J, beside(overt), F, kept(P, R), K, L, pending, end, Xs) |- placing(I, J, P, left, K, L, R, land, nil, Xs)
    rule keep_again : found(I, J, beside(overt), F, R, K, L, pending, next(Lce(G), T), Xs) |- pool(I, J, R, land, hold(K, L, pending, G, T, nil), Xs)
    rule keep_silent_final : found(I, J, beside(overt), F, R, K, L, silent, end, Xs) |- state(I, J, derived, R, Xs)
    rule keep_silent_again : found(I, J, beside(overt), F, R, K, L, silent, next(Lce(G), T), Xs) |- pool(I, J, R, land, hold(K, L, silent, G, T, nil), Xs)
```

The [chart examples](examples/charts.qvr.md) choose selection and extraction
rules, declare their goal categories, and count the derivations of a sentence
with remnant movement. Those counts are checked for the sentences of that
page only.

## References

- Harkema, H. (2000). A recognizer for minimalist grammars. *Proceedings of the Sixth International Workshop on Parsing Technologies*, 111–122. [aclanthology.org/2000.iwpt-1.13](https://aclanthology.org/2000.iwpt-1.13/)
- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)

---
title: "Third Merge in the chart"
description: "A chart signature for Schneider's Third Merge: a hidden pivot that a secondary root carries, amalgams that dock as one constituent, and linked pairs that resolve as parasitic gaps."
---

Some constructions appear to share one constituent between two clauses, neither
of which contains the other, and a chart grammar must let a selector in one
clause reach a nominal inside the other without making the second clause an
argument. [Schneider (2023, §3 and Figure 2)](https://doi.org/10.7275/vdc6-2286)
adds to minimalist grammars a selector $\#f$ and a pivot feature, which a
nominal bears after its category. He prints the pivot feature as an equals
sign struck through, followed by a second copy of the category. We write it
${\neq}f$, as in $\textit{cats} :: n.{\neq}n$: the sign marks a feature and
states no inequality. Merge4 hides
a pivot inside a *secondary root*, which keeps growing while the pivot is
inaccessible to it, and Third Merge then connects a selector in the main root
with the pivot. This module states his rules over the items of
[the chart](../chart.qvr.md), under which an amalgam docks as one constituent
and a linked pair resolves as a parasitic gap. The [functions of `mg.third`](../third.qvr.md)
state the same proposal over chains.

The module imports the chart signatures as `C`.

```qvr
import mg.chart as C
```

## Hidden pivots and linked pairs

An expression of Schneider's system can contain one bracketed pivot $\omega$,
written $[t : \psi\gamma, \mu_1, \ldots, \mu_m]$: the pivot's string, its
remaining features beginning with ${\neq}f$, and its own movers. An item of the
chart records $\omega$ in its feature slot, as `rooted(piv(k, l, ψγ, μ), δ)`,
where $[k, l]$ is the pivot's interval and $\delta$ the head's remaining
features. The base rules read only feature sequences that begin with `next`,
so no base rule applies to a rooted item, and the rules below restate for
rooted items exactly the steps that Schneider's Figure 2 allows: the rooted
selector of Merge2 and of Merge3 in specifier position, the rooted complement
of Merge1, and Move. A rooted item is never accepted, since the goal requires a
plain category.

The second kind of bracket, $[t : \varsigma\gamma, u : \varepsilon]$, which
Third Merge creates for a pivot that still has to move, stands among the
chains of an expression (Schneider's Figure 2 writes it in the list of
chains). The chart puts it in the store as an entry whose status is
`paired(a, b, ςγ)`, recording the host's interval and features, and whose
licensee is the pivot's next licensee. The [Shortest Move
Constraint](../chart.qvr.md#items-and-stores) thus counts the pivot's licensee
among the movers, and the base Move, which lands only `pending` entries,
cannot finish the pivot's movement while it is bound.

A grammar states which categories can host a moving pivot, Schneider's
$\varsigma \in \{n, c\}$, with premise-free rules for `root_category`. A
completed secondary root has the goal category.

```qvr
#! Schneider's Third Merge: Merge4 hides a pivot in a secondary root, and Third
#! Merge connects a selector with it as an amalgam or a linked pair.
export deduction signature ThirdMerge
    extends C.Selection, C.Movement
    atoms Seek, Pivot, rooted, none, seeks, nominal, root_category, wrap, pick, picked, linked
    constructor piv : Nat, Nat, Item, Item -> Item
    constructor paired : Nat, Nat, Item -> Item
    rule seek_plain : state(I, J, Kind, next(Seek(F), R), Xs), direction(Kind, by_status, Side) |- seeks(I, J, Kind, Side, F, R, Xs, none)
    rule seek_rooted : state(I, J, Kind, rooted(Om, next(Seek(F), R)), Xs), direction(Kind, by_status, Side) |- seeks(I, J, Kind, Side, F, R, Xs, Om)
    rule select_rooted : state(I, J, Kind, rooted(Om, next(Sel(F), R)), Xs), direction(Kind, by_status, Side) |- selects(I, J, Kind, Side, F, rooted(Om, R), Xs)
    rule attract_rooted : state(I, J, derived, rooted(Om, next(Lic(F), R)), Xs) |- seek(I, J, overt, F, rooted(Om, R), Xs, nil)
    rule wrap_plain : wrap(I, J, R, M, Xs, Ys, none) |- pool(I, J, R, M, Xs, Ys)
    rule wrap_rooted : wrap(I, J, R, M, Xs, Ys, piv(K, L, P, Ps)) |- pool(I, J, rooted(piv(K, L, P, Ps), R), M, Xs, Ys)
```

## Merge4 and the rooted complement

Merge4 applies when a lexical selector ${=}f$ takes as its complement an
expression whose category $f$ is followed by ${\neq}f$:

$$
\frac{s :: {=}f\,\delta \qquad t \cdot f\,\psi\gamma,\ \alpha_1, \ldots, \alpha_k}
     {s : \delta,\ [t : \psi\gamma,\ \alpha_1, \ldots, \alpha_k]}\ \texttt{merge4}
$$

The pivot is not pronounced where it is selected, so the result keeps the
selector's interval, and the pivot's interval is recorded in the bracket and
constrained only when the pivot is connected. Merge1 with a rooted complement
passes the bracket up to the lexical selector; Schneider bans a bracket in a
specifier and in a moving argument, and no rule below admits either.

```qvr
#! Merge4 hides a pivot; Merge1 passes a hidden pivot up from a complement.
export deduction signature Hiding
    extends ThirdMerge
    rule merge4 : selects(I, H, simple, Side, F, R, nil), state(K, L, Kind, next(Cat(F), next(Pivot(F), G)), As) |- pool(I, H, rooted(piv(K, L, next(Pivot(F), G), As), R), join, nil, nil)
    rule merge1_rooted_right : selects(I, H, simple, right, F, R, Xs), state(H, J, Kind, rooted(Om, next(Cat(F), end)), Ys) |- pool(I, J, rooted(Om, R), join, Xs, Ys)
    rule merge1_rooted_left : selects(H, J, simple, left, F, R, Xs), state(I, H, Kind, rooted(Om, next(Cat(F), end)), Ys) |- pool(I, J, rooted(Om, R), join, Xs, Ys)
```

## Third Merge

A selector $\#f$ connects with a pivot in one of three configurations. In the
first, 3merge-1 to 3merge-3, the pivot is a nominal $t \cdot f.{\neq}f$ that no
secondary root has grown on, and the selector treats it as an ordinary
argument of category $f$, attached on its side or stored if it has licensees.
In the second, 3merge-1′ and 3merge-2′, the argument is a completed secondary
root $t : c$ whose hidden pivot $u$ has no feature left but ${\neq}f$. The clause
and its pivot are pronounced together, the pivot last, in the position of the
argument, and the pivot's movers join the selector's store. In the third,
3merge-4, the hidden pivot still has licensees, $u : {\neq}f\,\varepsilon$, and the
secondary root $t : \varsigma\gamma$ is a clause or a nominal. The selector's
feature is checked, the pivot's movers are released into its store, and the
linked pair $[t : \varsigma\gamma, u : \varepsilon]$ joins the store:

$$
\frac{s \cdot \#f\,\delta,\ \omega,\ \alpha_1, \ldots, \alpha_k \qquad t : \varsigma\gamma,\ [u : {\neq}f\,\varepsilon,\ \iota_1, \ldots, \iota_\ell]}
     {s : \delta,\ \omega,\ [t : \varsigma\gamma,\ u : \varepsilon],\ \iota_1, \ldots, \iota_\ell,\ \alpha_1, \ldots, \alpha_k}\ \texttt{3merge-4}
$$

In every configuration the selector may itself carry a bracket $\omega$, which
`wrap` restores around its remaining features.

```qvr
#! Third Merge of a bare pivot, of a completed amalgam, and of a pivot that must
#! move.
export deduction signature Connection
    extends ThirdMerge
    rule pivot_complement : state(I, J, Kind, next(Cat(F), next(Pivot(F), T)), Ys) |- nominal(I, J, simple, F, T, Ys)
    rule pivot_specifier : state(I, J, Kind, next(Cat(F), next(Pivot(F), T)), Ys), specifiers(transparent) |- nominal(I, J, derived, F, T, Ys)
    rule pivot_island_specifier : state(I, J, Kind, next(Cat(F), next(Pivot(F), T)), nil), specifiers(island) |- nominal(I, J, derived, F, T, nil)
    rule third_right : seeks(I, H, Kind, right, F, R, Xs, Om), nominal(H, J, Kind, F, end, Ys) |- wrap(I, J, R, join, Xs, Ys, Om)
    rule third_left : seeks(H, J, Kind, left, F, R, Xs, Om), nominal(I, H, Kind, F, end, Ys) |- wrap(I, J, R, join, Xs, Ys, Om)
    rule third_moving : seeks(I, J, Kind, Side, F, R, Xs, Om), nominal(U, V, Kind, F, next(Lce(G), T), Ys) |- wrap(I, J, R, join, hold(U, V, pending, G, T, Xs), Ys, Om)
    rule amalgam_right : seeks(I, A, Kind, right, F, R, Xs, Om), state(A, K, derived, rooted(piv(K, J, next(Pivot(F), end), As), next(Cat(Goal), end)), nil), goal_category(Goal) |- wrap(I, J, R, join, Xs, As, Om)
    rule amalgam_left : state(A, K, derived, rooted(piv(K, H, next(Pivot(F), end), As), next(Cat(Goal), end)), nil), goal_category(Goal), seeks(H, J, Kind, left, F, R, Xs, Om) |- wrap(A, J, R, join, Xs, As, Om)
    rule link : seeks(I, J, Kind, Side, F, R, Xs, Om), state(A, B, derived, rooted(piv(K, L, next(Pivot(F), next(Lce(G), T)), Is), next(Cat(Host), Gamma)), nil), root_category(Host) |- wrap(I, J, R, join, hold(K, L, paired(A, B, next(Cat(Host), Gamma)), G, T, Is), Xs, Om)
```

## Moving a bound pivot and reintroducing its host

While the pair is in the store, a licensor that matches the pivot's next
licensee checks it when the pivot has a further licensee (move3), and the pair
stays bound. The base Move reaches the pair's entry with its `seek` walk, and
`move3` puts it back with its next licensee:

$$
\frac{s : {+}f\,\delta,\ \omega,\ \ldots,\ [t : \varsigma\gamma,\ u : {-}f\,\varepsilon],\ \ldots}
     {s : \delta,\ \omega,\ \ldots,\ [t : \varsigma\gamma,\ u : \varepsilon],\ \ldots}\ \texttt{move3}
$$

A derived selector for the host's category reintroduces the host. The walk
`pick` passes over the ordinary movers of the store to the pair, which it
removes, and `picked` puts the passed movers back. If the host has no
licensee, chain-merge1 attaches it as a specifier on the left and the pivot
becomes an ordinary mover; if it has licensees, chain-merge2 stores both.

```qvr
#! move3 checks a nonfinal licensee of a bound pivot; chain-merge reintroduces
#! the host and releases the pivot.
export deduction signature Reintroduction
    extends ThirdMerge
    rule move3 : found(I, J, overt, F, R, K, L, paired(A, B, Host), next(Lce(G), T), Xs) |- pool(I, J, R, land, hold(K, L, paired(A, B, Host), G, T, nil), Xs)
    rule pick_start : selects(I, J, derived, Side, Cat0, R, Xs) |- pick(I, J, Cat0, R, Xs, nil)
    rule pick_pass : pick(I, J, Cat0, R, hold(K, L, pending, G, T, Xs), Acc) |- pick(I, J, Cat0, R, Xs, hold(K, L, pending, G, T, Acc))
    rule pick_pair : pick(I, J, Cat0, R, hold(K, L, paired(A, B, next(Cat(Cat0), Beta)), G, T, Xs), Acc) |- picked(I, J, R, A, B, Beta, K, L, G, T, Xs, Acc)
    rule picked_back : picked(I, J, R, A, B, Beta, K, L, G, T, Xs, hold(K2, L2, P2, G2, T2, Acc)) |- picked(I, J, R, A, B, Beta, K, L, G, T, hold(K2, L2, P2, G2, T2, Xs), Acc)
    rule picked_all : picked(I, J, R, A, B, Beta, K, L, G, T, Xs, nil) |- linked(I, J, R, A, B, Beta, K, L, G, T, Xs)
    rule chain_merge1 : linked(I, J, R, A, I, end, K, L, G, T, Xs) |- pool(A, J, R, join, hold(K, L, pending, G, T, nil), Xs)
    rule chain_merge2 : linked(I, J, R, A, B, next(Lce(H), T2), K, L, G, T, Xs) |- pool(I, J, R, join, hold(A, B, pending, H, T2, hold(K, L, pending, G, T, nil)), Xs)
```

A grammar extends `Hiding`, `Connection`, and `Reintroduction`. The
[Third Merge examples](../examples/amalgams.qvr.md) derive a Horn amalgam on
either side of its selector, extraction out of a pivot into the main root, and
a parasitic gap, each with counterparts in which one requirement fails.

## References

- Schneider, J. (2023). A third structure building operation for Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2023*, 6–14. [doi:10.7275/vdc6-2286](https://doi.org/10.7275/vdc6-2286)

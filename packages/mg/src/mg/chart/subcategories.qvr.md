---
title: "Subcategories in the chart"
description: "A chart signature for Torr's subcategorized features: requirements checked against properties at Merge and Move, and variables that pass checked information to later positions of a head."
---

Case, agreement, and lexical selection restrict which features may check each
other without changing the features' names, and a chart grammar must state
those restrictions without splitting a licensee into several. Following
[Torr (2018, §§3.1–3.3)](https://doi.org/10.18653/v1/P18-1055), a feature
bears a list of marks: *properties*, which the feature has; *requirements*,
which a selector or licensor imposes on the category or licensee that it
checks; and *variables*, which link positions of one lexical item. This module
states the checking of requirements and the passing of marks through variables
as rules over the items of [the chart](../chart.qvr.md). The functions
[`allows` and `percolate`](../selection.qvr.md) state the same definitions
over chains.

The module imports the chart signatures as `C`.

```qvr
import mg.chart as C
```

## Marked features

A marked feature is `Marked(f, m)`, where `f` is a feature of the [base
signature](../../mg.qvr.md#features-in-the-chart) and `m` a list of marks built from `mark` and `bare`.
A mark is `property(p)`, `require(q)`, or `variable(x)`, and a requirement is
`present(p)`, `absent(p)`, or `either(q, r)`. Torr's
$\textit{helps} :: d\{{+}\mathrm{ACC}\}{=}\ v\{{+}\mathrm{3SG}.\mathrm{PRES}\}$
is thus

```
next(Marked(Sel(D), mark(require(present(acc)), bare)),
     next(Marked(Cat(V), mark(require(present(sg3)), mark(property(pres), bare))), end))
```

The base rules read only unmarked features, so a grammar that extends this
signature writes every feature as a marked one, with `bare` where a feature has
no marks. The rules below then give marked features the same Merge, Move, and
goal as the base signature, and add two steps to each Merge and Move: the
selector's or licensor's requirements are tested against the marks of the
feature that it checks, and the marks of that feature are passed to every later
position of the checking head that shares a variable with the checking
feature. A licensee's marks travel with it in the store, in the tail
`with(m, t)` of its entry, so that the store's entry is still named by the
licensee alone and the [Shortest Move
Constraint](../chart.qvr.md#items-and-stores) compares base names, as Torr
requires.

```qvr
#! Torr's subcategorized features: requirements tested against properties at
#! Merge and Move, and variables that pass checked marks to later positions.
export deduction signature Subcategories
    extends C.Selection, C.Movement
    atoms Marked, mark, bare, property, require, variable, present, absent, either, need, forbid, with, marked, mselects, margument, test, eval, look, result, yes, no, then_test, then_or, walk, share, scan, copy, flip, unite, among, rebuild
    constructor ctx : Int * Int * Item * Item * Item * Item * Item * Item -> Item
    rule marked_accept : state(I, J, Kind, next(Marked(Cat(Goal), M), end), nil), goal_category(Goal) |- span(I, J, Goal)
    rule marked_select_by_status : state(I, J, Kind, next(Marked(Sel(F), Mp), R), Xs), direction(Kind, by_status, Side) |- mselects(I, J, Kind, Side, F, Mp, R, Xs)
    rule marked_select_on_left : state(I, J, Kind, next(Marked(LeftSel(F), Mp), R), Xs), direction(Kind, on_left, Side) |- mselects(I, J, Kind, Side, F, Mp, R, Xs)
    rule marked_select_on_right : state(I, J, Kind, next(Marked(RightSel(F), Mp), R), Xs), direction(Kind, on_right, Side) |- mselects(I, J, Kind, Side, F, Mp, R, Xs)
    rule marked_complement : state(I, J, Kind, next(Marked(Cat(F), Mn), T), Ys) |- margument(I, J, simple, F, Mn, T, Ys)
    rule marked_specifier : state(I, J, Kind, next(Marked(Cat(F), Mn), T), Ys), specifiers(transparent) |- margument(I, J, derived, F, Mn, T, Ys)
    rule marked_island_specifier : state(I, J, Kind, next(Marked(Cat(F), Mn), T), nil), specifiers(island) |- margument(I, J, derived, F, Mn, T, nil)
    rule marked_merge_right : mselects(I, H, Kind, right, F, Mp, R, Xs), margument(H, J, Kind, F, Mn, end, Ys) |- test(ctx(I, J, R, join, Xs, Ys, Mp, Mn), Mp)
    rule marked_merge_left : mselects(H, J, Kind, left, F, Mp, R, Xs), margument(I, H, Kind, F, Mn, end, Ys) |- test(ctx(I, J, R, join, Xs, Ys, Mp, Mn), Mp)
    rule marked_merge_moving : mselects(I, J, Kind, Side, F, Mp, R, Xs), margument(U, V, Kind, F, Mn, next(Marked(Lce(G), Ml), T), Ys) |- test(ctx(I, J, R, join, hold(U, V, pending, G, with(Ml, T), Xs), Ys, Mp, Mn), Mp)
    rule marked_attract : state(I, J, derived, next(Marked(Lic(F), Mp), R), Xs) |- seek(I, J, marked(Mp), F, R, Xs, nil)
    rule marked_move_final : found(K, J, marked(Mp), F, R, I, K, pending, with(Mn, end), Xs) |- test(ctx(I, J, R, land, nil, Xs, Mp, Mn), Mp)
    rule marked_move_again : found(I, J, marked(Mp), F, R, K, L, pending, with(Mn, next(Marked(Lce(G), Ml), T)), Xs) |- test(ctx(I, J, R, land, hold(K, L, pending, G, with(Ml, T), nil), Xs, Mp, Mn), Mp)
```

## Testing requirements

The requirements of the checking feature are read in order, and properties and
variables on it are passed over, since a requirement on a category or licensee
and a property on a selector or licensor are inert
([Torr, 2018, §3.1](https://doi.org/10.18653/v1/P18-1055)). Each requirement is
evaluated against the marks $N$ of the checked feature to `yes` or `no`:
$\mathrm{present}(p)$ is `yes` when $N$ contains the property $p$,
$\mathrm{absent}(p)$ when it does not, and $\mathrm{either}(q, r)$ is $q$'s
verdict when that is `yes` and $r$'s otherwise. A continuation records what
follows a verdict: `then_test(m)` resumes the test with the remaining marks
$m$ on `yes` and stops on `no`, and `then_or(r, k)` evaluates $r$ on `no`. The
scan of $N$, which records with `need` or `forbid` whether the property must be
present or absent, stops at the first occurrence of the property, so that every
verdict has exactly one derivation and the requirements do not multiply the
count of a derivation.

```qvr
#! Each requirement of the checking feature is evaluated against the marks of
#! the checked feature; one derivation per verdict.
export deduction signature Requirements
    extends Subcategories
    rule test_property : test(Cx, mark(property(Name), Ms)) |- test(Cx, Ms)
    rule test_variable : test(Cx, mark(variable(Name), Ms)) |- test(Cx, Ms)
    rule test_require : test(Cx, mark(require(Q), Ms)) |- eval(Cx, Q, then_test(Ms))
    rule eval_either : eval(Cx, either(Q, Alt), K) |- eval(Cx, Q, then_or(Alt, K))
    rule eval_present : eval(ctx(I, J, R, Mo, Xs, Ys, Mp, Mn), present(Name), K) |- look(ctx(I, J, R, Mo, Xs, Ys, Mp, Mn), need, Name, Mn, K)
    rule eval_absent : eval(ctx(I, J, R, Mo, Xs, Ys, Mp, Mn), absent(Name), K) |- look(ctx(I, J, R, Mo, Xs, Ys, Mp, Mn), forbid, Name, Mn, K)
    rule look_other_property : look(Cx, Pol, Name, mark(property(Other), Ms), K) |- look(Cx, Pol, Name, Ms, K) when Name != Other
    rule look_requirement : look(Cx, Pol, Name, mark(require(Q), Ms), K) |- look(Cx, Pol, Name, Ms, K)
    rule look_variable : look(Cx, Pol, Name, mark(variable(Other), Ms), K) |- look(Cx, Pol, Name, Ms, K)
    rule present_found : look(Cx, need, Name, mark(property(Name), Ms), K) |- result(Cx, yes, K)
    rule absent_found : look(Cx, forbid, Name, mark(property(Name), Ms), K) |- result(Cx, no, K)
    rule present_missing : look(Cx, need, Name, bare, K) |- result(Cx, no, K)
    rule absent_missing : look(Cx, forbid, Name, bare, K) |- result(Cx, yes, K)
    rule satisfied : result(Cx, yes, then_test(Ms)) |- test(Cx, Ms)
    rule first_holds : result(Cx, yes, then_or(Alt, K)) |- result(Cx, yes, K)
    rule first_fails : result(Cx, no, then_or(Alt, K)) |- eval(Cx, Alt, K)
```

## Passing marks through variables

Once every requirement holds, the rest $R$ of the checking head's features is
walked from left to right. A position whose marks $M$ share a variable with
the checking feature's marks $M^{+}$ receives the marks $N$ of the checked
feature, as the union $M \cup (N \setminus \mathrm{Var})$ in which the copied
marks precede those of $M$ and a mark already present is not added again
([`percolate`](../selection.qvr.md#percolation)). Every other position is kept
as it is. The test for a shared variable takes the variables of $M^{+}$ in
order and stops at the first that $M$ contains. The union reverses $N$ and adds
its marks from the last to the first, so that each added mark goes in front.
The walk builds the new feature sequence in reverse, and `rebuild` turns it
around and passes it, with the stores recorded in the context, to the `pool`
of [the chart](../chart.qvr.md#items-and-stores), which applies the Shortest
Move Constraint.

```qvr
#! Checked marks pass to the later positions of the checking head that share a
#! variable with the checking feature.
export deduction signature Percolation
    extends Requirements
    rule tested : test(ctx(I, J, R, Mo, Xs, Ys, Mp, Mn), bare) |- walk(ctx(I, J, R, Mo, Xs, Ys, Mp, Mn), end, R)
    rule walk_position : walk(ctx(I, J, R0, Mo, Xs, Ys, Mp, Mn), Acc, next(Marked(B, M), R)) |- share(ctx(I, J, R0, Mo, Xs, Ys, Mp, Mn), Acc, B, M, R, Mp)
    rule walked : walk(Cx, Acc, end) |- rebuild(Cx, Acc, end)
    rule share_property : share(Cx, Acc, B, M, R, mark(property(Name), Rest)) |- share(Cx, Acc, B, M, R, Rest)
    rule share_requirement : share(Cx, Acc, B, M, R, mark(require(Q), Rest)) |- share(Cx, Acc, B, M, R, Rest)
    rule share_variable : share(Cx, Acc, B, M, R, mark(variable(Var), Rest)) |- scan(Cx, Acc, B, M, R, Rest, Var, M)
    rule unshared : share(Cx, Acc, B, M, R, bare) |- walk(Cx, next(Marked(B, M), Acc), R)
    rule scan_found : scan(Cx, Acc, B, M, R, Rest, Var, mark(variable(Var), Tail)) |- copy(Cx, Acc, B, M, R)
    rule scan_other_variable : scan(Cx, Acc, B, M, R, Rest, Var, mark(variable(OtherVar), Tail)) |- scan(Cx, Acc, B, M, R, Rest, Var, Tail) when Var != OtherVar
    rule scan_property : scan(Cx, Acc, B, M, R, Rest, Var, mark(property(Name), Tail)) |- scan(Cx, Acc, B, M, R, Rest, Var, Tail)
    rule scan_requirement : scan(Cx, Acc, B, M, R, Rest, Var, mark(require(Q), Tail)) |- scan(Cx, Acc, B, M, R, Rest, Var, Tail)
    rule scan_end : scan(Cx, Acc, B, M, R, Rest, Var, bare) |- share(Cx, Acc, B, M, R, Rest)
    rule copy_start : copy(ctx(I, J, R0, Mo, Xs, Ys, Mp, Mn), Acc, B, M, R) |- flip(ctx(I, J, R0, Mo, Xs, Ys, Mp, Mn), Acc, B, M, R, Mn, bare)
    rule flip_step : flip(Cx, Acc, B, M, R, mark(Name, Rest), Rev) |- flip(Cx, Acc, B, M, R, Rest, mark(Name, Rev))
    rule flipped : flip(Cx, Acc, B, M, R, bare, Rev) |- unite(Cx, Acc, B, M, R, Rev)
    rule unite_variable : unite(Cx, Acc, B, M, R, mark(variable(Var), Rev)) |- unite(Cx, Acc, B, M, R, Rev)
    rule unite_property : unite(Cx, Acc, B, M, R, mark(property(Name), Rev)) |- among(Cx, Acc, B, M, R, Rev, property(Name), M)
    rule unite_requirement : unite(Cx, Acc, B, M, R, mark(require(Q), Rev)) |- among(Cx, Acc, B, M, R, Rev, require(Q), M)
    rule among_found : among(Cx, Acc, B, M, R, Rev, Name, mark(Name, Tail)) |- unite(Cx, Acc, B, M, R, Rev)
    rule among_other : among(Cx, Acc, B, M, R, Rev, Name, mark(Other, Tail)) |- among(Cx, Acc, B, M, R, Rev, Name, Tail) when Name != Other
    rule among_end : among(Cx, Acc, B, M, R, Rev, Name, bare) |- unite(Cx, Acc, B, mark(Name, M), R, Rev)
    rule united : unite(Cx, Acc, B, M, R, bare) |- walk(Cx, next(Marked(B, M), Acc), R)
    rule rebuild_step : rebuild(Cx, next(F, Acc), Built) |- rebuild(Cx, Acc, next(F, Built))
    rule rebuilt : rebuild(ctx(I, J, R, Mo, Xs, Ys, Mp, Mn), end, Built) |- pool(I, J, Built, Mo, Xs, Ys)
```

A grammar extends `Percolation`, which includes the other two signatures. The
[subcategory examples](../examples/subcategories.qvr.md) derive Torr's *he
helps him* and reject the strings in which a case or agreement requirement
fails.

## References

- Torr, J. (2018). Constraining MGbank: Agreement, l-selection and supertagging in Minimalist Grammars. *Proceedings of the 56th Annual Meeting of the Association for Computational Linguistics (Volume 1: Long Papers)*, 590–600. [doi:10.18653/v1/P18-1055](https://doi.org/10.18653/v1/P18-1055)

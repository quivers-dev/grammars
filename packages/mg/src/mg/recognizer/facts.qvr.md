---
title: "A lexicon as input facts"
description: "Translates a runtime lexicon, a token list, and a Rules record into the facts of the recognizer's deduction."
---

How does a deduction with a fixed set of rules parse with a lexicon that is
known only at run time? The [recognizer](../recognizer.qvr.md) runs the rules
of [the chart](../chart.qvr.md) on such a lexicon, and its deduction thus has
no lexical rules of its own. A lexical entry becomes a fact that places the
entry at a position of the input, and the choices of a `Rules` record become
the facts that the order, extraction, and pronunciation rules read. This
module defines that deduction and the translation into its facts.

The fence below imports the chart signatures, the chain values, and the
`Entry` type of [`mg.derivations`](../derivations.qvr.md), and declares the
one-element object `Domain` over which the deduction is stated.

```qvr
import mg.chart as C
import mg.chart.spellout as Spellout
import mg.chains as M
import mg.derivations as T
import std.data as D
import std.semiring
open M

object Domain : FinSet 1
```

## The deduction

The deduction `Search` extends the signatures of selection, overt movement,
early pronunciation, rightward movement, and successive-cyclic movement. It
adds one rule, which turns a `word` fact into a lexical `span`:

$$
\frac{\mathrm{word}(i, j, e, \gamma)}{\mathrm{span}(i, j, \gamma)}\ \texttt{entry}
$$

The third field $e$ is the index of the entry in the lexicon, written in unary.
No rule reads it, but it is part of the `word` fact, and so a
[checked certificate](../recognizer.qvr.md#from-a-certificate-to-a-proof)
identifies the entry at each of its leaves. Two entries with the same features
at the same position thus give two distinct facts and two distinct
certificates of the same `span`, as two leaves of an explicit proof would.

The fence below defines `Search` under the Boolean semiring, so that its value
for a goal is whether the goal is derivable.

```qvr
#! The rules of the chart with the lexicon and the choice of rules supplied as
#! facts. The index of an entry is kept in its lexical item.
export deduction Search[W = std.semiring.Boolean] : Domain -> Domain
    extends C.Selection, C.Movement, Spellout.EarlySpellout, Spellout.Extraposition, Spellout.Cycles
    atoms blocked
    constructor word : Int * Int * Item * Item -> Item
    rule entry : word(I, J, E, F) |- span(I, J, F)
```

## Feature names

An item of a deduction cannot contain a string, and so each feature name is
replaced by a numeral. `names_of(lexicon, start)` collects the names: the list
begins as the start category alone, and each name of the lexicon that is not
yet present is added at the front. `code(names, name)` writes the name at
position $p$ of that list as $\mathrm{succ}^{p}(\mathrm{zero})$. Two
occurrences of a listed name thus become the same item, and two distinct
listed names become distinct items, which is all that the rules compare.

A name that is not in the list receives the numeral of the list's length,
which no listed name has, though two unlisted names share it. `names_of`
reads the selectors, licensors, categories, and licensees of each entry and
stops at any other feature, so a name that occurs only after such a feature
is unlisted. `numeral(n)` is $\mathrm{succ}^{n}(\mathrm{zero})$ for
$n \geq 0$. The same numerals give the bound of the
[Shortest Move Constraint](../chart.qvr.md#items-and-stores) and the index of
an entry. None of the three functions has effects.

```qvr
export define numeral(n : Int) : Search.Item !{} =
    let steps <- D.range(0, n)
    D.fold_left[Int, Search.Item](raise, Search.zero, steps)
where
    define raise(item : Search.Item, step : Int) : Search.Item !{} =
        return Search.succ(item)

#! The code of a name is the number of names that precede its first
#! occurrence. A name that does not occur gets a code that no listed name has.
export define code(names : D.List[String], name : String) : Search.Item !{} =
    let state <- D.fold_left[String, Int * Bool](count, (0, false), names)
    numeral(state[0])
where
    define count(state : Int * Bool, other : String) : Int * Bool !{} =
        if state[1] then
            return state
        else
            if other == name then
                return (state[0], true)
            else
                return (state[0] + 1, false)

export define names_of(lexicon : D.List[T.Entry], start : String) : D.List[String] !{} =
    D.fold_left[T.Entry, D.List[String]](collect, D.Cons(start, D.Nil), lexicon)
where
    define collect(acc : D.List[String], entry : T.Entry) : D.List[String] !{} =
        case entry
            T.Item(_, stack) =>
                stack_names(stack, acc)

define add(name : String, acc : D.List[String]) : D.List[String] !{} =
    let known <- D.member[String](D.eq_string, name, acc)
    if known then
        return acc
    else
        return D.Cons(name, acc)

define tail_names(tail : Tail, acc : D.List[String]) : D.List[String] !{} =
    case tail
        Lce(f, rest) =>
            let more <- add(f, acc)
            tail_names(rest, more)
        Extrapose(f) =>
            add(f, acc)
        _ =>
            return acc

define stack_names(stack : Stack, acc : D.List[String]) : D.List[String] !{} =
    case stack
        Sel(_, _, f, rest) =>
            let more <- add(f, acc)
            stack_names(rest, more)
        Lic(_, f, rest) =>
            let more <- add(f, acc)
            stack_names(rest, more)
        Valued(f, _, rest) =>
            let more <- add(f, acc)
            stack_names(rest, more)
        Temporary(f, _, rest) =>
            let more <- add(f, acc)
            stack_names(rest, more)
        Cycle(f, rest) =>
            let more <- add(f, acc)
            stack_names(rest, more)
        Cat(f, tail) =>
            let more <- add(f, acc)
            tail_names(tail, more)
        _ =>
            return acc
```

## Features

The table gives the item that replaces each feature of
[`mg.chains`](../chains.qvr.md), with `rest` for the features that follow it.
Most features have a counterpart among the atoms of the chart. The last three
rows are the cases without one: a record that the search does not need, a
feature that the search cannot check, and a feature that makes the entire
lexicon untranslatable.

| Feature | Item | Reason |
|---|---|---|
| `Sel(ByStatus, Separate, f, rest)` | `Sel(f)` | |
| `Sel(OnLeft, Separate, f, rest)` | `LeftSel(f)` | |
| `Sel(OnRight, Separate, f, rest)` | `RightSel(f)` | |
| `Lic(Overt, f, rest)` | `Lic(f)` | |
| `Lic(Covert, f, rest)` | `Weak(f)` | |
| `Valued(f, v, rest)`, `Temporary(f, v, rest)` | `Lic(f)` | the recorded value is read only by `Shared` extraction and coordination |
| `Cycle(f, rest)` | `Cycle(f)` | |
| `Cat(f, rest)`, `Lce(f, rest)` | `Cat(f)`, `Lce(f)` | |
| `Extrapose(f)` | `Lce(Post(f))` | |
| `Checked`, `Dotted` | (erased) | a record of earlier checking, read as for `Valued` |
| `Repeat`, `All`, `Adj`, `Deferred`, `Seek`, `Pivot`, incorporating `Sel` | `blocked` | the operations that check them are not rules of the recognizer |
| `Annotated`, `Specified`, `Hypothesis` | (none) | see below |

The atom `blocked` occurs in no rule and replaces the feature together with
everything after it. An entry that contains it can check the features before
it, but no state whose next feature is `blocked` has a successor, just as the
chain operations that the recognizer uses would never check that feature. A
[subcategory](../selection.qvr.md) or a [hypothesis](../hypotheses.qvr.md), in
contrast, changes what Merge and Move allow, and the chart has no rules for
either. The translation of a lexicon that contains one fails, and the
recognizer reports the request as unsupported.

The fence below defines the two private translations, of a tail and of a
stack, each of which returns `D.None` for a feature of the last row.

```qvr
define tail_item(names : D.List[String], tail : Tail) : D.Option[Search.Item] !{} =
    case tail
        End =>
            return D.Some(Search.end)
        Lce(f, rest) =>
            let more <- tail_item(names, rest)
            let name <- code(names, f)
            case more
                D.Some(t) =>
                    return D.Some(Search.next(Search.Lce(name), t))
                _ =>
                    return D.None
        Extrapose(f) =>
            let name <- code(names, f)
            return D.Some(Search.next(Search.Lce(Search.Post(name)), Search.end))
        Checked(_, _, rest) =>
            tail_item(names, rest)
        Dotted(_, _, rest) =>
            tail_item(names, rest)
        Repeat(_, _) =>
            return D.Some(Search.blocked)
        _ =>
            return D.None

define stack_item(names : D.List[String], stack : Stack) : D.Option[Search.Item] !{} =
    case stack
        Sel(side, Separate, f, rest) =>
            let more <- stack_item(names, rest)
            let name <- code(names, f)
            case (side, more)
                (ByStatus, D.Some(r)) =>
                    return D.Some(Search.next(Search.Sel(name), r))
                (OnLeft, D.Some(r)) =>
                    return D.Some(Search.next(Search.LeftSel(name), r))
                (OnRight, D.Some(r)) =>
                    return D.Some(Search.next(Search.RightSel(name), r))
                _ =>
                    return D.None
        Sel(_, _, _, _) =>
            return D.Some(Search.blocked)
        Lic(Overt, f, rest) =>
            let more <- stack_item(names, rest)
            let name <- code(names, f)
            case more
                D.Some(r) =>
                    return D.Some(Search.next(Search.Lic(name), r))
                _ =>
                    return D.None
        Lic(Covert, f, rest) =>
            let more <- stack_item(names, rest)
            let name <- code(names, f)
            case more
                D.Some(r) =>
                    return D.Some(Search.next(Search.Weak(name), r))
                _ =>
                    return D.None
        Valued(f, _, rest) =>
            let more <- stack_item(names, rest)
            let name <- code(names, f)
            case more
                D.Some(r) =>
                    return D.Some(Search.next(Search.Lic(name), r))
                _ =>
                    return D.None
        Temporary(f, _, rest) =>
            let more <- stack_item(names, rest)
            let name <- code(names, f)
            case more
                D.Some(r) =>
                    return D.Some(Search.next(Search.Lic(name), r))
                _ =>
                    return D.None
        Cycle(f, rest) =>
            let more <- stack_item(names, rest)
            let name <- code(names, f)
            case more
                D.Some(r) =>
                    return D.Some(Search.next(Search.Cycle(name), r))
                _ =>
                    return D.None
        Cat(f, tail) =>
            let more <- tail_item(names, tail)
            let name <- code(names, f)
            case more
                D.Some(t) =>
                    return D.Some(Search.next(Search.Cat(name), t))
                _ =>
                    return D.None
        Annotated(_, _) =>
            return D.None
        _ =>
            return D.Some(Search.blocked)
```

## Words and options

An entry with a nonempty pronunciation becomes a fact
$\mathrm{word}(i, i{+}1, e, \gamma)$ for each position $i$ whose token is
that pronunciation, and an entry whose pronunciation does not occur in the
input contributes nothing. A silent entry becomes a fact
$\mathrm{word}(i, i, e, \gamma)$ at each of the $n + 1$ positions of an input
of length $n$. A token is compared with a pronunciation as a whole, and so the
token lists *ab*, *c* and *a*, *bc* are distinct inputs even though their
concatenations are the same.

The options become facts as follows. The goal category and the capacity give
`goal_category` and `capacity` facts; the `order` field gives the `direction`
facts of the [table of orders](../chart.qvr.md#the-domain-of-merge); the
`specifiers` field gives `specifiers(transparent)` or
`specifiers(island)`; and the `covert` and `rightward` fields each give an
`enabled` fact when they are true.

The exported functions have the following contracts, and none has effects.
`words(names, lexicon, tokens, facts)` adds the `word` facts of every entry to
`facts` and returns `D.None` if any entry has no translation.
`bound(limit)` is $k$ for `Capacity(k)`, one for `UniqueAtMove`, and zero for
`Unrestricted`, and the recognizer rejects a bound below one.
`options(rules, capacity, start, facts)` adds the facts of the options to
`facts`. It gives `specifiers(transparent)` for every policy other than
`Island`, and so it relies on the recognizer to reject `Shared` beforehand.
Every fact has the Boolean weight true.

```qvr
define silent(last : Int, e : Search.Item, features : Search.Item, facts : Search.WeightedItems) : Search.WeightedItems !{} =
    let positions <- D.range(0, last + 1)
    D.fold_left[Int, Search.WeightedItems](place, facts, positions)
where
    define place(so_far : Search.WeightedItems, at : Int) : Search.WeightedItems !{} =
        return Search.weighted_cons(Search.word(at, at, e, features), true, so_far)

define spoken(text : String, tokens : D.List[String], e : Search.Item, features : Search.Item, facts : Search.WeightedItems) : Search.WeightedItems !{} =
    let n <- D.length[String](tokens)
    let positions <- D.range(0, n)
    let numbered <- D.zip[Int, String](positions, tokens)
    D.fold_left[Int * String, Search.WeightedItems](place, facts, numbered)
where
    define place(so_far : Search.WeightedItems, token : Int * String) : Search.WeightedItems !{} =
        if token[1] == text then
            return Search.weighted_cons(Search.word(token[0], token[0] + 1, e, features), true, so_far)
        else
            return so_far

#! The facts of every entry, or D.None if an entry has no translation. The
#! state of the fold is the index of the next entry and the facts so far.
export define words(names : D.List[String], lexicon : D.List[T.Entry], tokens : D.List[String], facts : Search.WeightedItems) : D.Option[Search.WeightedItems] !{} =
    let last <- D.length[String](tokens)
    words_at(names, lexicon, tokens, facts, last)

define words_at(names : D.List[String], lexicon : D.List[T.Entry], tokens : D.List[String], facts : Search.WeightedItems, last : Int) : D.Option[Search.WeightedItems] !{} =
    let state <- D.fold_left[T.Entry, Int * D.Option[Search.WeightedItems]](add_entry, (0, D.Some(facts)), lexicon)
    return state[1]
where
    define add_entry(state : Int * D.Option[Search.WeightedItems], entry : T.Entry) : Int * D.Option[Search.WeightedItems] !{} =
        let failed : D.Option[Search.WeightedItems] = D.None
        case (state[1], entry)
            (D.Some(so_far), T.Item(text, stack)) =>
                let translated <- stack_item(names, stack)
                let e <- numeral(state[0])
                case translated
                    D.Some(features) =>
                        if text == "" then
                            let more <- silent(last, e, features, so_far)
                            return (state[0] + 1, D.Some(more))
                        else
                            let more <- spoken(text, tokens, e, features, so_far)
                            return (state[0] + 1, D.Some(more))
                    D.None =>
                        return (state[0] + 1, failed)
            _ =>
                return (state[0] + 1, failed)

export define options(rules : Rules, capacity : Int, start : Search.Item, facts : Search.WeightedItems) : Search.WeightedItems !{} =
    let bound <- numeral(capacity)
    let base = Search.weighted_cons(Search.goal_category(start), true, Search.weighted_cons(Search.capacity(bound), true, facts))
    let ordered <- orders(rules.order, base)
    let extraction <- policy(rules.specifiers, ordered)
    let covert <- enable(rules.covert, Search.covert, extraction)
    enable(rules.rightward, Search.rightward, covert)

define policy(specifiers : Extraction, facts : Search.WeightedItems) : Search.WeightedItems !{} =
    case specifiers
        Island =>
            return Search.weighted_cons(Search.specifiers(Search.island), true, facts)
        _ =>
            return Search.weighted_cons(Search.specifiers(Search.transparent), true, facts)

define enable(flag : Bool, option : Search.Item, facts : Search.WeightedItems) : Search.WeightedItems !{} =
    if flag then
        return Search.weighted_cons(Search.enabled(option), true, facts)
    else
        return facts

export define bound(limit : Locality) : Int !{} =
    case limit
        Capacity(k) =>
            return k
        UniqueAtMove =>
            return 1
        Unrestricted =>
            return 0

define orders(order : Order, facts : Search.WeightedItems) : Search.WeightedItems !{} =
    let lexical_right = Search.direction(Search.simple, Search.by_status, Search.right)
    case order
        Structural =>
            return Search.weighted_cons(lexical_right, true, Search.weighted_cons(Search.direction(Search.derived, Search.by_status, Search.left), true, facts))
        HeadInitial =>
            return Search.weighted_cons(lexical_right, true, Search.weighted_cons(Search.direction(Search.derived, Search.by_status, Search.right), true, facts))
        Directional =>
            return Search.weighted_cons(Search.direction(Search.simple, Search.on_left, Search.left), true, Search.weighted_cons(Search.direction(Search.derived, Search.on_left, Search.left), true, Search.weighted_cons(Search.direction(Search.simple, Search.on_right, Search.right), true, facts)))
        Flexible =>
            let directed = Search.weighted_cons(Search.direction(Search.simple, Search.on_left, Search.left), true, Search.weighted_cons(Search.direction(Search.derived, Search.on_left, Search.left), true, Search.weighted_cons(Search.direction(Search.simple, Search.on_right, Search.right), true, Search.weighted_cons(Search.direction(Search.derived, Search.on_right, Search.right), true, facts))))
            return Search.weighted_cons(lexical_right, true, Search.weighted_cons(Search.direction(Search.derived, Search.by_status, Search.left), true, directed))
```

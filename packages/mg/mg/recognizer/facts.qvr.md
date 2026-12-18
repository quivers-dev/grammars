---
title: "A lexicon as input facts"
description: "Translates a runtime lexicon, a token list, and a Rules record into the facts of the recognizer's deduction."
---

The [recognizer](../recognizer.qvr.md) runs the rules of
[the chart](../chart.qvr.md) on a lexicon that is known only at run time. Its
deduction thus has no lexicon of its own. A lexical entry becomes a fact that
places the entry at a position of the input, and the choices of a `Rules`
record become the facts that the order, extraction, and pronunciation rules
read. This module defines that deduction and the translation into its facts.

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
It plays no part in the rules, but it is part of every item derived from the
fact, and so a [checked certificate](../recognizer.qvr.md#from-a-certificate-to-a-proof)
names the entry at each of its leaves. Two entries with the same features at
the same position thus give two distinct items, as two leaves of an explicit
proof would.

```qvr
#! The rules of the chart with the lexicon and the choice of rules supplied as
#! facts. The index of an entry is kept in its lexical item.
export deduction Search[W = std.semiring.Boolean] : Domain -> Domain
    extends C.Selection, C.Movement, Spellout.EarlySpellout, Spellout.Extraposition, Spellout.Cycles
    atoms word, blocked
    constructor word : Int * Int * Item * Item -> Item
    rule entry : word(I, J, E, F) |- span(I, J, F)
```

## Feature names

An item of a deduction cannot contain a string, and so each feature name is
replaced by a numeral. The names are collected from the lexicon, beginning with
the start category, and the name at position $p$ of that list is written
$\mathrm{succ}^{p}(\mathrm{zero})$. Two occurrences of a name thus become the
same item, and two distinct names become distinct items, which is all that the
rules compare. The same numerals give the bound of the
[Shortest Move Constraint](../chart.qvr.md#items-and-stores) and the index of
an entry.

```qvr
export define numeral(n : Int) : Search.Item !{} =
    if n <= 0 then
        return Search.zero
    else
        let rest <- numeral(n - 1)
        return Search.succ(rest)

define position(name : String, names : D.List[String], at : Int) : Int !{} =
    case names
        D.Nil =>
            return -1
        D.Cons(first, rest) =>
            if first == name then
                return at
            else
                position(name, rest, at + 1)

export define code(names : D.List[String], name : String) : Search.Item !{} =
    let at <- position(name, names, 0)
    numeral(at)

export define names_of(lexicon : D.List[T.Entry], acc : D.List[String]) : D.List[String] !{} =
    case lexicon
        D.Nil =>
            return acc
        D.Cons(T.Item(_, stack), rest) =>
            let more <- stack_names(stack, acc)
            names_of(rest, more)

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

The table gives the item for each feature of [`mg.chains`](../chains.qvr.md).

| Feature | Item | Reason |
|---|---|---|
| `Sel(ByStatus, Separate, f, …)` | `Sel(f)` | |
| `Sel(OnLeft, Separate, f, …)` | `LeftSel(f)` | |
| `Sel(OnRight, Separate, f, …)` | `RightSel(f)` | |
| `Lic(Overt, f, …)` | `Lic(f)` | |
| `Lic(Covert, f, …)` | `Weak(f)` | |
| `Valued(f, v, …)`, `Temporary(f, v, …)` | `Lic(f)` | the recorded value is read only by `Shared` extraction and coordination |
| `Cycle(f, …)` | `Cycle(f)` | |
| `Cat(f, …)`, `Lce(f, …)` | `Cat(f)`, `Lce(f)` | |
| `Extrapose(f)` | `Lce(Post(f))` | |
| `Checked`, `Dotted` | (erased) | a record of earlier checking, read as for `Valued` |
| `Repeat`, `All`, `Adj`, `Deferred`, `Seek`, `Pivot`, incorporating `Sel` | `blocked` | the operations that check them are not rules of the recognizer |
| `Annotated`, `Specified`, `Hypothesis` | (none) | see below |

The atom `blocked` occurs in no rule, and so an entry that contains it can
never take part in a derivation, just as the chain operations that the
recognizer uses would never check its feature. A
[subcategory](../selection.qvr.md) or a [hypothesis](../hypotheses.qvr.md), in
contrast, changes what Merge and Move allow, and the chart has no rules for
either. The translation of a lexicon that contains one fails, and the
recognizer reports the request as unsupported.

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

```qvr
define silent(at : Int, last : Int, index : Int, features : Search.Item, facts : Search.WeightedItems) : Search.WeightedItems !{} =
    if at > last then
        return facts
    else
        let e <- numeral(index)
        let more = Search.weighted_cons(Search.word(at, at, e, features), true, facts)
        silent(at + 1, last, index, features, more)

define spoken(word : String, tokens : D.List[String], at : Int, index : Int, features : Search.Item, facts : Search.WeightedItems) : Search.WeightedItems !{} =
    case tokens
        D.Nil =>
            return facts
        D.Cons(token, rest) =>
            let e <- numeral(index)
            let more <- spoken(word, rest, at + 1, index, features, facts)
            if token == word then
                return Search.weighted_cons(Search.word(at, at + 1, e, features), true, more)
            else
                return more

export define words(names : D.List[String], lexicon : D.List[T.Entry], tokens : D.List[String], last : Int, index : Int, facts : Search.WeightedItems) : D.Option[Search.WeightedItems] !{} =
    case lexicon
        D.Nil =>
            return D.Some(facts)
        D.Cons(T.Item(text, stack), rest) =>
            let translated <- stack_item(names, stack)
            case translated
                D.Some(features) =>
                    let more <- words(names, rest, tokens, last, index + 1, facts)
                    case more
                        D.Some(tail) =>
                            if text == "" then
                                let both <- silent(0, last, index, features, tail)
                                return D.Some(both)
                            else
                                let both <- spoken(text, tokens, 0, index, features, tail)
                                return D.Some(both)
                        _ =>
                            return D.None
                _ =>
                    return D.None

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

---
title: "A lexicon as input facts"
description: "Translates a runtime lexicon, a token list, and a Rules record into the facts of the recognizer's deduction."
---

A deduction with a fixed set of rules must sometimes parse with a lexicon that is known only at run time. The [recognizer](../recognizer.qvr.md) runs the rules
of [the chart](../chart.qvr.md) on such a lexicon, and its deduction thus has
no lexical rules of its own. A lexical entry becomes a fact that places the
entry at a position of the input, and the choices of a `Rules` record become
the facts that the order, extraction, and pronunciation rules read. This
module defines that deduction and the translation into its facts.

The deduction is stated over the one-element object `Domain`, and the
translation reads entries of the type `Entry` of
[`mg.derivations`](../derivations.qvr.md).

```qvr
import mg.chart as C
import mg.chart.attachment as Attachment
import mg.chart.spellout as Spellout
import mg.chart.subcategories as Sub
import mg.chains as M
import mg.derivations as T
import mg.selection as P
import std.data as D
import std.semiring
open M

object Domain : FinSet 1
```

## The deduction

The deduction `Search` extends the signatures of selection, overt movement,
early pronunciation, rightward movement, successive-cyclic movement, and head
movement, with and without marks. It
adds one rule, which turns a `word` fact into a lexical `span`:

$$
\frac{\mathrm{word}(i, j, e, \gamma)}{\mathrm{span}(i, j, \gamma)}\ \texttt{entry}
$$

The third field $e$ is the index of the entry in the lexicon. No rule reads
it, but it is part of the `word` fact, and so a
[checked certificate](../recognizer.qvr.md#from-a-certificate-to-a-proof)
identifies the entry at each of its leaves. Two entries with the same features
at the same position thus give two distinct facts and two distinct
certificates of the same `span`, as two leaves of an explicit proof would.

`Search` is declared under the Boolean semiring, and so its value for a goal
is whether the goal is derivable.

```qvr
#! The rules of the chart with the lexicon and the choice of rules provided as
#! facts. The index of an entry is kept in its lexical item.
export deduction Search[W = std.semiring.Boolean] : Domain -> Domain
    extends C.Selection, C.Movement, Spellout.EarlySpellout, Spellout.Extraposition, Spellout.Cycles, Attachment.CovertHeadMovement, Sub.MarkedHeadMovement
    atoms blocked
    constructor word : Nat, Nat, Int, Item -> Item
    constructor name : String -> Item
    rule entry : word(I, J, E, F) |- span(I, J, F)
```

## Feature names

The rules of the chart compare feature names with guards such as
`when F != G`, which the rule `distinct` in [`C.Stores`](../chart.qvr.md)
uses to pass over a stored mover whose licensee differs from that of the
mover being added. The names of a lexicon known only at run time are
strings, and the constructor `name` of `Search` makes an item of each. For a
lexicon with the licensees `p` and `q`, the translation writes
`Search.name("p")` and `Search.name("q")`. Two occurrences of a name are
then the same item and two distinct names are distinct items, which is all
that the guards compare. A store can thus hold a mover with the licensee `p`
beside one with the licensee `q` under the
[Shortest Move Constraint](../chart.qvr.md#items-and-stores), which bounds
the number of movers for each name separately.

The bound is itself an item of the chart, written in unary. For $n \geq 0$,
`numeral(n)` constructs $\mathrm{succ}^{n}(\mathrm{zero})$, and
[`options`](#words-and-options) states the `capacity` fact with it.

```qvr
export define numeral(n : Int) : Search.Item !{} =
    let steps <- D.range(0, n)
    D.fold_left[Int, Search.Item](raise, Search.zero, steps)
where
    define raise(item : Search.Item, step : Int) : Search.Item !{} =
        return Search.succ(item)
```

## Features

The table gives the item that replaces each feature of
[`mg.chains`](../chains.qvr.md), with `rest` for the features that follow it.
Most features have a counterpart among the atoms of the chart. The rows after
the marks are the cases without one: a record that the search does not need, a
feature that the search cannot check, and a feature that makes the entire
lexicon untranslatable.

| Feature | Item | Reason |
|---|---|---|
| `Sel(ByStatus, Separate, f, rest)` | `Sel(f)` | |
| `Sel(OnLeft, Separate, f, rest)` | `LeftSel(f)` | |
| `Sel(OnRight, Separate, f, rest)` | `RightSel(f)` | |
| `Sel(ByStatus, Prefix, f, rest)`, `Sel(ByStatus, Suffix, f, rest)` | `Sel(Prefix(f))`, `Sel(Suffix(f))` | `LeftSel` and `RightSel` for the other sides |
| `Lic(Overt, f, rest)` | `Lic(f)` | |
| `Lic(Covert, f, rest)` | `Weak(f)` | |
| `Valued(f, v, rest)`, `Temporary(f, v, rest)` | `Lic(f)` | the recorded value is read only by `Shared` extraction and coordination |
| `Cycle(f, rest)` | `Cycle(f)` | |
| `Cat(f, rest)`, `Lce(f, rest)` | `Cat(f)`, `Lce(f)` | |
| `Extrapose(f)` | `Lce(Post(f))` | |
| `Annotated(m, rest)`, `Specified(m, rest)` | the marks `m` on the first feature of `rest` | |
| `Checked`, `Dotted` | (erased) | a record of earlier checking, read as for `Valued` |
| `Repeat`, `All`, `Adj`, `Deferred`, `Seek`, `Pivot` | `blocked` | the operations that check them are not rules of the recognizer |
| `Hypothesis` | (none) | see below |

The atom `blocked` occurs in no rule and replaces the feature together with
everything after it. An entry that contains it can check the features before
it, but no state whose next feature is `blocked` has a successor, just as the
chain operations that the recognizer uses would never check that feature.

A lexicon in which some feature bears marks, through `Annotated` or
`Specified`, is translated as the
[subcategory signatures](../chart/subcategories.qvr.md) of the chart require.
Every feature is written as `Marked(f, m)`, with `bare` for a feature without
marks, and the marks of an `Annotated` or `Specified` position go on the
feature that follows it. A property, a variable, and the property named in a
requirement each take the form `name(f)`, where $f$ is the corresponding string. The rules of
`Percolation` and `MarkedHeadMovement`, which `Search` extends, give marked
features selection in each direction, incorporation, categories, overt
licensors, and licensees, and no other rules. In a
lexicon with marks, a covert licensor, a successive-cyclic licensor, and a
rightward licensee are thus `blocked`, as is a position that bears two lists
of marks. A lexicon without marks is translated with unmarked features, to
which no rule of `Percolation` applies.

A [hypothesis](../hypotheses.qvr.md) has no counterpart. The chain operations
introduce one with `assume`, not through a lexical entry, and the
[`Tree`](../derivations.qvr.md) of an explicit proof has no step that assumes
or discharges one. A certificate that used the rules of the chart's
[`Hypotheses`](../chart/attachment.qvr.md#slash-features) would thus have no
proof to project. The translation of a lexicon that contains a `Hypothesis`
fails, and the recognizer reports the request as unsupported.

The private functions below implement the table: `marks_item` and
`requirement_item` translate marks, `marked_as` writes a feature in the form
the lexicon requires, `remarked` puts marks on the feature that follows them,
and `tail_item` and `stack_item` translate a tail and a stack, each returning
`D.None` for a `Hypothesis`. The exported `marked(lexicon)` is true when some
entry of the lexicon bears marks.

```qvr
define prefix(feature : Search.Item, more : D.Option[Search.Item]) : D.Option[Search.Item] !{} =
    case more
        D.Some(rest) =>
            return D.Some(Search.next(feature, rest))
        _ =>
            return D.None

define requirement_item(requirement : P.Requirement) : Search.Item !{} =
    P.Requirement.fold[Search.Item](present, absent, either, requirement)
where
    define present(p : String) : Search.Item !{} =
        let name = Search.name(p)
        return Search.present(name)
    define absent(p : String) : Search.Item !{} =
        let name = Search.name(p)
        return Search.absent(name)
    define either(fields : Search.Item * Search.Item) : Search.Item !{} =
        return Search.either(fields[0], fields[1])

define marks_item(marks : P.Marks) : Search.Item !{} =
    P.Marks.fold[Search.Item](finish, add, marks)
where
    define finish(nothing : Unit) : Search.Item !{} =
        return Search.bare
    define add(fields : P.Information * Search.Item) : Search.Item !{} =
        case fields[0]
            P.Property(p) =>
                let name = Search.name(p)
                return Search.mark(Search.property(name), fields[1])
            P.Variable(x) =>
                let name = Search.name(x)
                return Search.mark(Search.variable(name), fields[1])
            P.Require(q) =>
                let requirement <- requirement_item(q)
                return Search.mark(Search.require(requirement), fields[1])

define marked_as(marked : Bool, feature : Search.Item) : Search.Item !{} =
    if marked then
        return Search.Marked(feature, Search.bare)
    else
        return feature

# Marks go on a feature that has none; a second list of marks blocks it.
define remarked(marks : P.Marks, more : D.Option[Search.Item]) : D.Option[Search.Item] !{} =
    case more
        D.Some(Search.next(Search.Marked(feature, Search.bare), rest)) =>
            let translated <- marks_item(marks)
            return D.Some(Search.next(Search.Marked(feature, translated), rest))
        D.Some(Search.next(Search.Marked(_, _), _)) =>
            return D.Some(Search.blocked)
        _ =>
            return more

# An incorporating selector asks for the affix of a category.
define affixed(action : Incorporation, name : Search.Item) : Search.Item !{} =
    case action
        Separate =>
            return name
        Prefix =>
            return Search.Prefix(name)
        Suffix =>
            return Search.Suffix(name)

define tail_item(marked : Bool, tail : Tail) : D.Option[Search.Item] !{} =
    Tail.fold[D.Option[Search.Item]](finish, licensee, rightward, persistent, specified, hypothesis, dotted, checked, tail)
where
    define finish(nothing : Unit) : D.Option[Search.Item] !{} =
        return D.Some(Search.end)
    define licensee(fields : String * D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        let name = Search.name(fields[0])
        let feature <- marked_as(marked, Search.Lce(name))
        prefix(feature, fields[1])
    define rightward(f : String) : D.Option[Search.Item] !{} =
        if marked then
            return D.Some(Search.blocked)
        else
            let name = Search.name(f)
            return D.Some(Search.next(Search.Lce(Search.Post(name)), Search.end))
    define persistent(fields : String * D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        return D.Some(Search.blocked)
    define specified(fields : P.Marks * D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        remarked(fields[0], fields[1])
    define hypothesis(fields : String * D.Option[Search.Item] * D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        return D.None
    define dotted(fields : String * String * D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        return fields[2]
    define checked(fields : String * D.Option[String] * D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        return fields[2]

define stack_item(marked : Bool, stack : Stack) : D.Option[Search.Item] !{} =
    Stack.fold[D.Option[Search.Item]](selector, licensor, record, record, cycle, blocked, category, adjunct, deferred, blocked, pivot, annotated, stack)
where
    define selector(fields : Side * Incorporation * String * D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        let name = Search.name(fields[2])
        let selected <- affixed(fields[1], name)
        case fields[0]
            ByStatus =>
                let feature <- marked_as(marked, Search.Sel(selected))
                prefix(feature, fields[3])
            OnLeft =>
                let feature <- marked_as(marked, Search.LeftSel(selected))
                prefix(feature, fields[3])
            OnRight =>
                let feature <- marked_as(marked, Search.RightSel(selected))
                prefix(feature, fields[3])
    define licensor(fields : Strength * String * D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        let name = Search.name(fields[1])
        case fields[0]
            Overt =>
                let feature <- marked_as(marked, Search.Lic(name))
                prefix(feature, fields[2])
            Covert =>
                if marked then
                    return D.Some(Search.blocked)
                else
                    prefix(Search.Weak(name), fields[2])
    define record(fields : String * String * D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        let name = Search.name(fields[0])
        let feature <- marked_as(marked, Search.Lic(name))
        prefix(feature, fields[2])
    define cycle(fields : String * D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        if marked then
            return D.Some(Search.blocked)
        else
            let name = Search.name(fields[0])
            prefix(Search.Cycle(name), fields[1])
    define blocked(fields : String * D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        return D.Some(Search.blocked)
    define category(fields : String * Tail) : D.Option[Search.Item] !{} =
        let name = Search.name(fields[0])
        let more <- tail_item(marked, fields[1])
        let feature <- marked_as(marked, Search.Cat(name))
        prefix(feature, more)
    define adjunct(fields : Side * String * Tail) : D.Option[Search.Item] !{} =
        return D.Some(Search.blocked)
    define deferred(rest : D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        return D.Some(Search.blocked)
    define pivot(fields : String * Tail) : D.Option[Search.Item] !{} =
        return D.Some(Search.blocked)
    define annotated(fields : P.Marks * D.Option[Search.Item]) : D.Option[Search.Item] !{} =
        remarked(fields[0], fields[1])

define tail_marked(tail : Tail) : Bool !{} =
    Tail.fold[Bool](finish, passed, unmarked, passed, specified, hypothesis, record, checked, tail)
where
    define finish(nothing : Unit) : Bool !{} =
        return false
    define passed(fields : String * Bool) : Bool !{} =
        return fields[1]
    define unmarked(f : String) : Bool !{} =
        return false
    define specified(fields : P.Marks * Bool) : Bool !{} =
        return true
    define hypothesis(fields : String * Bool * Bool) : Bool !{} =
        return fields[1] || fields[2]
    define record(fields : String * String * Bool) : Bool !{} =
        return fields[2]
    define checked(fields : String * D.Option[String] * Bool) : Bool !{} =
        return fields[2]

define stack_marked(stack : Stack) : Bool !{} =
    Stack.fold[Bool](selector, licensor, record, record, passed, passed, category, adjunct, deferred, passed, category, annotated, stack)
where
    define selector(fields : Side * Incorporation * String * Bool) : Bool !{} =
        return fields[3]
    define licensor(fields : Strength * String * Bool) : Bool !{} =
        return fields[2]
    define record(fields : String * String * Bool) : Bool !{} =
        return fields[2]
    define passed(fields : String * Bool) : Bool !{} =
        return fields[1]
    define category(fields : String * Tail) : Bool !{} =
        tail_marked(fields[1])
    define adjunct(fields : Side * String * Tail) : Bool !{} =
        tail_marked(fields[2])
    define deferred(rest : Bool) : Bool !{} =
        return rest
    define annotated(fields : P.Marks * Bool) : Bool !{} =
        return true

export define marked(lexicon : D.List[T.Entry]) : Bool !{} =
    D.any[T.Entry](entry_marked, lexicon)
where
    define entry_marked(entry : T.Entry) : Bool !{} =
        case entry
            T.Item(_, stack) =>
                stack_marked(stack)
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
`goal_category` and `capacity` facts; the `order` field gives a `direction`
fact for each defined entry of `M.side`, the [table of
orders](../chains.qvr.md#choosing-the-rules), which matches the
[order signatures of the chart](../chart.qvr.md#the-domain-of-merge); the
`specifiers` field gives `specifiers(transparent)` or
`specifiers(island)`; and the `heads`, `covert`, and `rightward` fields each give
an `enabled` fact when they are true.

The exported functions have the following contracts, and none has effects.
`words(lexicon, tokens, facts)` adds the `word` facts of every entry to
`facts` and returns `D.None` if any entry has no translation.
`bound(limit)` is $k$ for `Capacity(k)`, one for `UniqueAtMove`, and zero for
`Unrestricted`, and the recognizer rejects a bound below one.
`options(rules, capacity, start, facts)` adds the facts of the options to
`facts`. It returns `D.None` for `Shared`, the one extraction policy that no
rule of `Search` states.
Every fact has the Boolean weight true.

```qvr
define silent(last : Int, e : Int, features : Search.Item, facts : Search.WeightedItems) : Search.WeightedItems !{} =
    let positions <- D.range(0, last + 1)
    D.fold_left[Int, Search.WeightedItems](place, facts, positions)
where
    define place(so_far : Search.WeightedItems, at : Int) : Search.WeightedItems !{} =
        return Search.weighted_cons(Search.word(at, at, e, features), true, so_far)

define spoken(text : String, tokens : D.List[String], e : Int, features : Search.Item, facts : Search.WeightedItems) : Search.WeightedItems !{} =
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
export define words(lexicon : D.List[T.Entry], tokens : D.List[String], facts : Search.WeightedItems) : D.Option[Search.WeightedItems] !{} =
    let last <- D.length[String](tokens)
    let annotated <- marked(lexicon)
    words_at(lexicon, tokens, facts, last, annotated)

define words_at(lexicon : D.List[T.Entry], tokens : D.List[String], facts : Search.WeightedItems, last : Int, annotated : Bool) : D.Option[Search.WeightedItems] !{} =
    let state <- D.fold_left[T.Entry, Int * D.Option[Search.WeightedItems]](add_entry, (0, D.Some(facts)), lexicon)
    return state[1]
where
    define add_entry(state : Int * D.Option[Search.WeightedItems], entry : T.Entry) : Int * D.Option[Search.WeightedItems] !{} =
        let failed : D.Option[Search.WeightedItems] = D.None
        case (state[1], entry)
            (D.Some(so_far), T.Item(text, stack)) =>
                let translated <- stack_item(annotated, stack)
                let e = state[0]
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

#! The facts of the options, or D.None for an extraction policy that no rule
#! of the search states.
export define options(rules : Rules, capacity : Int, start : Search.Item, facts : Search.WeightedItems) : D.Option[Search.WeightedItems] !{} =
    let bound <- numeral(capacity)
    let base = Search.weighted_cons(Search.goal_category(start), true, Search.weighted_cons(Search.capacity(bound), true, facts))
    let ordered <- orders(rules.order, base)
    let stated <- policy(rules.specifiers)
    case stated
        D.Some(fact) =>
            let extraction = Search.weighted_cons(fact, true, ordered)
            let covert <- enable(rules.covert, Search.covert, extraction)
            let rightward <- enable(rules.rightward, Search.rightward, covert)
            let heads <- enable(rules.heads, Search.heads, rightward)
            return D.Some(heads)
        D.None =>
            return D.None

# Shared extraction can discard a chain with its pronunciation, which no rule
# of the search does.
define policy(specifiers : Extraction) : D.Option[Search.Item] !{} =
    case specifiers
        Transparent =>
            return D.Some(Search.specifiers(Search.transparent))
        Island =>
            return D.Some(Search.specifiers(Search.island))
        Shared =>
            return D.None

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

# The direction facts are the defined entries of the table of orders.
define orders(order : Order, facts : Search.WeightedItems) : Search.WeightedItems !{} =
    let cells = D.Cons((true, ByStatus), D.Cons((false, ByStatus), D.Cons((true, OnLeft), D.Cons((false, OnLeft), D.Cons((true, OnRight), D.Cons((false, OnRight), D.Nil))))))
    D.fold_left[Bool * Side, Search.WeightedItems](entry, facts, cells)
where
    define entry(so_far : Search.WeightedItems, cell : Bool * Side) : Search.WeightedItems !{} =
        let status <- status_of(cell[0])
        let form <- form_of(cell[1])
        let placed <- M.side(order, cell[0], cell[1])
        case placed
            D.Some(OnLeft) =>
                return Search.weighted_cons(Search.direction(status, form, Search.left), true, so_far)
            D.Some(_) =>
                return Search.weighted_cons(Search.direction(status, form, Search.right), true, so_far)
            D.None =>
                return so_far
    define status_of(simple : Bool) : Search.Item !{} =
        if simple then
            return Search.simple
        else
            return Search.derived
    define form_of(direction : Side) : Search.Item !{} =
        case direction
            ByStatus =>
                return Search.by_status
            OnLeft =>
                return Search.on_left
            OnRight =>
                return Search.on_right
```

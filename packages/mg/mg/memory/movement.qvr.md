---
title: "Movement dependencies in a proof"
description: "Pairs each moving subtree of a converging proof with the Move node at which it lands for the last time."
---

The size-based [memory measures](../memory.qvr.md) count the steps between the
point at which a parser conjectures a moving phrase and the point at which it
reaches that phrase's final landing site. This module provides
`displacements`, which identifies those pairs of nodes in an explicit proof.

```qvr
import mg.chains as M
import mg.operations as O
import mg.derivations as T
import mg.memory.leaves as Leaves
import std.data as D
open M
open O
open Leaves
```

## Movement dependencies

Size-based measures refer to movement dependencies, and so we need to know, for
each Move node, which subtree it displaces. The derivation tree does not say
this directly: an [`Attract`](../derivations.qvr.md) node records only the index of
the chain it takes among the matching chains of the store. Let $M$ be the set
of nodes that are the root of a subtree undergoing movement, that is, the
selected daughters of the `Join` nodes at which
[`link`](../operations.qvr.md#merge) stores a chain, and for $m \in M$ let $f(m)$ be
the highest Move node that checks a licensee of $m$.

To compute $f$, `follow` replays the proof with every occurrence silent and
uses the pronunciation of a stored chain as a name for it. When a `Join` at
address $a$ stores a chain, the chain is renamed to a code for $a$ that no
other `Join` shares. Since the chain operations carry the pronunciation of a
chain along unchanged until the chain is pronounced, comparing the names in
the store before and after a Move node identifies the chain that the node took.
If that chain is absent from the resulting store, the node is $f(m)$ for the
subtree $m$ that the name records. If the chain returns to the store with its
pronunciation fixed, as happens at an intermediate landing site that
pronounces it and at a covert intermediate step, `follow` restores its name.

This procedure applies unchanged under `Capacity(k)` with $k > 1$, where
several chains match one licensor and the proof chooses among them by index,
and under covert movement, where the final Move node of a chain is not the
position at which the chain is pronounced. A chain discarded under `Shared`
has no Move node of its own and contributes no dependency.

```qvr
#! A phrase rooted at the first address lands for the last time at the Move
#! node with the second address.
export family Displacement : Type deriving (Eq)
    constructor Landed : D.List[Int] * D.List[Int] -> Displacement

record Trace {item : Expression, origins : D.List[String * D.List[Int]], landed : D.List[Displacement]}

define tag(address : D.List[Int]) : String !{} =
    case address
        D.Nil =>
            return "m"
        D.Cons(which, rest) =>
            let more <- tag(rest)
            if which == 0 then
                return "0" + more
            else
                return "1" + more

define names(movers : D.List[Mover]) : D.List[String] !{} =
    case movers
        D.Nil =>
            return D.Nil
        D.Cons(Waiting(_, text, _), rest) =>
            let more <- names(rest)
            return D.Cons(text, more)

define absent(before : D.List[String], after : D.List[String]) : D.Option[String] !{} =
    case before
        D.Nil =>
            return D.None
        D.Cons(name, rest) =>
            let kept <- D.member[String](D.eq_string, name, after)
            if kept then
                absent(rest, after)
            else
                return D.Some(name)

define follow(rules : Rules, silent : D.List[T.Entry], proof : T.Tree, address : D.List[Int]) : D.Option[Trace] !{} =
    case proof
        T.Leaf(occurrence) =>
            let found <- D.nth[T.Entry](silent, occurrence)
            case found
                D.Some(T.Item(_, features)) =>
                    return D.Some({item = Expr(true, Parts("", "", ""), features, D.Nil), origins = (D.Nil : D.List[String * D.List[Int]]), landed = (D.Nil : D.List[Displacement])})
                _ =>
                    return D.None
        T.Join(spell, selector, selected) =>
            let left <- child(address, 0)
            let right <- child(address, 1)
            let head <- follow(rules, silent, selector, left)
            let argument <- follow(rules, silent, selected, right)
            case (head, argument)
                (D.Some(a), D.Some(b)) =>
                    let merged <- merge(rules, spell, D.Some(a.item), D.Some(b.item))
                    let origins <- D.append[String * D.List[Int]](a.origins, b.origins)
                    let landed <- D.append[Displacement](a.landed, b.landed)
                    case merged
                        D.Some(Expr(simple, _, stack, D.Cons(Waiting(status, "", tail), rest))) =>
                            let name <- tag(address)
                            let item = Expr(simple, Parts("", "", ""), stack, D.Cons(Waiting(status, name, tail), rest))
                            return D.Some({item = item, origins = D.Cons((name, right), origins), landed = landed})
                        D.Some(Expr(simple, _, stack, movers)) =>
                            return D.Some({item = Expr(simple, Parts("", "", ""), stack, movers), origins = origins, landed = landed})
                        _ =>
                            return D.None
                _ =>
                    return D.None
        T.Attract(which, spell, subtree) =>
            let only <- child(address, 0)
            let below <- follow(rules, silent, subtree, only)
            case below
                D.Some(t) =>
                    let moved <- move_at(rules, D.Some(t.item), which, spell)
                    let Expr(_, _, _, previous) = t.item
                    case moved
                        D.Some(Expr(simple, _, stack, movers)) =>
                            let before <- names(previous)
                            let after <- names(movers)
                            let gone <- absent(before, after)
                            case (gone, movers)
                                (D.Some(name), D.Cons(Waiting(status, "", tail), rest)) =>
                                    let item = Expr(simple, Parts("", "", ""), stack, D.Cons(Waiting(status, name, tail), rest))
                                    return D.Some({item = item, origins = t.origins, landed = t.landed})
                                (D.Some(name), _) =>
                                    let origin <- D.lookup[String, D.List[Int]](D.eq_string, name, t.origins)
                                    case origin
                                        D.Some(root) =>
                                            return D.Some({item = Expr(simple, Parts("", "", ""), stack, movers), origins = t.origins, landed = D.Cons(Landed(root, address), t.landed)})
                                        _ =>
                                            return D.None
                                _ =>
                                    return D.Some({item = Expr(simple, Parts("", "", ""), stack, movers), origins = t.origins, landed = t.landed})
                        _ =>
                            return D.None
                _ =>
                    return D.None

#! The movement dependencies of a converging proof, each pairing the root of a
#! moving subtree with the Move node at which it lands for the last time.
export define displacements(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : D.Option[D.List[Displacement]] !{} =
    let q <- setting(rules, lexicon, start, proof)
    let checked <- spell(q, -1, "1", "0")
    let silent <- spelled(q.lexicon, q.used, 0, -1, "", "")
    case (checked, silent)
        (D.Some(_), D.Some(entries)) =>
            let trace <- follow(rules, entries, q.proof, (D.Nil : D.List[Int]))
            case trace
                D.Some(t) =>
                    return D.Some(t.landed)
                _ =>
                    return D.None
        _ =>
            return D.None
```

## References



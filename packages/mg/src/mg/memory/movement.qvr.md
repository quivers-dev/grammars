---
title: "Movement dependencies in a proof"
description: "Pairs each moving subtree of a converging proof with the Move node at which it lands for the last time."
---

Which subtree does each Move node of a proof displace, and where does that
subtree land for the last time? The size-based
[memory measures](../memory.qvr.md) count the steps between the point at which
a parser conjectures the final landing site of a moving phrase and the point
at which it conjectures the phrase itself, and so they need these pairs of
nodes. This
module exports `displacements`, which identifies the pairs in an explicit
proof, and the family `Displacement` of its results.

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

The derivation tree does not say directly which subtree a Move node displaces:
an [`Attract`](../derivations.qvr.md) node records only the index of the chain
it takes among the matching chains of the store. Let $M$ be the set of nodes
that are the root of a subtree undergoing movement, that is, the selected
daughters of the `Join` nodes at which [`link`](../operations.qvr.md#merge)
stores a chain, and for $m \in M$ let $f(m)$ be the highest Move node that
checks a licensee of $m$. Both follow
[Graf, Monette, & Zhang (2017, §3.2, p. 74)](https://doi.org/10.15398/jlm.v5i1.157),
except that those authors write $f(m)$ for the index of the Move node and
this module writes it for the node.

To compute $f$, the function `follow` replays the proof with every occurrence
silent and uses the pronunciation of a stored chain as an identifier for it.
When a `Join` at address $a$ stores a chain, `follow` sets the chain's
pronunciation to a code for $a$, which differs from the code of every other
`Join`. The chain operations leave the pronunciation of a chain unchanged
until the chain is pronounced, and so comparing the codes in the store before
and after a Move node identifies the chain that the node took. If that chain
is absent from the resulting store, the node is $f(m)$ for the subtree $m$
whose address is recorded under the code. If the chain returns to the store
with its pronunciation fixed, as happens at an intermediate landing site that
pronounces it and at a covert intermediate step, `follow` restores its code.

This procedure applies unchanged under `Capacity(k)` with $k > 1$, where
several chains match one licensor and the proof chooses among them by index,
and under covert movement, where the final Move node of a chain is not the
position at which the chain is pronounced. A chain discarded under `Shared`
has no Move node of its own and contributes no dependency. The
[movement variants](../examples/memory_variants.qvr.md) check one derivation
of each of these three kinds.

The block below exports `Displacement` and `displacements`. A value
`Landed(root, target)` gives the address of the root of a moving subtree and
the address of the Move node at which it lands for the last time, where an
address is the list of zero-based daughter indices on the path from the root
of the proof. `displacements` has no effect and returns `D.None` when the
proof does not converge at `start`. Otherwise it returns one `Landed` value
per chain that reaches a final Move node, and a dependency that ends at a
Move node precedes every dependency that ends below that node. The size-based
measures depend only on the set of dependencies.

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

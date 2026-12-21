---
title: "Checking argument and information structure"
description: "Replays each order of a scrambled transitive clause with Multiset-CCG operations and confirms that all yield one meaning."
---

The [Multiset-CCG charts](word_order.qvr.md) can assign different numbers of proofs to different orders of the same three words. Does word order also affect their interpretation? In a language with scrambling it should not, since the orders of a verb and its arguments differ in information structure and agree in who did what to whom.

To check this on a small case, the tests below replay each order with the [operations on single constituents](../multiset.qvr.md#which-argument-fills-which-role) and compare the normalized meanings. Each test builds its constituents from constants, so it supports a claim about those constituents only. The operations take the side of each argument as a parameter and never inspect a string, and so an order is replayed here by the sequence of sides and slot indices passed to `combine`.

The first fence defines the helpers that the tests share. `allow` and `clauses_only` are two restrictions on the intermediate category of a composition, the first admitting every category and the second only the atom `clause`. `word` builds a constituent with no open slots. `result` combines a predicate with its last argument and returns the meaning if no slot then remains, and it returns `None` if either the earlier step or this one failed.

```qvr
import ccg.multiset as M
import categorial as C
import grammar.sign as G
import std.data as D
import std.syntax.lambda as L

define allow(y : C.Category) : Bool !{} =
    return true

define clauses_only(y : C.Category) : Bool !{} =
    C.Category.eq(y, C.Atom("clause"))

define word(x : C.Category, m : L.Lambda.Term) : M.Predicate !{} =
    return M.Frame(M.Complete(x), m)

define result(first : D.Option[M.Predicate], side : C.Direction, index : Int, second : M.Predicate) : D.Option[L.Lambda.Term] !{} =
    case first
        D.Some(a) =>
            let combined <- M.combine(side, index, allow, a, second)
            case combined
                D.Some(b) =>
                    let finished <- M.finish(b)
                    case finished
                        D.Some(G.Paired(_, t)) =>
                            return D.Some(t)
                        D.None =>
                            return D.None
                D.None =>
                    return D.None
        D.None =>
            return D.None
```

## The six transitive orders

The first test adapts the contrast in [Hoffman (1995, (1), (6)–(7))](https://doi.org/10.3115/976973.977008) using two case labels and two constants. The verb has the category $s \lbrace \mathit{nom}, \mathit{acc} \rbrace$ with neither argument restricted in direction, and its meaning $f$ takes the nominative first. Whether the subject and object precede the verb, flank it, or follow it, the interpretation should be $f\ a\ b$, with the nominative filling the first role and the accusative the second. The first six expectations check this for the orders SOV, OSV, SVO, OVS, VSO and VOS, in that sequence.

The last three expectations are rejections. An incomplete predicate has no propositional meaning, an accusative does not fit the nominative slot, and no slot has an index beyond the last.

```qvr
test "six transitive orders preserve both argument roles" =
    let nom = C.Atom("nom")
    let acc = C.Atom("acc")
    let a = L.Const("a", L.Base("e"))
    let b = L.Const("b", L.Base("e"))
    let f = L.Const("f", L.Unknown("f"))
    let subject = word(nom, a)
    let object_word = word(acc, b)
    let v = M.Frame(M.Group(M.Complete(C.Atom("s")), D.Cons(M.Need(D.None, nom), D.Cons(M.Need(D.None, acc), D.Nil))), f)
    let meaning = L.App(L.App(f, a), b)
    let ov = M.combine(C.Left, 1, allow, v, object_word)
    let sv = M.combine(C.Left, 0, allow, v, subject)
    let vo = M.combine(C.Right, 1, allow, v, object_word)
    let vs = M.combine(C.Right, 0, allow, v, subject)
    expect result(ov, C.Left, 0, subject) == D.Some(meaning)
    expect result(sv, C.Left, 0, object_word) == D.Some(meaning)
    expect result(sv, C.Right, 0, object_word) == D.Some(meaning)
    expect result(ov, C.Right, 0, subject) == D.Some(meaning)
    expect result(vs, C.Right, 0, object_word) == D.Some(meaning)
    expect result(vo, C.Right, 0, subject) == D.Some(meaning)
    expect M.finish(v) == D.None
    expect M.combine(C.Left, 0, allow, v, object_word) == D.None
    expect M.combine(C.Left, 2, allow, v, object_word) == D.None
```

## Multiplicity

If both roles require the same category, filling one role or the other with a particular argument changes the interpretation: the same two words yield $f\ a\ b$ or $f\ b\ a$ according to the index the first of them fills. In the test below both slots require an argument on the left, and the first expectation checks that the slot at index zero rejects an argument on the right.

```qvr
test "identical categories remain distinct, and directional requirements constrain each role" =
    let x = C.Atom("x")
    let a = L.Const("a", L.Base("e"))
    let b = L.Const("b", L.Base("e"))
    let f = L.Const("f", L.Unknown("f"))
    let role = M.Need(D.Some(C.Left), x)
    let v = M.Frame(M.Group(M.Complete(C.Atom("s")), D.Cons(role, D.Cons(role, D.Nil))), f)
    expect M.combine(C.Right, 0, allow, v, word(x, a)) == D.None
    expect result(M.combine(C.Left, 0, allow, v, word(x, a)), C.Left, 0, word(x, b)) == D.Some(L.App(L.App(f, a), b))
    expect result(M.combine(C.Left, 1, allow, v, word(x, a)), C.Left, 0, word(x, b)) == D.Some(L.App(L.App(f, b), a))
```

## Clause boundaries

An embedded predicate can take a genitive argument on the far side of the matrix predicate if the two predicates [compose](../multiset.qvr.md#composing-across-a-clause-boundary). The interpretation, $\mathit{know}\ a\ (\mathit{go}\ b)$, assigns the genitive to the embedded predicate. In the fence below, `finish_pair` supplies the genitive on the right of the composed predicate and then the subject on its left.

The remaining three expectations are rejections. The genitive itself does not fit the clausal slot of the matrix predicate. Placing the argument of the embedded predicate in a nested group blocks the derivation, since a nested group is not available for transfer. The nominal modification case tests a separate restriction on the intermediate category in (8c) of Hoffman (1995), which `clauses_only` states here as admitting only clauses: the modifier's result category would fit the nominative slot, and the restriction alone rejects the composition.

```qvr
define finish_pair(merged : D.Option[M.Predicate], subject : M.Predicate, genitive : M.Predicate) : D.Option[L.Lambda.Term] !{} =
    case merged
        D.Some(v) =>
            let with_gen <- M.combine(C.Right, 1, allow, v, genitive)
            result(with_gen, C.Left, 0, subject)
        D.None =>
            return D.None

test "composition exposes an embedded subject while a nested argument group blocks it" =
    let nom = C.Atom("nom")
    let gen = C.Atom("gen")
    let clause = C.Atom("clause")
    let a = L.Const("a", L.Base("e"))
    let b = L.Const("b", L.Base("e"))
    let f = L.Const("know", L.Unknown("f"))
    let g = L.Const("go", L.Unknown("g"))
    let matrix = M.Frame(M.Group(M.Complete(C.Atom("s")), D.Cons(M.Need(D.None, nom), D.Cons(M.Need(D.None, clause), D.Nil))), f)
    let inner = M.Group(M.Complete(clause), D.Cons(M.Need(D.None, gen), D.Nil))
    let embedded = M.Frame(inner, g)
    let merged = M.combine(C.Left, 1, clauses_only, matrix, embedded)
    expect finish_pair(merged, word(nom, a), word(gen, b)) == D.Some(L.App(L.App(f, a), L.App(g, b)))
    expect M.combine(C.Left, 1, allow, matrix, word(gen, b)) == D.None
    let island = M.Frame(M.Group(inner, D.Cons(M.Need(D.None, nom), D.Nil)), g)
    expect M.combine(C.Left, 1, clauses_only, matrix, island) == D.None
    let modifier = M.Frame(M.Group(M.Complete(nom), D.Cons(M.Need(D.None, nom), D.Nil)), g)
    expect M.combine(C.Left, 0, clauses_only, matrix, modifier) == D.None
```

## Ordering categories

Even if the argument structure licenses a subject, the [ordering category](../multiset.qvr.md#information-structure) can rule it out if it occurs on the wrong side or has an incomplete ordering category of its own. A position can be skipped if it has a default interpretation. Once two constituents with a common discourse category are complete, they can combine by identity.

The test below has one expectation for each of these cases. The verb seeks a focus on its left: `join` accepts the noun in that position, and it rejects the noun on the right and a noun whose ordering category still has a position to fill. `skip` rejects the focus position, which has no default, and passes over a ground position that has one. `Identity` combines the noun with a constituent whose ordering category is also a complete `focus`, and it fails against the verb, whose ordering category is incomplete.

```qvr
test "a surface step has to satisfy both argument and ordering requirements" =
    let n = C.Atom("N")
    let s = C.Atom("S")
    let i = C.Atom("I")
    let focus = C.Atom("focus")
    let a = L.Const("a", L.Base("e"))
    let f = L.Const("f", L.Unknown("f"))
    let frame = M.Frame(M.Group(M.Complete(s), D.Cons(M.Need(D.None, n), D.Nil)), f)
    let pos = M.Require(C.Left, focus, D.None)
    let order = M.Template(i, D.Cons(pos, D.Nil), f)
    let v = M.Paired(frame, order)
    let x = M.Paired(word(n, a), M.Template(focus, D.Nil, a))
    let done = M.Paired(word(s, L.App(f, a)), M.Template(i, D.Nil, L.App(f, a)))
    expect M.join(C.Left, 0, allow, M.Attach(C.Left), x, v) == D.Some(done)
    expect M.join(C.Right, 0, allow, M.Attach(C.Right), v, x) == D.None
    expect M.join(C.Left, 0, allow, M.Attach(C.Left), M.Paired(word(n, a), order), v) == D.None
    expect M.skip(v) == D.None
    let optional = M.Require(C.Right, C.Atom("ground"), D.Some(a))
    expect M.skip(M.Paired(frame, M.Template(i, D.Cons(optional, D.Cons(pos, D.Nil)), f))) == D.Some(M.Paired(frame, M.Template(i, D.Cons(pos, D.Nil), L.App(f, a))))
    let modifier = M.Paired(frame, M.Template(focus, D.Nil, f))
    expect M.join(C.Left, 0, allow, M.Identity(f), x, modifier) == D.Some(M.Paired(word(s, L.App(f, a)), M.Template(focus, D.Nil, L.App(L.App(f, a), f))))
    expect M.join(C.Left, 0, allow, M.Identity(f), x, v) == D.None
```

## References

- Hoffman, B. (1995). Integrating "free" word order syntax and information structure. *Seventh Conference of the European Chapter of the Association for Computational Linguistics*, 245–252. [doi:10.3115/976973.977008](https://doi.org/10.3115/976973.977008)

---
title: "Memory usage in a topicalization"
description: "Reproduces published index, outdex, tenure, and size values for a topicalized object and compares the canonical word order."
---

Fronting an object separates it from the verb that selects it, and a top-down
parser that reads the fronted object first must hold the rest of the clause in
memory until it reaches the object's base position. This example works through
the topicalization in (1), which is the derivation that
[Graf, Monette, & Zhang (2017, Figure 7, p. 69)](https://doi.org/10.15398/jlm.v5i1.157)
annotate, and compares it with the canonical order in (2).

1. *John, the girl likes.*
2. *The girl likes John.*

The tests check the [memory measures](../memory.qvr.md) of (1) against the
values that those authors report, and then vary the derivation to show what
each function rejects. The values for (2) are not taken from the source. They
are the output of the same functions on a proof written for this example, and
they illustrate the comparison of two derivations. On these two proofs, every
measure is higher for (1) than for (2).

```qvr
import mg.chains as M
import mg.examples.rule_profiles as Profiles
import mg.derivations as T
import mg.memory as S
import mg.memory.leaves as Leaves
import mg.memory.movement as Movement
import std.data as D
open M
```

## The derivation

The lexicon has three silent heads. The complementizer attracts a topic, tense
attracts the nominative subject, and the head `v` selects the verb phrase and
the subject and then checks accusative case on the object. Since the object
bears `-acc -top`, its first Move leaves it in the store, and it is pronounced
only when the complementizer attracts it. Both proofs are evaluated under the
[`standard()`](rule_profiles.qvr.md) rules, in which a lexical head takes its
argument on the right and a derived head on the left.

In `fronted`, leaves 0 to 6 are the complementizer, tense, `v`, *likes*,
*John*, *the*, and *girl*, which is also their proof order. The canonical
order in `canonical` uses entries 7 to 9: a complementizer that attracts
nothing, a `v` that checks no case, and an object with no licensees.

The block below defines the lexicon, the two proofs, and two helpers that
apply [`realize`](../derivations.qvr.md#one-grammar-for-the-entire-tree) and
[`ranks`](../memory/leaves.qvr.md#reading-positions-off-indicator-spellings)
to a proof under this lexicon.

```qvr
define lexicon() : D.List[T.Entry] !{} =
    let c = T.Item("", Sel(ByStatus, Separate, "t", Lic(Overt, "top", Cat("c", End))))
    let t = T.Item("", Sel(ByStatus, Separate, "v", Lic(Overt, "nom", Cat("t", End))))
    let v = T.Item("", Sel(ByStatus, Separate, "V", Sel(ByStatus, Separate, "d", Lic(Overt, "acc", Cat("v", End)))))
    let likes = T.Item("likes", Sel(ByStatus, Separate, "d", Cat("V", End)))
    let john = T.Item("John", Cat("d", Lce("acc", Lce("top", End))))
    let the = T.Item("the", Sel(ByStatus, Separate, "n", Cat("d", Lce("nom", End))))
    let girl = T.Item("girl", Cat("n", End))
    let plain_c = T.Item("", Sel(ByStatus, Separate, "t", Cat("c", End)))
    let plain_v = T.Item("", Sel(ByStatus, Separate, "V", Sel(ByStatus, Separate, "d", Cat("v", End))))
    let plain_john = T.Item("John", Cat("d", End))
    let first = D.Cons(c, D.Cons(t, D.Cons(v, D.Cons(likes, D.Cons(john, D.Nil)))))
    let second = D.Cons(the, D.Cons(girl, D.Cons(plain_c, D.Cons(plain_v, D.Cons(plain_john, D.Nil)))))
    D.append[T.Entry](first, second)

define fronted() : T.Tree !{} =
    let vp = T.Join(Pending, T.Leaf(3), T.Leaf(4))
    let v_bar = T.Join(Pending, T.Leaf(2), vp)
    let dp = T.Join(Pending, T.Leaf(5), T.Leaf(6))
    let v_phrase = T.Attract(0, Pending, T.Join(Pending, v_bar, dp))
    let t_phrase = T.Attract(0, Pending, T.Join(Pending, T.Leaf(1), v_phrase))
    return T.Attract(0, Pending, T.Join(Pending, T.Leaf(0), t_phrase))

define canonical() : T.Tree !{} =
    let vp = T.Join(Pending, T.Leaf(3), T.Leaf(9))
    let v_bar = T.Join(Pending, T.Leaf(8), vp)
    let dp = T.Join(Pending, T.Leaf(5), T.Leaf(6))
    let t_phrase = T.Attract(0, Pending, T.Join(Pending, T.Leaf(1), T.Join(Pending, v_bar, dp)))
    return T.Join(Pending, T.Leaf(7), t_phrase)

define spoken(proof : T.Tree, start : String) : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let entries <- lexicon()
    T.realize(rules, entries, start, proof)

define order(proof : T.Tree, start : String) : D.Option[D.List[D.Option[Int]]] !{} =
    let rules <- Profiles.standard()
    let entries <- lexicon()
    Leaves.ranks(rules, entries, start, proof)
```

## Where each leaf is pronounced

The derived string of (1) is *John C the girl T v likes*, counting the three
silent heads ([Graf, Monette, & Zhang, 2017, p. 69](https://doi.org/10.15398/jlm.v5i1.157)). The first test below
compares the ranks of the leaves of `fronted`, listed in proof order, with
their positions in that string: the complementizer is second, and *John*, the
fifth leaf of the proof, is first. In (2) the object is last. The test also
checks the string that each proof derives, in which the silent heads do not
appear.

```qvr
define wrap(values : D.List[Int]) : D.List[D.Option[Int]] !{} =
    case values
        D.Nil =>
            return D.Nil
        D.Cons(value, rest) =>
            let more <- wrap(rest)
            return D.Cons(D.Some(value), more)

export define ranked(values : D.List[Int]) : D.Option[D.List[D.Option[Int]]] !{} =
    let wrapped <- wrap(values)
    return D.Some(wrapped)

test "ranks give the surface position of overt and silent leaves" =
    expect spoken(fronted(), "c") == D.Some("Johnthegirllikes")
    expect order(fronted(), "c") == ranked(D.Cons(1, D.Cons(4, D.Cons(5, D.Cons(6, D.Cons(0, D.Cons(2, D.Cons(3, D.Nil))))))))
    expect spoken(canonical(), "c") == D.Some("thegirllikesJohn")
    expect order(canonical(), "c") == ranked(D.Cons(0, D.Cons(3, D.Cons(4, D.Cons(5, D.Cons(6, D.Cons(1, D.Cons(2, D.Nil))))))))
```

## Index and outdex

The table gives the annotation of (1). Each row is a node of the derivation,
identified by the label that Graf, Monette, & Zhang use for it and by its
address in the proof, with the index $\iota$, the outdex $o$, and the tenure
$o - \iota$. The rows are in the order in which the parser finishes the nodes,
so the outdices run from 2 to 17. The indices and outdices are those printed
in Figure 7 of the source for all sixteen nodes.

| Node | Address | $\iota$ | $o$ | Tenure |
|---|---|---|---|---|
| CP (Move) | root | 1 | 2 | 1 |
| C′ (Merge) | 0 | 2 | 3 | 1 |
| TP (Move) | 0.1 | 3 | 4 | 1 |
| T′ (Merge) | 0.1.0 | 4 | 5 | 1 |
| vP (Move) | 0.1.0.1 | 5 | 6 | 1 |
| vP (Merge) | 0.1.0.1.0 | 6 | 7 | 1 |
| v′ (Merge) | 0.1.0.1.0.0 | 7 | 8 | 1 |
| VP (Merge) | 0.1.0.1.0.0.1 | 8 | 9 | 1 |
| *John* | 0.1.0.1.0.0.1.1 | 9 | 10 | 1 |
| C | 0.0 | 3 | 11 | 8 |
| DP (Merge) | 0.1.0.1.0.1 | 7 | 12 | 5 |
| *the* | 0.1.0.1.0.1.0 | 12 | 13 | 1 |
| *girl* | 0.1.0.1.0.1.1 | 12 | 14 | 2 |
| T | 0.1.0.0 | 5 | 15 | 10 |
| v | 0.1.0.1.0.0.0 | 8 | 16 | 8 |
| *likes* | 0.1.0.1.0.0.1.0 | 9 | 17 | 8 |

Two aspects of the table are of note. First, the parser descends without
interruption from the root to *John*, taking at every Merge node the daughter
that contains the leftmost word of the string. That daughter is the selected
one at C′, T′, v′, and VP, and it is the selector at the Merge node labeled
vP, whose selected daughter is the subject. Second, every head that the parser
passes on the way waits until *John* has been scanned: the complementizer,
tense, `v`, and *likes* each have a tenure of 8 or more, and the subject waits
for 5 steps. These five nodes are the payload of the derivation.

The test below checks the index column and the outdex column of the table in
the order of its rows, and it checks the addresses of the ninth and tenth
rows, where the parser turns from *John* to the complementizer. It also checks
the indices and outdices of (2), which the next section uses.

```qvr
define indices(visits : D.List[S.Visit]) : D.List[Int] !{} =
    case visits
        D.Nil =>
            return D.Nil
        D.Cons(visit, rest) =>
            let more <- indices(rest)
            return D.Cons(visit.index, more)

define outdices(visits : D.List[S.Visit]) : D.List[Int] !{} =
    case visits
        D.Nil =>
            return D.Nil
        D.Cons(visit, rest) =>
            let more <- outdices(rest)
            return D.Cons(visit.outdex, more)

define addresses(visits : D.List[S.Visit]) : D.List[D.List[Int]] !{} =
    case visits
        D.Nil =>
            return D.Nil
        D.Cons(visit, rest) =>
            let more <- addresses(rest)
            return D.Cons(visit.address, more)

define annotation(proof : T.Tree) : D.Option[D.List[S.Visit]] !{} =
    let rules <- Profiles.standard()
    let entries <- lexicon()
    S.annotate(rules, entries, "c", proof)

define conjectured(proof : T.Tree) : D.Option[D.List[Int]] !{} =
    let visits <- annotation(proof)
    case visits
        D.Some(nodes) =>
            let values <- indices(nodes)
            return D.Some(values)
        _ =>
            return D.None

define finished(proof : T.Tree) : D.Option[D.List[Int]] !{} =
    let visits <- annotation(proof)
    case visits
        D.Some(nodes) =>
            let values <- outdices(nodes)
            return D.Some(values)
        _ =>
            return D.None

define steps(low : Int, high : Int) : D.Option[D.List[Int]] !{} =
    let values <- D.range(low, high)
    return D.Some(values)

# The addresses of the ninth and tenth nodes that the parser finishes.
define turning_point() : D.Option[D.List[D.List[Int]]] !{} =
    let proof <- fronted()
    let visits <- annotation(proof)
    case visits
        D.Some(nodes) =>
            let paths <- addresses(nodes)
            let tail <- D.drop[D.List[Int]](8, paths)
            let pair <- D.take[D.List[Int]](2, tail)
            return D.Some(pair)
        _ =>
            return D.None

define object_path() : D.List[Int] !{} =
    return D.Cons(0, D.Cons(1, D.Cons(0, D.Cons(1, D.Cons(0, D.Cons(0, D.Cons(1, D.Cons(1, D.Nil))))))))

define subject_path() : D.List[Int] !{} =
    return D.Cons(0, D.Cons(1, D.Cons(0, D.Cons(1, D.Cons(0, D.Cons(1, D.Nil))))))

define expected_turn() : D.Option[D.List[D.List[Int]]] !{} =
    let obj <- object_path()
    let complementizer = D.Cons(0, D.Cons(0, D.Nil))
    return D.Some(D.Cons(obj, D.Cons(complementizer, D.Nil)))

test "the annotation matches the published indices and outdices" =
    expect conjectured(fronted()) == D.Some(D.Cons(1, D.Cons(2, D.Cons(3, D.Cons(4, D.Cons(5, D.Cons(6, D.Cons(7, D.Cons(8, D.Cons(9, D.Cons(3, D.Cons(7, D.Cons(12, D.Cons(12, D.Cons(5, D.Cons(8, D.Cons(9, D.Nil)))))))))))))))))
    expect finished(fronted()) == steps(2, 18)
    expect turning_point() == expected_turn()
    expect conjectured(canonical()) == D.Some(D.Cons(1, D.Cons(2, D.Cons(2, D.Cons(4, D.Cons(5, D.Cons(6, D.Cons(7, D.Cons(7, D.Cons(5, D.Cons(6, D.Cons(11, D.Cons(11, D.Cons(13, D.Cons(13, D.Nil)))))))))))))))
    expect finished(canonical()) == steps(2, 16)
```

## Tenure and size

(1) has two movers. The subject is conjectured at step 7 and lands at the TP
node, conjectured at step 3, for a size of 4. The object is conjectured at step
9 and lands for the last time at the root, for a size of 8. Its first Move, at
the vP node, is not its highest, and so it does not enter the measure.

The table gives the measures of the two derivations. The values for (1) are
the ones that [Graf, Monette, & Zhang (2017, §3.2, pp. 74–75)](https://doi.org/10.15398/jlm.v5i1.157) report for their
Figure 7, and the values for (2) are illustrative output.

| | $\mathrm{MaxT}$ | $\mathrm{SumT}$ | $\mathrm{Box}$ | $\mathrm{Movers}$ | $\mathrm{MaxS}$ | $\mathrm{SumS}$ |
|---|---|---|---|---|---|---|
| (1) *John, the girl likes* | 10 | 39 | 5 | 2 | 8 | 12 |
| (2) *The girl likes John* | 5 | 10 | 2 | 1 | 4 | 4 |

(2) is lower on every measure. Its only nontrivial tenures are those of tense
and of the node that dominates `v` and the verb phrase, both of which wait for
the subject, and its only mover is that subject.

The test below checks the two dependencies of (1) as
[`displacements`](../memory/movement.qvr.md#movement-dependencies) returns
them and then the six fields of `Memory` for each derivation, in the column
order of the table.

```qvr
define summary(proof : T.Tree, start : String) : D.Option[D.List[Int]] !{} =
    let rules <- Profiles.standard()
    let entries <- lexicon()
    let result <- S.memory(rules, entries, start, proof)
    case result
        D.Some(m) =>
            return D.Some(D.Cons(m.max_tenure, D.Cons(m.sum_tenure, D.Cons(m.payload, D.Cons(m.movers, D.Cons(m.max_size, D.Cons(m.sum_size, D.Nil)))))))
        _ =>
            return D.None

define arcs(proof : T.Tree) : D.Option[D.List[Movement.Displacement]] !{} =
    let rules <- Profiles.standard()
    let entries <- lexicon()
    Movement.displacements(rules, entries, "c", proof)

define expected_arcs() : D.Option[D.List[Movement.Displacement]] !{} =
    let obj <- object_path()
    let subj <- subject_path()
    let root = (D.Nil : D.List[Int])
    let tense_phrase = D.Cons(0, D.Cons(1, D.Nil))
    return D.Some(D.Cons(Movement.Landed(obj, root), D.Cons(Movement.Landed(subj, tense_phrase), D.Nil)))

test "a fronted object raises every measure" =
    expect arcs(fronted()) == expected_arcs()
    expect summary(fronted(), "c") == D.Some(D.Cons(10, D.Cons(39, D.Cons(5, D.Cons(2, D.Cons(8, D.Cons(12, D.Nil)))))))
    expect summary(canonical(), "c") == D.Some(D.Cons(5, D.Cons(10, D.Cons(2, D.Cons(1, D.Cons(4, D.Cons(4, D.Nil)))))))
```

## Proofs without a measure

A measure is defined only for a proof that converges. The test below covers
three ways of failing. Asking for the start category `t` in place of `c`
leaves `fronted` without ranks, locations, or measures. Omitting the final
Move, as `stranded` does, leaves the topic in the store, and the proof then
has no locations, annotation, dependencies, or measures. A leaf whose index
lies outside the lexicon, as in `unknown`, has no locations or measures.

```qvr
define stranded() : T.Tree !{} =
    let vp = T.Join(Pending, T.Leaf(3), T.Leaf(4))
    let v_bar = T.Join(Pending, T.Leaf(2), vp)
    let dp = T.Join(Pending, T.Leaf(5), T.Leaf(6))
    let v_phrase = T.Attract(0, Pending, T.Join(Pending, v_bar, dp))
    let t_phrase = T.Attract(0, Pending, T.Join(Pending, T.Leaf(1), v_phrase))
    return T.Join(Pending, T.Leaf(0), t_phrase)

define unknown() : T.Tree !{} =
    return T.Join(Pending, T.Leaf(3), T.Leaf(40))

define placed(proof : T.Tree, start : String) : Bool !{} =
    let rules <- Profiles.standard()
    let entries <- lexicon()
    let tree <- Leaves.locate(rules, entries, start, proof)
    case tree
        D.Some(_) =>
            return true
        _ =>
            return false

test "a proof that does not converge has no ranks, locations, or measures" =
    expect placed(fronted(), "c")
    expect not placed(fronted(), "t")
    expect order(fronted(), "t") == D.None
    expect summary(fronted(), "t") == D.None
    expect not placed(stranded(), "c")
    expect summary(stranded(), "c") == D.None
    expect conjectured(stranded()) == D.None
    expect arcs(stranded()) == D.None
    expect not placed(unknown(), "V")
    expect summary(unknown(), "V") == D.None
```

The [movement variants](memory_variants.qvr.md) apply the same functions to a
choice among matching chains, a covert dependency, and a discarded chain.

## References

- Graf, T., Monette, J., & Zhang, C. (2017). Relative clauses as a benchmark for Minimalist parsing. *Journal of Language Modelling*, 5(1), 57–106. [doi:10.15398/jlm.v5i1.157](https://doi.org/10.15398/jlm.v5i1.157)

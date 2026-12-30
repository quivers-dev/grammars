---
title: "Subsumption and generalization"
description: "Decides subsumption between two feature structures and computes their generalization, the most informative graph that subsumes both."
---

Consider two descriptions of *Jo persuaded Bo to leave*. Both specify a
matrix object and an embedded subject, but only the second requires that the
object be the subject. Capturing the sense in which the second description is
more informative requires comparing the two independently of the identifiers
used in the two [feature structures](structures.qvr.md).

This module provides the two comparisons that the information order supports:
(i) *subsumption*, which decides whether one graph is at least as informative
as another; and (ii) *generalization*, which constructs the most informative
graph that subsumes two given graphs. Generalization is the dual of
[unification](structures.qvr.md) and is also known as
[anti-unification](https://en.wikipedia.org/wiki/Anti-unification).

## Subsumption as a morphism

Let $F = (Q, \bar{q}, \theta, \delta)$ and $F' = (Q', \bar{q}', \theta',
\delta')$ be solved graphs with the same number of roots. Following
[Carpenter (1992)](https://doi.org/10.1017/CBO9780511530098), $F$ *subsumes*
$F'$, written $F \sqsubseteq F'$, just in case there is a function $h : Q \to
Q'$ that satisfies three conditions.

$$
h(q_i) = q_i'
\qquad\qquad
h(\delta(q, k)) = \delta'(h(q), k) \text{ whenever } \delta(q, k) \text{ is defined}
\qquad\qquad
\theta'(h(q)) \le \theta(q)
$$

That is, $h$ takes each root to the corresponding root, preserves arcs, and
maps each node to a node whose sort is at least as specific. Two distinct
nodes may have the same image. But because $h$ is a function, two paths that
reach the same node in $F$ must reach the same node in $F'$. Subsumption thus
preserves structure sharing in one direction only: the more specific graph
may identify paths that the more general graph keeps apart.

Since every node of $F$ is reachable from a root and $\delta'$ is a function,
there is at most one candidate for $h$, and it can be constructed by
traversing $F$ from its roots. The search state records, for each node of $F$
visited so far, its image.

The three private types below represent that state. A `Task` is a pending
pair of nodes, reached either as a pair of roots or along an arc. A `Search`
holds the fixed parameters, in which the Boolean selects subsumption when
`true` and generalization when `false`. An `Output` holds the table of pairs
seen so far together with the roots and facts of the graph under
construction.

```qvr
import std.data as D
import grammar.sorts as S
import grammar.structures as G

family Task : Type
    constructor PairRoots : Int, Int -> Task
    constructor PairArc : Int, String, Int, Int -> Task

family Search : Type
    constructor Compare : S.Hierarchy, Bool, G.Graph, G.Graph -> Search

family Output : Type
    constructor Product : D.List[Int * Int * Int], D.List[Int], D.List[G.Fact] -> Output
```

## Remembering a correspondence

Both comparisons traverse pairs $(q, q')$ of nodes, one from each graph,
beginning with the pairs of corresponding roots. They differ in what they do
when a node of $F$ is paired a second time.

For subsumption, a node $q$ that has been paired with $q'$ must not be paired
with any other node, since $h$ is a function. The table lookup `prior`
signals this failure by returning the index $-1$ when `check` is set.

For generalization, each distinct pair $(q, q')$ becomes a node of the
result. Two paths thus lead to the same node in the generalization just in
case they do so in both graphs.

The block below defines `prior` and `roots`, which pairs the two root lists
position by position and returns `D.None` if their lengths differ.

```qvr
define prior(table : D.List[Int * Int * Int], check : Bool, a : Int, b : Int) : D.Option[Int] !{} =
    let found <- D.find[Int * Int * Int](relevant, table)
    case found
        D.None =>
            return D.None
        D.Some((_, y, i)) =>
            if y == b then
                return D.Some(i)
            else
                return D.Some(-1)
where
    define relevant(entry : Int * Int * Int) : Bool !{} =
        let (x, y, _) = entry
        return x == a && (y == b || check)

define roots(xs : D.List[Int], ys : D.List[Int]) : D.Option[D.List[Task]] !{} =
    let m <- D.length[Int](xs)
    let n <- D.length[Int](ys)
    if m == n then
        let pairs <- D.zip[Int, Int](xs, ys)
        let tasks <- D.List.map[Int * Int, Task](as_task, pairs)
        return D.Some(tasks)
    else
        return D.None
where
    define as_task(pair : Int * Int) : Task !{} =
        let (x, y) = pair
        return PairRoots(x, y)
```

## Following attributes

Suppose that only the first graph specifies the number of the subject. This
graph cannot subsume the second, since the specification for number is lost
in going from the first to the second: the second condition on $h$ requires
every arc of $F$ to have a counterpart in $F'$. Generalizing the two graphs
retains only the attributes they share, and the two values of each such
attribute are compared in turn.

`children` implements both behaviors. For each arc out of the left node, it
adds a task if the right node has an arc for the same attribute. If the right
node has none, it fails under subsumption and skips the arc under
generalization. `record_link` adds the root or the arc that leads to a node
of the result, and `pair` extracts the two nodes of a task.

```qvr
define children(search : Search, i : Int, b : Int, edges : D.List[String * Int], pending : D.List[Task]) : D.Option[D.List[Task]] !{} =
    D.fold_left[String * Int, D.Option[D.List[Task]]](pair_arc, D.Some(pending), edges)
where
    define pair_arc(so_far : D.Option[D.List[Task]], edge : String * Int) : D.Option[D.List[Task]] !{} =
        let Compare(_, check, _, right) = search
        let (k, x) = edge
        case so_far
            D.None =>
                return D.None
            D.Some(tasks) =>
                let target <- G.follow(right, b, k)
                case target
                    D.Some(y) =>
                        return D.Some(D.Cons(PairArc(i, k, x, y), tasks))
                    D.None =>
                        if check then
                            return D.None
                        else
                            return D.Some(tasks)

define record_link(task : Task, i : Int, output : Output) : Output !{} =
    let Product(table, rs, fs) = output
    case task
        PairRoots(_, _) =>
            return Product(table, D.Cons(i, rs), fs)
        PairArc(n, k, _, _) =>
            return Product(table, rs, D.Cons(G.Arc(n, k, i), fs))

define pair(task : Task) : Int * Int !{} =
    case task
        PairRoots(a, b) =>
            return (a, b)
        PairArc(_, _, a, b) =>
            return (a, b)
```

## Comparing sorts

For subsumption to hold, the sort of the second node must be a
[subtype](sorts.qvr.md) of the sort of the first. The generalization instead
takes the least upper bound of the two sorts, that is, their
[join](sorts.qvr.md), and `common` selects between the two.

`compare_pairs` records each pair of nodes before it follows any of the
pair's outgoing arcs, so that a path back to the pair leads to the node
already constructed. This is the reason that both comparisons terminate on
cyclic graphs: there are at most $|Q| \cdot |Q'|$ pairs, and each is expanded
once. The node that stands for a pair in the output is named by the size of
the table when the pair is first seen.

```qvr
define common(h : S.Hierarchy, check : Bool, a : S.Sort, b : S.Sort) : D.Option[S.Sort] !{} =
    if check then
        let ok <- S.subtype(h, b, a)
        if ok then
            return D.Some(a)
        else
            return D.None
    else
        S.join(h, a, b)

define compare_pairs(search : Search, todo : D.List[Task], output : Output) : D.Option[G.Graph] !{} =
    let Product(table, rs, fs) = output
    let Compare(h, check, left, right) = search
    case todo
        D.Nil =>
            let ordered <- D.reverse[Int](rs)
            return D.Some(G.Roots(ordered, fs))
        D.Cons(task, rest) =>
            let ids <- pair(task)
            let found <- prior(table, check, ids[0], ids[1])
            case found
                D.Some(i) if i < 0 =>
                    return D.None
                D.Some(i) =>
                    let next <- record_link(task, i, output)
                    compare_pairs(search, rest, next)
                D.None =>
                    let a <- G.label(left, ids[0])
                    let b <- G.label(right, ids[1])
                    let kind <- common(h, check, a, b)
                    let i <- D.length[Int * Int * Int](table)
                    let arcs <- G.outgoing(left, ids[0])
                    let more <- children(search, i, ids[1], arcs, rest)
                    case (kind, more)
                        (D.Some(t), D.Some(pending)) =>
                            let seen = D.Cons((ids[0], ids[1], i), table)
                            let next <- record_link(task, i, Product(seen, rs, D.Cons(G.Typed(i, t), fs)))
                            compare_pairs(search, pending, next)
                        _ =>
                            return D.None
```

## Generalization as a product

The generalization $F \sqcap F'$ is the graph whose nodes are the pairs
reachable from the pairs of corresponding roots.

$$
\delta_\sqcap((q, q'), k) = (\delta(q, k),\ \delta'(q', k)) \text{ when both are defined}
\qquad\qquad
\theta_\sqcap(q, q') = \theta(q) \vee \theta'(q')
$$

This is the reachable part of the product of the two graphs, viewed as
deterministic automata over attributes. The projections onto the two
components are morphisms in the sense above, and so $F \sqcap F'$ subsumes
both $F$ and $F'$. It is the greatest lower bound of the two graphs in the
subsumption order, up to the renaming of nodes, provided that every join of
sorts it requires exists. If some pair of sorts has several minimal upper
bounds and thus no join, `generalize` returns `D.None`.

A potential worry about this last case is that a generalization always
exists in principle, since the graph with unconstrained roots subsumes
everything. While returning that graph, or using $\top$ in place of a missing
join, would make the operation total, the result would no longer be the
greatest lower bound, and a caller could not tell the two situations apart.
We thus let the operation fail, which leaves the caller free to make the
hierarchy [bounded
complete](https://en.wikipedia.org/wiki/Bounded_complete_poset) for joins.

## Aligning the roots

Corresponding roots are compared in the order in which they occur in each
description. Both exported operations first [solve](structures.qvr.md) their
inputs under the given hierarchy and policy on cycles, and both fail if
either input lacks a solution or if the two have different numbers of roots.
`subsumes` reports such a failure as `false` and `generalize` as `D.None`.

Neither the greatest-lower-bound property nor the uniqueness of $h$ is proved
mechanically. The [examples involving
control](examples/conformance.qvr.md) check the comparison on graphs with no
sort requirements: subsumption holds from a graph that keeps two paths apart
to one that identifies them and fails in the other direction, generalization
keeps an identification only when both inputs have it, and a finite map
decides subsumption between two cyclic graphs. No example exercises the
condition on sorts or a missing join.

```qvr
define compare_graphs(h : S.Hierarchy, cycles : G.Cycles, left : G.Graph, right : G.Graph, check : Bool) : D.Option[G.Graph] !{} =
    let x <- G.solve(h, cycles, left)
    let y <- G.solve(h, cycles, right)
    case (x, y)
        (D.Some(a), D.Some(b)) =>
            let G.Roots(xs, _) = a
            let G.Roots(ys, _) = b
            let todo <- roots(xs, ys)
            case todo
                D.Some(tasks) =>
                    compare_pairs(Compare(h, check, a, b), tasks, Product(D.Nil, D.Nil, D.Nil))
                D.None =>
                    return D.None
        _ =>
            return D.None

#! The first graph subsumes the second iff a map taking each root to the
#! corresponding root preserves arcs, structure sharing, and sort constraints.
#! example "sorts and roots":
#!     expect subsumes(S.Below("word", "sign", S.Flat), G.Acyclic, G.rooted(D.Cons(G.Typed(0, S.Kind("sign")), D.Nil)), G.rooted(D.Cons(G.Typed(0, S.Kind("word")), D.Nil)))
#!     expect not subsumes(S.Below("word", "sign", S.Flat), G.Acyclic, G.rooted(D.Cons(G.Typed(0, S.Kind("word")), D.Nil)), G.rooted(D.Cons(G.Typed(0, S.Kind("sign")), D.Nil)))
#!     expect not subsumes(S.Flat, G.Acyclic, G.Roots(D.Cons(0, D.Cons(1, D.Nil)), D.Nil), G.rooted(D.Nil))
#!     expect not subsumes(S.Flat, G.Acyclic, G.rooted(D.Nil), G.Roots(D.Cons(0, D.Cons(1, D.Nil)), D.Nil))
export define subsumes(h : S.Hierarchy, cycles : G.Cycles, general : G.Graph, specific : G.Graph) : Bool !{} =
    let mapping <- compare_graphs(h, cycles, general, specific, true)
    D.is_some[G.Graph](mapping)

#! Return the least general generalization up to renaming, provided that the
#! necessary joins exist in the sort hierarchy.
#! example "joins of sorts":
#!     expect generalize(S.Below("a", "p", S.Below("b", "p", S.Flat)), G.Acyclic, G.rooted(D.Cons(G.Typed(0, S.Kind("a")), D.Nil)), G.rooted(D.Cons(G.Typed(0, S.Kind("b")), D.Nil))) == D.Some(G.Roots(D.Cons(0, D.Nil), D.Cons(G.Typed(0, S.Kind("p")), D.Nil)))
#!     expect generalize(S.Below("c", "a", S.Below("c", "b", S.Below("d", "a", S.Below("d", "b", S.Flat)))), G.Acyclic, G.rooted(D.Cons(G.Typed(0, S.Kind("c")), D.Nil)), G.rooted(D.Cons(G.Typed(0, S.Kind("d")), D.Nil))) == D.None
#!     expect generalize(S.Flat, G.Acyclic, G.Roots(D.Cons(0, D.Cons(1, D.Nil)), D.Nil), G.rooted(D.Nil)) == D.None
export define generalize(h : S.Hierarchy, cycles : G.Cycles, left : G.Graph, right : G.Graph) : D.Option[G.Graph] !{} =
    compare_graphs(h, cycles, left, right, false)
```

## The laws as properties

The properties below check the laws of this module on graphs drawn from three
nodes, two attributes and both kinds of fact, under the flat hierarchy and
the `Acyclic` policy. Many drawn descriptions have no solution, since a drawn
node need not be reachable from the root or an identification may close a
cycle, and each law holds of those trivially. `Drawn` is a drawn list of facts
and `drawn` reads it as a graph with one root, node $0$. Each property checks
its law on the cases it draws and proves nothing. Since unification names the
nodes of its result, `equivalent` compares two results by subsumption in both
directions, and the last three properties state that unification commutes up
to equivalence and is the least upper bound of graphs with a solution.

```qvr
family Node : Type
    constructor First : Node
    constructor Second : Node
    constructor Third : Node

family Drawn : Type
    constructor Done : Drawn
    constructor Link : Node, Bool, Node, Drawn -> Drawn
    constructor Share : Node, Node, Drawn -> Drawn

define node(n : Node) : Int !{} =
    case n
        First =>
            return 0
        Second =>
            return 1
        Third =>
            return 2

define facts(d : Drawn) : D.List[G.Fact] !{} =
    case d
        Done =>
            return D.Nil
        Link(a, f, b, rest) =>
            let i <- node(a)
            let j <- node(b)
            let tail <- facts(rest)
            if f then
                return D.Cons(G.Arc(i, "f", j), tail)
            else
                return D.Cons(G.Arc(i, "g", j), tail)
        Share(a, b, rest) =>
            let i <- node(a)
            let j <- node(b)
            let tail <- facts(rest)
            return D.Cons(G.Same(i, j), tail)

define drawn(d : Drawn) : G.Graph !{} =
    let fs <- facts(d)
    G.rooted(fs)

define reflexive(x : Drawn) : Bool !{} =
    let g <- drawn(x)
    let solved <- G.solve(S.Flat, G.Acyclic, g)
    let itself <- subsumes(S.Flat, G.Acyclic, g, g)
    let solvable <- D.is_some[G.Graph](solved)
    return itself == solvable

define lower_bound(x : Drawn, y : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let met <- generalize(S.Flat, G.Acyclic, a, b)
    case met
        D.None =>
            return true
        D.Some(m) =>
            let left <- subsumes(S.Flat, G.Acyclic, m, a)
            let right <- subsumes(S.Flat, G.Acyclic, m, b)
            return left && right

define greatest(x : Drawn, y : Drawn, z : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let c <- drawn(z)
    let met <- generalize(S.Flat, G.Acyclic, a, b)
    let above_a <- subsumes(S.Flat, G.Acyclic, c, a)
    let above_b <- subsumes(S.Flat, G.Acyclic, c, b)
    case met
        D.Some(m) if above_a && above_b =>
            subsumes(S.Flat, G.Acyclic, c, m)
        _ =>
            return true

define equivalent(u : D.Option[G.Graph], v : D.Option[G.Graph]) : Bool !{} =
    case (u, v)
        (D.None, D.None) =>
            return true
        (D.Some(a), D.Some(b)) =>
            let ab <- subsumes(S.Flat, G.Acyclic, a, b)
            let ba <- subsumes(S.Flat, G.Acyclic, b, a)
            return ab && ba
        _ =>
            return false

define unify_commutes(x : Drawn, y : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let ab <- G.unify(S.Flat, G.Acyclic, a, b)
    let ba <- G.unify(S.Flat, G.Acyclic, b, a)
    equivalent(ab, ba)

define upper_bound(x : Drawn, y : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let joined <- G.unify(S.Flat, G.Acyclic, a, b)
    case joined
        D.None =>
            return true
        D.Some(u) =>
            let left <- subsumes(S.Flat, G.Acyclic, a, u)
            let right <- subsumes(S.Flat, G.Acyclic, b, u)
            return left && right

define least(x : Drawn, y : Drawn, z : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let c <- drawn(z)
    let below_a <- subsumes(S.Flat, G.Acyclic, a, c)
    let below_b <- subsumes(S.Flat, G.Acyclic, b, c)
    if below_a && below_b then
        let joined <- G.unify(S.Flat, G.Acyclic, a, b)
        case joined
            D.None =>
                return false
            D.Some(u) =>
                subsumes(S.Flat, G.Acyclic, u, c)
    else
        return true

property "subsumption is reflexive on graphs with a solution" [cases=300, size=5] forall (x : Drawn) =
    expect reflexive(x)

property "the generalization subsumes both graphs" [cases=300, size=5] forall (x : Drawn, y : Drawn) =
    expect lower_bound(x, y)

property "every graph that subsumes both graphs subsumes their generalization" [cases=300, size=4] forall (x : Drawn, y : Drawn, z : Drawn) =
    expect greatest(x, y, z)

property "unification commutes up to equivalence" [cases=300, size=4] forall (x : Drawn, y : Drawn) =
    expect unify_commutes(x, y)

property "the unification is subsumed by both graphs" [cases=300, size=4] forall (x : Drawn, y : Drawn) =
    expect upper_bound(x, y)

property "the unification is subsumed by every graph that both graphs subsume" [cases=300, size=3] forall (x : Drawn, y : Drawn, z : Drawn) =
    expect least(x, y, z)
```

Subsumption, unification, and generalization are thus the order, the join,
and the meet of a single structure on feature graphs, as they are for the
flat descriptions of [feature bundles](features.qvr.md).
[Appropriateness](appropriateness.qvr.md) constrains which attributes a graph
may contain at all.

## References

- Carpenter, B. (1992). *The logic of typed feature structures*. Cambridge University Press. [doi:10.1017/CBO9780511530098](https://doi.org/10.1017/CBO9780511530098)

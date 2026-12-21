---
title: "Solving descriptions into feature structures"
description: "Solves descriptions of sorts, arcs, and path identities into rooted feature structures, and unifies them at a root or path."
---

Suppose that the object of a matrix predicate also serves as the subject of
an embedded predicate, as in *Jo persuaded Bo to leave*. Specifying that both
arguments are third person leaves open whether they are the same argument.
Identifying the two paths in a [feature
structure](https://en.wikipedia.org/wiki/Feature_structure) makes a stronger
prediction: any further constraint imposed on the object must also hold of
the embedded subject.

This module represents feature structures as rooted, labeled graphs and
provides four things: (i) a description language of sort, arc, and identity
facts; (ii) a solver that turns a description into the graph it describes or
reports that there is none; (iii) unification at a root or at the value of a
path; and (iv) projection onto the part of a graph reachable from a node.
The description language and the operations that read a solved graph are defined in [`grammar.structures.graphs`](structures/graphs.qvr.md), which this module exports, and the solver uses the closure operations of [`grammar.structures.closure`](structures/closure.qvr.md). The module contains no tests of its own, and the [structure sharing
examples](examples/conformance.qvr.md) check each of the four on small
graphs.

```qvr
import std.data as D
import grammar.sorts as S
export import grammar.structures.graphs
import grammar.structures.graphs as G
import grammar.structures.closure as C
open G
open C
```

## Solving a description

A description $\Phi$ with roots $\bar{q}$ has a solution under a hierarchy
and a policy on cycles just in case the following conditions hold.

1. The list of roots is nonempty, the hierarchy is
   [valid](sorts.qvr.md), and every node identifier is nonnegative.
2. The meet of the sort requirements exists at every node of the quotient.
3. No symbol has an outgoing arc, and under `Acyclic` no cycle is reachable
   from a root.
4. Every node that the description mentions is reachable from a root.

When they hold, `solve` returns the quotient graph, in which each node bears
at most one sort fact and at most one arc for each attribute, and it
otherwise returns `D.None` without saying which condition failed. The graph
it returns is the least informative graph that satisfies $\Phi$, in the sense
of the subsumption order defined in [graph comparison](comparison.qvr.md).
This last claim follows from the construction of the quotient and is not
itself tested.

Which attributes a node of a particular sort can bear is a further question,
which [appropriateness](appropriateness.qvr.md) addresses.

```qvr
define nonnegative(i : Int) : Bool !{} =
    return i >= 0

#! Close the equations under functionality and check reachability, sort
#! compatibility, and the policy on cycles. An atomic symbol must be a leaf.
export define solve(h : S.Hierarchy, cycles : Cycles, g : Graph) : D.Option[Graph] !{} =
    let Roots(roots, facts) = g
    let ids <- identifiers(facts, roots)
    let positive <- D.all[Int](nonnegative, ids)
    let ok <- S.valid(h)
    case roots
        D.Cons(_, _) if ok && positive =>
            let Roots(rs, fs) <- quotient(roots, facts, facts)
            let mentioned <- identifiers(fs, rs)
            let result <- coalesce(h, fs, D.Nil)
            case result
                D.None =>
                    return D.None
                D.Some(xs) =>
                    let graph = Roots(rs, xs)
                    let visited <- visit(graph, cycles, rs, D.Nil, D.SetNil)
                    case visited
                        D.None =>
                            return D.None
                        D.Some(seen) =>
                            let ids_seen <- D.set_from_list[Int](D.ord_int, mentioned)
                            let all <- D.set_subset[Int](D.ord_int, ids_seen, seen)
                            if all then
                                return D.Some(graph)
                            else
                                return D.None
        _ =>
            return D.None
```

## Unification at a root or a path

The unification $F \sqcup G$ of two feature structures is the least
informative structure that both subsume. It can be computed by solving the
union of their descriptions together with one further fact, which identifies
the root of one with a node of the other.

$$
F \sqcup_{p, \pi} G = \mathrm{solve}\bigl(\Phi_F \cup \Phi_G' \cup \lbrace \mathtt{Same}(\delta_F^{\ast}(q_p, \pi),\ r_G') \rbrace\bigr)
$$

Here $\Phi_G'$ is the description of $G$ with its node names shifted past
those of $F$, and $r_G'$ is its single root. `unify_at` takes $\pi =
\varepsilon$ and thus identifies the root of a lexical description with a
particular daughter of a rule. `unify_path` identifies that root with the
value of a path that starts at the daughter.

Both operations return `D.None` in five cases: (i) either input lacks a
solution; (ii) the input $G$ has more than one root; (iii) $F$ has no root at
position $p$; (iv) the path $\pi$ is not already defined in $F$; or (v) the
combined description lacks a solution. The fourth case means that
`unify_path` does not extend $F$ with the arcs of a missing path.

In either operation, the refinement applies to all paths that end at the
same node, and the roots of $F$ keep their positions. The [agreement
example](examples/conformance.qvr.md) illustrates how a constraint on the
subject can thereby constrain the predicate. `unify` is the special case in
which $F$ too has a single root, and it returns `D.None` otherwise.

```qvr
#! Unify the input with the selected root of the rule, preserving the other
#! roots and any structure they share with it.
export define unify_at(h : S.Hierarchy, cycles : Cycles, context : Graph, position : Int, input : Graph) : D.Option[Graph] !{} =
    unify_path(h, cycles, context, position, D.Nil, input)

#! Unify the input with the value of a path from the selected root, preserving
#! reentrancies.
export define unify_path(h : S.Hierarchy, cycles : Cycles, context : Graph, position : Int, path : D.List[String], input : Graph) : D.Option[Graph] !{} =
    let left <- solve(h, cycles, context)
    let right <- solve(h, cycles, input)
    case (left, right)
        (D.Some(Roots(rs, fs)), D.Some(Roots(D.Cons(j, D.Nil), gs))) =>
            let first <- at(Roots(rs, fs), position, path)
            let ids <- identifiers(fs, rs)
            let maximum <- D.maximum[Int](D.ord_int, ids)
            case (first, maximum)
                (D.Some(i), D.Some(n)) =>
                    let fresh <- rename_facts(Shift(n + 1), gs)
                    let facts <- D.append[Fact](fs, fresh)
                    solve(h, cycles, Roots(rs, D.Cons(Same(i, j + n + 1), facts)))
                _ =>
                    return D.None
        _ =>
            return D.None

export define unify(h : S.Hierarchy, cycles : Cycles, left : Graph, right : Graph) : D.Option[Graph] !{} =
    let Roots(rs, _) = left
    case rs
        D.Cons(_, D.Nil) =>
            unify_at(h, cycles, left, 0, right)
        _ =>
            return D.None
```

## Projecting the result

After a functor has been combined with its argument, only the description of
the result may be of interest. The projection of a solved graph onto a node
$q$ retains exactly the nodes reachable from $q$, including any of these
nodes that the result shares with the argument.

$$
\mathrm{proj}(F, q) = \bigl(\lbrace \delta^{\ast}(q, \pi) : \pi \in \mathrm{Attr}^{\ast} \rbrace,\ \langle q \rangle,\ \theta,\ \delta\bigr)
$$

`project` returns `D.None` if the graph does not mention $q$. It traverses
under the `Rational` policy, and so a cycle below $q$ is retained. `nodes`
returns the set of all node names in a graph, including a root that no fact
mentions.

```qvr
#! Project a solved graph onto the subgraph reachable from one node.
export define project(g : Graph, id : Int) : D.Option[Graph] !{} =
    let Roots(rs, fs) = g
    let ids <- identifiers(fs, rs)
    let exists <- D.member[Int](D.eq_int, id, ids)
    if exists then
        let roots = D.Cons(id, D.Nil)
        let visited <- visit(g, Rational, roots, D.Nil, D.SetNil)
        case visited
            D.Some(known) =>
                let subset <- restrict(known, fs)
                return D.Some(Roots(roots, subset))
            D.None =>
                return D.None
    else
        return D.None

define restrict(seen : D.Set[Int], xs : D.List[Fact]) : D.List[Fact] !{} =
    D.filter[Fact](live, xs)
where
    define live(f : Fact) : Bool !{} =
        let source <- origin(f)
        D.set_member[Int](D.ord_int, source, seen)

define origin(f : Fact) : Int !{} =
    case f
        Typed(i, _) =>
            return i
        Arc(i, _, _) =>
            return i
        Same(i, _) =>
            return i

#! Return all the vertices of a solved graph, including any roots that are
#! leaves.
export define nodes(g : Graph) : D.Set[Int] !{} =
    let Roots(roots, facts) = g
    let ids <- identifiers(facts, roots)
    D.set_from_list[Int](D.ord_int, ids)
```

The operations here build and combine graphs. [Graph
comparison](comparison.qvr.md) asks whether one graph is at least as
informative as another and what two graphs have in common.
[Appropriateness](appropriateness.qvr.md) checks a graph against declarations
of which sorts bear which attributes, and [path queries](paths.qvr.md) test
it against a regular expression over attributes. For descriptions whose
values are all atomic, [feature bundles](features.qvr.md) provide the same
order with less machinery.

## References

- Carpenter, B. (1992). *The logic of typed feature structures*. Cambridge University Press. [doi:10.1017/CBO9780511530098](https://doi.org/10.1017/CBO9780511530098)
- Kasper, R. T., & Rounds, W. C. (1986). A logical semantics for feature structures. *Proceedings of the 24th Annual Meeting of the Association for Computational Linguistics*, 257–266. [doi:10.3115/981131.981166](https://doi.org/10.3115/981131.981166)
- Wintner, S., & Francez, N. (1995). Parsing with typed feature structures. *Proceedings of the Fourth International Workshop on Parsing Technologies*, 273–287. [aclanthology.org/1995.iwpt-1.33](https://aclanthology.org/1995.iwpt-1.33/)

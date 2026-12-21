---
title: "Graphs and their descriptions"
description: "Declares the facts that describe a feature structure, the graphs they form, and the operations that read a solved graph."
---

A feature structure is specified by a description, that is, a set of facts about the sorts of nodes, the arcs between them and the identities among them. A solver needs both the facts and the graph that they describe. This module declares the facts and the graphs, and it defines the operations that read a solved graph. [`grammar.structures`](../structures.qvr.md) exports it, and [`grammar.structures.closure`](closure.qvr.md) computes the identifications that a description forces.

## Graphs and descriptions

Following [Kasper and Rounds (1986)](https://doi.org/10.3115/981131.981166)
and [Carpenter (1992)](https://doi.org/10.1017/CBO9780511530098), we take a
feature structure over attributes $\mathrm{Attr}$ and
[sorts](../sorts.qvr.md) $\mathrm{Sort}$ to be a tuple

$$
F = (Q,\ \bar{q},\ \theta,\ \delta)
\qquad \theta : Q \to \mathrm{Sort}
\qquad \delta : Q \times \mathrm{Attr} \rightharpoonup Q
$$

wherein $Q$ is a finite set of nodes, $\bar{q} = \langle q_0, \ldots, q_{m-1}
\rangle$ is a nonempty sequence of roots, $\theta$ assigns each node a sort,
and $\delta$ is a partial function that gives the value of an attribute at a
node. Every node must be reachable from some root. Because $\delta$ is a
function of the node and the attribute, the graph is deterministic: a node
has at most one value for each attribute.

The tuple has several roots, following [Wintner and Francez (1995,
§§2–3)](https://aclanthology.org/1995.iwpt-1.33/), so that a single
*multirooted* structure can represent a rule. The roots are ordered, which
makes it possible to refer separately to each daughter and to the mother, and
structure shared between two roots expresses what the rule requires them to
have in common.

A description of a graph is a list of facts about nodes, which are named by
integers local to the description. There are three kinds of fact.

- `Typed(i, s)` requires that $\theta(i) \le s$.
- `Arc(i, k, j)` requires that $\delta(i, k) = j$.
- `Same(i, j)` requires that $i$ and $j$ be the same node.

The block below declares these types. A `Graph` pairs a list of roots with a
list of facts, and `rooted` builds a graph with the single root $0$. The type
`Cycles` has one constructor for each of the two policies on cyclic graphs
that are discussed [below](closure.qvr.md#cycles-and-sharing).

```qvr
import std.data as D
import grammar.sorts as S

export family Fact : Type deriving (Eq, Show)
    constructor Typed : Int * S.Sort -> Fact
    constructor Arc : Int * String * Int -> Fact
    constructor Same : Int * Int -> Fact

export family Graph : Type deriving (Eq, Show)
    constructor Roots : D.List[Int] * D.List[Fact] -> Graph

export family Cycles : Type deriving (Eq, Show)
    constructor Acyclic : Cycles
    constructor Rational : Cycles

export define rooted(facts : D.List[Fact]) : Graph !{} =
    return Roots(D.Cons(0, D.Nil), facts)
```

## Reading a solved graph

The value of a path $\pi = k_1 \cdots k_n$ from a node $q$ is obtained by
iterating $\delta$.

$$
\delta^{\ast}(q, \varepsilon) = q
\qquad\qquad
\delta^{\ast}(q, k\pi) = \delta^{\ast}(\delta(q, k), \pi)
$$

`label`, `follow`, and `walk` compute $\theta$, $\delta$, and
$\delta^{\ast}$ on a graph whose description has been solved. On an unsolved
description they read the first matching fact and ignore any identity facts,
and so their results there need not agree with the solution.

A node whose sort is left unspecified is still available as a value, and
`label` returns $\top$ for it. But a path through an unspecified attribute is
undefined, and `follow` and `walk` return `D.None` for it. Thus, finding that
two paths are both undefined does not show that they have the same value.

```qvr
export define label(g : Graph, id : Int) : S.Sort !{} =
    let Roots(_, facts) = g
    let sorts <- D.filter_map[Fact, S.Sort](sort_of, facts)
    let first <- D.head[S.Sort](sorts)
    D.option_get_or[S.Sort](first, S.AnySort)
where
    define sort_of(f : Fact) : D.Option[S.Sort] !{} =
        case f
            Typed(n, t) if n == id =>
                return D.Some(t)
            _ =>
                return D.None

export define follow(g : Graph, id : Int, attribute : String) : D.Option[Int] !{} =
    let Roots(_, facts) = g
    let targets <- D.filter_map[Fact, Int](value_of, facts)
    D.head[Int](targets)
where
    define value_of(f : Fact) : D.Option[Int] !{} =
        case f
            Arc(n, k, target) if n == id && k == attribute =>
                return D.Some(target)
            _ =>
                return D.None

export define walk(g : Graph, id : Int, path : D.List[String]) : D.Option[Int] !{} =
    D.fold_left[String, D.Option[Int]](step, D.Some(id), path)
where
    define step(current : D.Option[Int], k : String) : D.Option[Int] !{} =
        case current
            D.None =>
                return D.None
            D.Some(n) =>
                follow(g, n, k)
```

## Root positions and node names

Solving an equation may change the name of a node that serves as a root.
Since the roots keep their order, the second daughter can still be referred
to by its position after the first has been unified with a lexical entry.
`at` evaluates $\delta^{\ast}(q_p, \pi)$ for the root at position $p$,
counting from zero, and returns `D.None` if there is no such root or the path
is undefined. `shared` decides the path equation

$$
q_a \cdot \pi \doteq q_b \cdot \pi'
\iff
\delta^{\ast}(q_a, \pi) \text{ and } \delta^{\ast}(q_b, \pi') \text{ are defined and equal}
$$

which is the sense in which two paths have the same value, as opposed to two
values of the same sort. `outgoing` lists the attributes defined at a node
together with their values.

```qvr
#! Look up a root by its position in the description, which is invariant under
#! renaming.
export define at(g : Graph, position : Int, path : D.List[String]) : D.Option[Int] !{} =
    let Roots(roots, _) = g
    let start <- D.nth[Int](roots, position)
    case start
        D.None =>
            return D.None
        D.Some(id) =>
            walk(g, id, path)

export define shared(g : Graph, a : Int, p : D.List[String], b : Int, q : D.List[String]) : Bool !{} =
    let x <- at(g, a, p)
    let y <- at(g, b, q)
    case (x, y)
        (D.Some(i), D.Some(j)) =>
            return i == j
        _ =>
            return false

export define outgoing(g : Graph, id : Int) : D.List[String * Int] !{} =
    let Roots(_, facts) = g
    D.filter_map[Fact, String * Int](field, facts)
where
    define field(f : Fact) : D.Option[String * Int] !{} =
        case f
            Arc(i, k, j) if i == id =>
                return D.Some((k, j))
            _ =>
                return D.None
```

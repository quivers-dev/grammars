---
title: "Regular path expressions"
description: "Evaluates regular path expressions on solved feature structures to state functional uncertainty, such as a topic embedded at any depth."
---

In *the song, Jo sang*, the topic is the object of the matrix predicate. In
*the song, Bo thinks Jo sang*, it is the object of the complement, and in
*the song, Mo said Bo thinks Jo sang*, the object of that complement's
complement. How can one state what these dependencies have in common without
specifying how deeply the object is embedded?

Following [Kaplan and Maxwell (1988,
§§1–2)](https://doi.org/10.3115/991635.991695), the dependency can be stated
with a [regular
expression](https://en.wikipedia.org/wiki/Regular_expression) over
attributes, an approach known as *functional uncertainty*. In this case, the
relevant paths consist of zero or more occurrences of `comp` followed by a
single occurrence of `obj`.

This module provides regular path expressions and their evaluation on a
finite [feature structure](structures.qvr.md) whose equations have already
been solved. That is, it decides whether a path that matches an expression
exists in a given graph. Constructing a graph that satisfies a set of
functional uncertainty equations is a separate problem, which is the subject
of Kaplan and Maxwell's algorithm and which this module does not address.

## Path expressions

A path expression is a term of the following grammar, where $k$ ranges over
attributes.

$$
\rho \ ::= \ \varepsilon \quad | \quad k \quad | \quad \rho + \rho \quad | \quad \rho \ \rho \quad | \quad \rho^{\ast}
$$

Each expression denotes a set of paths $L(\rho) \subseteq
\mathrm{Attr}^{\ast}$ in the usual way: $L(\varepsilon)$ contains only the
empty path, $L(k)$ only the one-step path $k$, and sum, concatenation, and
[star](https://en.wikipedia.org/wiki/Kleene_star) denote union,
concatenation, and iteration. The constructors `Epsilon`, `Step`, `Either`,
`Then`, and `Star` of the type declared below correspond to the five
productions. The dependency above is the expression $\mathtt{comp}^{\ast}\
\mathtt{obj}$.

```qvr
import grammar.structures as G
import std.data as D
import grammar.structures.closure as C

export family Path : Type deriving (Eq, Show)
    constructor Epsilon : Path
    constructor Step : String -> Path
    constructor Either : Path * Path -> Path
    constructor Then : Path * Path -> Path
    constructor Star : Path -> Path
```

## Evaluation as a closure

An expression is evaluated on a set of nodes and not on a single node, since
alternatives and iteration can lead from one node to several. For a set $S
\subseteq Q$, let $R_\rho(S)$ be the set of nodes reachable from some node of
$S$ along some path in $L(\rho)$.

$$
R_\rho(S) = \lbrace \delta^{\ast}(q, \pi) : q \in S,\ \pi \in L(\rho),\ \delta^{\ast}(q, \pi) \text{ is defined} \rbrace
$$

The set can be computed by recursion on $\rho$ without enumerating
$L(\rho)$, which may be infinite.

$$
R_\varepsilon(S) = S
\qquad\qquad
R_k(S) = \lbrace \delta(q, k) : q \in S \rbrace
$$

$$
R_{\rho + \sigma}(S) = R_\rho(S) \cup R_\sigma(S)
\qquad\qquad
R_{\rho\sigma}(S) = R_\sigma(R_\rho(S))
$$

$$
R_{\rho^{\ast}}(S) = \bigcup_{n \ge 0} R_\rho^{n}(S)
$$

The first four equations are a recursion on $\rho$. The last is a least fixed
point: $R_{\rho^{\ast}}(S)$ is the least set that contains $S$ and is closed
under one more pass through $\rho$. It is thus the set of nodes reachable from
$S$ in the graph whose edges join each node $q$ to the members of
$R_\rho(\lbrace q \rbrace)$, and `run` computes it with the deduction
[`Reach`](structures/closure.qvr.md#cycles-and-sharing) that also decides
which nodes of a structure are reachable from its roots. For each node $q$ of
the graph, `iterate` evaluates the body of the star from $q$ and adds one
`edge(q, r)` item for each endpoint $r$, adds one `root(q)` item for each node
of $S$, and reads $R_{\rho^{\ast}}(S)$ off the `reached` items of the closure.

The closure is finite, since its items are nodes and pairs of nodes, and so
the evaluation terminates on a cyclic graph, even if the body of a star admits
the empty path.

```qvr
define advance(g : G.Graph, k : String, todo : D.Set[Int]) : D.Set[Int] !{} =
    let sources <- D.set_to_list[Int](todo)
    let targets <- D.filter_map[Int, Int](step, sources)
    D.set_from_list[Int](D.ord_int, targets)
where
    define step(i : Int) : D.Option[Int] !{} =
        G.follow(g, i, k)

define run(g : G.Graph, path : Path, sources : D.Set[Int]) : D.Set[Int] !{} =
    case path
        Epsilon =>
            return sources
        Step(k) =>
            advance(g, k, sources)
        Either(a, b) =>
            let left <- run(g, a, sources)
            let right <- run(g, b, sources)
            D.set_union[Int](D.ord_int, left, right)
        Then(a, b) =>
            let middle <- run(g, a, sources)
            run(g, b, middle)
        Star(body) =>
            iterate(g, body, sources)

define iterate(g : G.Graph, body : Path, sources : D.Set[Int]) : D.Set[Int] !{} =
    let universe <- G.nodes(g)
    let ids <- D.set_to_list[Int](universe)
    let edges <- D.fold_left[Int, C.Reach.WeightedItems](passes, C.Reach.weighted_nil, ids)
    let starts <- D.set_to_list[Int](sources)
    let items <- D.fold_left[Int, C.Reach.WeightedItems](root_item, edges, starts)
    let closure <- C.Reach.closure(items)
    C.Reach.WeightedItems.fold[D.Set[Int]](nothing_reached, reached, closure)
where
    define passes(known : C.Reach.WeightedItems, q : Int) : C.Reach.WeightedItems !{} =
        let ends <- run(g, body, D.SetCons(q, D.SetNil))
        let targets <- D.set_to_list[Int](ends)
        edges_from(q, targets, known)

    define root_item(known : C.Reach.WeightedItems, q : Int) : C.Reach.WeightedItems !{} =
        return C.Reach.weighted_cons(C.Reach.root(q), true, known)

    define nothing_reached(nothing : Unit) : D.Set[Int] !{} =
        return D.SetNil

    define reached(cell : C.Reach.Item * Bool * D.Set[Int]) : D.Set[Int] !{} =
        let (item, weight, rest) = cell
        case item
            C.Reach.reached(q) if weight =>
                D.set_insert[Int](D.ord_int, q, rest)
            C.Reach.reached(_) =>
                return rest
            C.Reach.root(_) =>
                return rest
            C.Reach.edge(_, _) =>
                return rest
            C.Reach.walk(_, _) =>
                return rest

define edges_from(q : Int, targets : D.List[Int], known : C.Reach.WeightedItems) : C.Reach.WeightedItems !{} =
    D.fold_left[Int, C.Reach.WeightedItems](edge_item, known, targets)
where
    define edge_item(acc : C.Reach.WeightedItems, r : Int) : C.Reach.WeightedItems !{} =
        return C.Reach.weighted_cons(C.Reach.edge(q, r), true, acc)
```

## Testing an identity

A functional uncertainty equation relates the value of an uncertain path to
another value. On the existential reading of the equation, it suffices that
one of the paths matching $\mathtt{comp}^{\ast}\ \mathtt{obj}$ and one of
the paths matching the description of the topic lead to the same node. For
roots $q_a$ and $q_b$ and expressions $\rho$ and $\sigma$, the test is

$$
R_\rho(\lbrace q_a \rbrace) \cap R_\sigma(\lbrace q_b \rbrace) \ne \varnothing
$$

`endpoints` computes $R_\rho(\lbrace q_a \rbrace)$ for the root at a given
position and returns the empty set if there is no such root. `coincides`
decides the test, and so it returns `false` when either position is out of
range.

The module contains no tests of its own. The [examples with
cycles](examples/conformance.qvr.md) check `coincides` on two graphs, in each
of which infinitely many paths match the starred expression, and the second
of which needs two passes through the star. The host check
`checks/test_grammar_closures.py` compares `endpoints` with a direct
evaluation on seeded random graphs.

```qvr
#! Return the set of endpoints reachable along a matching path from the root at
#! the given position. The set is empty if the position is out of range.
export define endpoints(g : G.Graph, position : Int, path : Path) : D.Set[Int] !{} =
    let root <- G.at(g, position, D.Nil)
    case root
        D.None =>
            return D.SetNil
        D.Some(i) =>
            run(g, path, D.SetCons(i, D.SetNil))

#! Check whether the two path expressions have at least one endpoint in common.
export define coincides(g : G.Graph, a : Int, left : Path, b : Int, right : Path) : Bool !{} =
    let from_a <- endpoints(g, a, left)
    let from_b <- endpoints(g, b, right)
    let common <- D.set_intersection[Int](D.ord_int, from_a, from_b)
    case common
        D.SetNil =>
            return false
        _ =>
            return true
```

The test generalizes [`shared`](structures.qvr.md), which decides the same
question for two fixed paths: a fixed path is the concatenation of its steps,
and its set of endpoints has at most one member. [Graph
comparison](comparison.qvr.md) compares whole graphs, as opposed to the
values of particular paths.

## References

- Kaplan, R. M., & Maxwell, J. T., III. (1988). An algorithm for functional uncertainty. *Proceedings of the 12th International Conference on Computational Linguistics*, 1, 297–302. [doi:10.3115/991635.991695](https://doi.org/10.3115/991635.991695)

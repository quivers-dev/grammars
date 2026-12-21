---
title: "Which attributes can a sign have?"
description: "Declares which attributes each sort bears and with what value sorts, and checks feature structures against the declarations."
---

A feature structure that assigns a tense to a noun, or a case to a number
value, is a well-formed graph but not a plausible description of any
expression. Grammars in the tradition of [head-driven phrase structure
grammar](https://en.wikipedia.org/wiki/Head-driven_phrase_structure_grammar)
rule such graphs out by declaring, for each sort, which attributes it bears
and what sort of value each takes. Suppose, for instance, that (i) the value
of `agr` on a sign must be of sort *number* and (ii) *word* is a subtype of
*sign*. It follows that any value specified for `agr` on a word must be of
sort *number*.

This module provides a representation of such declarations and a check that a
[feature structure](structures.qvr.md) conforms to them, under either of two
policies on whether a declared attribute must be present.

## Appropriateness declarations

Following [Carpenter (1992)](https://doi.org/10.1017/CBO9780511530098), I
call the declarations an *appropriateness specification*. Here it is a finite
list of triples $(\sigma, k, \tau)$, each of which states that the attribute
$k$ is introduced at the sort $\sigma$ with values of sort $\tau$. A
declaration applies to a node of sort $s$ just in case $s \le \sigma$ in the
[subtype order](sorts.qvr.md), so that subtypes inherit the attributes of
their supertypes.

$$
\mathrm{Approp}(s) = \lbrace (k, \tau) : (\sigma, k, \tau) \text{ is declared and } s \le \sigma \rbrace
$$

The list is taken as written. The module places no condition on it, and in
particular it allows the same attribute to be declared at several unrelated
sorts and with several value sorts.

The block below declares `Fields`, which represents the list of declarations,
and `Typing`, whose two constructors are the policies defined
[below](#checking-a-solution).

```qvr
import grammar.structures as G
import grammar.sorts as S
import std.data as D

export family Fields : Type deriving (Eq, Show)
    constructor End : Fields
    constructor Field : S.Sort * String * S.Sort * Fields -> Fields

export family Typing : Type deriving (Eq, Show)
    constructor Partial : Typing
    constructor Total : Typing
```

## Inherited restrictions

Since a sort may have several supertypes, a value for the same attribute may
need to satisfy several declarations. The declared value sorts are not
combined into one. The value is instead checked against each applicable
declaration in turn. For a node $q$ of sort $s$ and each $(k, \tau) \in
\mathrm{Approp}(s)$, the requirement is

$$
\theta(\delta(q, k)) \le \tau \quad \text{if } \delta(q, k) \text{ is defined}
$$

and what happens when $\delta(q, k)$ is undefined depends on the policy.

The private `requirements` runs through the declarations for one node, and
`licenses` checks one of them. A value whose sort is left unspecified has the
sort $\top$, and so it satisfies a declaration only if the declared value
sort is itself $\top$: the check does not infer the sort of a value from the
declaration.

```qvr
define requirements(h : S.Hierarchy, g : G.Graph, i : Int, source : S.Sort, typing : Typing, fields : Fields) : Bool !{} =
    case fields
        End =>
            return true
        Field(owner, k, expected, rest) =>
            let applies <- S.subtype(h, source, owner)
            if applies then
                let edge <- G.follow(g, i, k)
                let ok <- licenses(h, g, edge, expected, typing)
                if ok then
                    requirements(h, g, i, source, typing, rest)
                else
                    return false
            else
                requirements(h, g, i, source, typing, rest)

define licenses(h : S.Hierarchy, g : G.Graph, edge : D.Option[Int], expected : S.Sort, typing : Typing) : Bool !{} =
    case edge
        D.None =>
            Typing.eq(typing, Partial)
        D.Some(j) =>
            let actual <- G.label(g, j)
            S.subtype(h, actual, expected)
```

## Unlicensed attributes

Satisfying the constraints on `agr` leaves open whether the other attributes
at a node are licensed. The converse requirement is that every arc out of a
node be introduced by some declaration that applies to it.

$$
\delta(q, k) \text{ is defined} \implies (k, \tau) \in \mathrm{Approp}(\theta(q)) \text{ for some } \tau
$$

The private `permitted` checks each arc out of a node of the [feature
structure](structures.qvr.md) against the declarations for the sort of that
node and its supertypes in [the hierarchy](sorts.qvr.md). A node whose sort
is left unspecified has the sort $\top$, and so it may bear only attributes
that are declared at $\top$.

```qvr
define introduced(h : S.Hierarchy, source : S.Sort, key : String, fields : Fields) : Bool !{} =
    case fields
        End =>
            return false
        Field(owner, k, _, rest) =>
            let applies <- S.subtype(h, source, owner)
            if k == key && applies then
                return true
            else
                introduced(h, source, key, rest)

define permitted(h : S.Hierarchy, source : S.Sort, arcs : D.List[String * Int], fields : Fields) : Bool !{} =
    case arcs
        D.Nil =>
            return true
        D.Cons((k, _), rest) =>
            let ok <- introduced(h, source, k, fields)
            if ok then
                permitted(h, source, rest, fields)
            else
                return false
```

## Checking a solution

A solved graph is *well-typed* if every node satisfies both requirements
above, and it is *totally well-typed* if, in addition, every declared
attribute is present.

$$
(k, \tau) \in \mathrm{Approp}(\theta(q)) \implies \delta(q, k) \text{ is defined}
$$

The policy `Partial` checks the first property and `Total` the second. The
two agree on which values `agr` can take and on which other attributes a word
can bear. They differ only on whether a word that leaves `agr` unspecified is
acceptable.

Identifying two nodes may refine the sort of one of them, which in turn
changes the attributes required at that node. `well_typed` thus
[solves](structures.qvr.md) the description before it checks
appropriateness, and it checks every node of the solution. In a total
description, for instance, even a node that was initially a leaf must have an
`agr` arc if its sort after solving requires one. The operation returns
`false` if that arc is missing, and also if the description has no solution.

```qvr
#! Check the attributes at each node against the declarations it inherits. Every
#! arc must be licensed by a declaration.
export define well_typed(h : S.Hierarchy, cycles : G.Cycles, fields : Fields, typing : Typing, description : G.Graph) : Bool !{} =
    let solved <- G.solve(h, cycles, description)
    case solved
        D.None =>
            return false
        D.Some(g) =>
            let ids <- G.nodes(g)
            validate(g, ids)
where
    define validate(graph : G.Graph, todo : D.Set[Int]) : Bool !{} =
        case todo
            D.SetNil =>
                return true
            D.SetCons(i, rest) =>
                let source <- G.label(graph, i)
                let arcs <- G.outgoing(graph, i)
                let known <- permitted(h, source, arcs, fields)
                let ok <- requirements(h, graph, i, source, typing, fields)
                if known && ok then
                    validate(graph, rest)
                else
                    return false
```

`well_typed` decides whether a given graph conforms to the declarations. It
does not extend a graph that falls short of total well-typedness by adding
the missing arcs. A grammar that needs such an extension can unify each node
with a description of the attributes its sort requires, using
[`unify_path`](structures.qvr.md).

The [structure sharing examples](examples/conformance.qvr.md) test
inheritance from *sign* to *word* under both policies, with one declaration
and five graphs. The module contains no tests of its own.

## References

- Carpenter, B. (1992). *The logic of typed feature structures*. Cambridge University Press. [doi:10.1017/CBO9780511530098](https://doi.org/10.1017/CBO9780511530098)

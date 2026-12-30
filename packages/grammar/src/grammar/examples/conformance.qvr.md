---
title: "Properties of feature structures"
description: "Tests eight properties of feature structures, from sharing across the roots of a rule to inherited appropriateness and unbounded paths."
---

Two daughters may agree without sharing a head. In *the dog barks*, the
subject and the predicate have the same value for agreement, but the head of
the sentence is the head of the predicate alone. Stating a rule of this kind
requires distinguishing two paths that have the same value from two paths
that have values of the same sort.

The sections below test eight properties of [feature
structures](../structures.qvr.md), beginning with this distinction, each on
the smallest graph that exhibits it: (i) sharing across the roots of a rule;
(ii) the difference between sharing and cycles; (iii) functionality below an
identification; (iv) subsumption and generalization under control; (v)
subsumption between cyclic graphs; (vi) inherited appropriateness; (vii)
unbounded paths, on two cyclic graphs; and (viii) meets of more than two sorts. Each test supports
a claim about the graphs it names and not about the operations in general.

## A rule with three roots

Consider a variant of the analysis in [Wintner and Francez (1995, Appendix
A)](https://aclanthology.org/1995.iwpt-1.33/). A [multirooted feature
structure](../structures.qvr.md) with roots $q_0$, $q_1$, and $q_2$
represents a rule with two daughters and a mother, and it imposes two path
equations.

$$
q_2 \cdot \mathtt{head} \doteq q_1 \cdot \mathtt{head}
\qquad\qquad
q_0 \cdot \mathtt{head}\ \mathtt{agr} \doteq q_1 \cdot \mathtt{head}\ \mathtt{agr}
$$

The first identifies the mother's head with the head of the second daughter.
The second identifies only the values of `agr` on the two daughters' heads,
leaving the heads themselves distinct.

The block below builds the rule as `rule_graph` and defines `inflected`,
which builds a lexical entry: a single-rooted graph that specifies a number
at the end of the path `head agr number`.

```qvr
import grammar.structures as G
import grammar.structures.closure as R
import grammar.sorts as S
import grammar.paths as P
import grammar.appropriateness as A
import grammar.comparison as B
import std.data as D

# Roots 0 and 1 correspond to the daughters and root 2 to their mother. Both
# paths through head and agr end at node 5.
define rule_graph() : G.Graph !{} =
    let roots = D.Cons(0, D.Cons(1, D.Cons(2, D.Nil)))
    let agreement = D.Cons(G.Arc(3, "agr", 5), D.Cons(G.Arc(4, "agr", 5), D.Nil))
    let heads = D.Cons(G.Arc(0, "head", 3), D.Cons(G.Arc(1, "head", 4), D.Cons(G.Arc(2, "head", 4), agreement)))
    return G.Roots(roots, heads)

define inflected(number : String) : G.Graph !{} =
    let num = D.Cons(G.Arc(1, "number", 2), D.Cons(G.Typed(2, S.Symbol(number)), D.Nil))
    return G.Roots(D.Cons(4, D.Nil), D.Cons(G.Arc(4, "head", 0), D.Cons(G.Arc(0, "agr", 1), num)))
```

## Unifying one daughter at a time

The identification of the two agreement values predicts that a specification
of one daughter constrains the other. Suppose that the subject is specified as singular by
[unifying](../structures.qvr.md) its entry with the root at position $0$.
Unifying the predicate with the root at position $1$ should then succeed just
in case the predicate is compatible with singular number, since the number
values of the two entries are identified by way of the shared `agr` node. If
it succeeds, following `head agr number` from the subject and from the mother
should lead to the same node.

This is the prediction for *the dog barks*, and the failure of the second
unification is the prediction for *the dog bark*. The test checks one
instance of each under the empty hierarchy and the `Acyclic` policy.

```qvr
define agree(first : String, second : String) : Bool !{} =
    let rule <- rule_graph()
    let subject <- inflected(first)
    let predicate <- inflected(second)
    let partial <- G.unify_at(S.Flat, G.Acyclic, rule, 0, subject)
    case partial
        D.Some(active) =>
            let done <- G.unify_at(S.Flat, G.Acyclic, active, 1, predicate)
            case done
                D.Some(g) =>
                    let path = D.Cons("head", D.Cons("agr", D.Cons("number", D.Nil)))
                    G.shared(g, 0, path, 2, path)
                D.None =>
                    return false
        D.None =>
            return false

test "path sharing across daughters and mother" =
    expect agree("sg", "sg")
    expect not agree("sg", "pl")
```

The second test covers unification at a path, unification of single-rooted
graphs, and projection. Unifying a singular description at the path `head agr`
of the first daughter gives both daughters and the mother the same node at
`head agr number`, with the value `sg`. Unification is undefined at a path
that the root lacks, at a position outside the roots, and with a description
that has several roots. `unify` joins two single-rooted graphs whose values
are compatible and is undefined when they clash, and `project` keeps the two
nodes reachable from the `agr` node of an entry and is undefined at a node
that the graph lacks.

```qvr
define singular() : G.Graph !{} =
    G.rooted(D.Cons(G.Arc(0, "number", 1), D.Cons(G.Typed(1, S.Symbol("sg")), D.Nil)))

define refined_at_path() : Bool !{} =
    let rule <- rule_graph()
    let agr = D.Cons("head", D.Cons("agr", D.Nil))
    let number = D.Cons("head", D.Cons("agr", D.Cons("number", D.Nil)))
    let result <- G.unify_path(S.Flat, G.Acyclic, rule, 0, agr, singular())
    case result
        D.Some(g) =>
            let shared <- G.shared(g, 0, number, 1, number)
            let mother <- G.shared(g, 2, number, 1, number)
            let value <- G.at(g, 1, number)
            case value
                D.Some(i) =>
                    let sort <- G.label(g, i)
                    let singular_value <- S.Sort.eq(sort, S.Symbol("sg"))
                    return shared && mother && singular_value
                D.None =>
                    return false
        D.None =>
            return false

define undefined_cases() : Bool !{} =
    let rule <- rule_graph()
    let missing <- G.unify_path(S.Flat, G.Acyclic, rule, 0, D.Cons("head", D.Cons("tense", D.Nil)), singular())
    let beyond <- G.unify_path(S.Flat, G.Acyclic, rule, 3, D.Nil, singular())
    let negative <- G.unify_at(S.Flat, G.Acyclic, rule, -1, singular())
    let two_roots <- G.unify_at(S.Flat, G.Acyclic, singular(), 0, rule)
    let a <- D.is_some[G.Graph](missing)
    let b <- D.is_some[G.Graph](beyond)
    let c <- D.is_some[G.Graph](negative)
    let d <- D.is_some[G.Graph](two_roots)
    return not a && not b && not c && not d

define single_rooted() : Bool !{} =
    let left <- G.rooted(D.Cons(G.Arc(0, "n", 1), D.Cons(G.Typed(1, S.Symbol("sg")), D.Nil)))
    let right <- G.rooted(D.Cons(G.Arc(0, "p", 1), D.Cons(G.Typed(1, S.Symbol("3")), D.Nil)))
    let clash <- G.rooted(D.Cons(G.Arc(0, "n", 1), D.Cons(G.Typed(1, S.Symbol("pl")), D.Nil)))
    let both <- G.unify(S.Flat, G.Acyclic, left, right)
    let conflict <- G.unify(S.Flat, G.Acyclic, left, clash)
    let multirooted <- G.unify(S.Flat, G.Acyclic, rule_graph(), left)
    case both
        D.Some(g) =>
            let n <- G.at(g, 0, D.Cons("n", D.Nil))
            let p <- G.at(g, 0, D.Cons("p", D.Nil))
            let has_n <- D.is_some[Int](n)
            let has_p <- D.is_some[Int](p)
            let c <- D.is_some[G.Graph](conflict)
            let m <- D.is_some[G.Graph](multirooted)
            return has_n && has_p && not c && not m
        D.None =>
            return false

define projected() : Bool !{} =
    let entry <- G.solve(S.Flat, G.Acyclic, inflected("sg"))
    case entry
        D.Some(g) =>
            let agr <- G.at(g, 0, D.Cons("head", D.Cons("agr", D.Nil)))
            case agr
                D.Some(i) =>
                    let part <- G.project(g, i)
                    case part
                        D.Some(p) =>
                            let kept <- G.nodes(p)
                            let size <- D.set_size[Int](kept)
                            let value <- G.at(p, 0, D.Cons("number", D.Nil))
                            let head <- G.at(p, 0, D.Cons("head", D.Nil))
                            case value
                                D.Some(j) =>
                                    let sort <- G.label(p, j)
                                    let same <- S.Sort.eq(sort, S.Symbol("sg"))
                                    let no_head <- D.is_some[Int](head)
                                    return size == 2 && same && not no_head
                                D.None =>
                                    return false
                        D.None =>
                            return false
                D.None =>
                    return false
        D.None =>
            return false

define projected_missing() : Bool !{} =
    let entry <- G.solve(S.Flat, G.Acyclic, inflected("sg"))
    case entry
        D.Some(g) =>
            let part <- G.project(g, 99)
            let found <- D.is_some[G.Graph](part)
            return not found
        D.None =>
            return false

test "unification at a path, on single roots, and projection" =
    expect refined_at_path()
    expect undefined_cases()
    expect single_rooted()
    expect projected()
    expect projected_missing()
```

## Identifications and cycles

A path that leads back to the node at which it started induces a cycle. Two
paths that end at the same node need not induce one. The two [policies on
cycles](../structures.qvr.md) can thus be distinguished by equating a node
with the value of its own `next` attribute: `Rational` accepts the resulting
graph and `Acyclic` rejects it, while `Acyclic` still accepts a graph in
which two attributes of one node share a value. The first three expectations
below check these three cases.

Both policies also require every node to be reachable from a root, node
identifiers to be nonnegative, and atomic symbols to be leaves. The last
three expectations test these requirements in turn, each under one of the two
policies.

```qvr
define feasible(policy : G.Cycles, facts : D.List[G.Fact]) : Bool !{} =
    let input <- G.rooted(facts)
    let result <- G.solve(S.Flat, policy, input)
    D.is_some[G.Graph](result)

test "a cycle is distinct from structure sharing" =
    expect feasible(G.Rational, D.Cons(G.Arc(0, "next", 1), D.Cons(G.Same(1, 0), D.Nil)))
    expect not feasible(G.Acyclic, D.Cons(G.Arc(0, "next", 1), D.Cons(G.Same(1, 0), D.Nil)))
    expect feasible(G.Acyclic, D.Cons(G.Arc(0, "i", 1), D.Cons(G.Arc(0, "j", 1), D.Nil)))
    expect not feasible(G.Acyclic, D.Cons(G.Typed(1, S.Kind("unreachable")), D.Nil))
    expect not feasible(G.Acyclic, D.Cons(G.Same(5, 6), D.Nil))
    expect not feasible(G.Rational, D.Cons(G.Same(5, 6), D.Nil))
    expect not feasible(G.Acyclic, D.Cons(G.Same(0, -1), D.Nil))
    expect not feasible(G.Rational, D.Cons(G.Typed(0, S.Symbol("x")), D.Cons(G.Arc(0, "a", 1), D.Nil)))
```

Only a cycle that a root reaches is a cycle of the structure. `reachable`
reads the cycles off the walks that start at a reachable node, so a cycle
between two nodes that no root reaches leaves `Acyclic` satisfied, while the
same cycle placed below the root is rejected. `solve` never meets the first
graph, since it requires every node to be reachable, so the test calls
`reachable` directly and lists the nodes it returns.

```qvr
define reached(policy : G.Cycles, facts : D.List[G.Fact]) : D.Option[D.List[Int]] !{} =
    let found <- R.reachable(G.Roots(D.Cons(0, D.Nil), facts), policy, D.Cons(0, D.Nil))
    case found
        D.None =>
            return D.None
        D.Some(nodes) =>
            let listed <- D.set_to_list[Int](nodes)
            return D.Some(listed)

test "a cycle that no root reaches is not a cycle of the structure" =
    expect reached(G.Acyclic, D.Cons(G.Arc(0, "a", 1), D.Cons(G.Arc(2, "b", 3), D.Cons(G.Arc(3, "c", 2), D.Nil)))) == D.Some(D.Cons(0, D.Cons(1, D.Nil)))
    expect reached(G.Rational, D.Cons(G.Arc(0, "a", 1), D.Cons(G.Arc(2, "b", 3), D.Cons(G.Arc(3, "c", 2), D.Nil)))) == D.Some(D.Cons(0, D.Cons(1, D.Nil)))
    expect reached(G.Acyclic, D.Cons(G.Arc(0, "a", 1), D.Cons(G.Arc(1, "b", 2), D.Cons(G.Arc(2, "c", 1), D.Nil)))) == D.None
    expect reached(G.Rational, D.Cons(G.Arc(0, "a", 1), D.Cons(G.Arc(1, "b", 2), D.Cons(G.Arc(2, "c", 1), D.Nil)))) == D.Some(D.Cons(0, D.Cons(1, D.Cons(2, D.Nil))))
```

## Functionality below the point of identification

Since `p` is a function, the two `p` arcs out of node $0$ force nodes $1$ and
$2$ to be identified. The same reasoning applied to `v` in turn forces a
singular value to be identified with a plural one, and no sort is below both
symbols.

$$
\frac{0 \approx 0 \qquad \delta(0, \mathtt{p}) = 1 \qquad \delta(0, \mathtt{p}) = 2}{1 \approx 2}
\qquad\qquad
\frac{1 \approx 2 \qquad \delta(1, \mathtt{v}) = 3 \qquad \delta(2, \mathtt{v}) = 4}{3 \approx 4}
$$

A procedure that stopped after identifying the parents would thus
incorrectly accept this description. The test below checks that the solver
rejects it, which requires a second round of the closure, though it does not
show that longer chains of identifications are followed to a fixed point.

```qvr
test "unique values are enforced after equating parents" =
    expect not feasible(G.Acyclic, D.Cons(G.Arc(0, "p", 1), D.Cons(G.Arc(0, "p", 2), D.Cons(G.Arc(1, "v", 3), D.Cons(G.Arc(2, "v", 4), D.Cons(G.Typed(3, S.Symbol("sg")), D.Cons(G.Typed(4, S.Symbol("pl")), D.Nil)))))))
    expect not feasible(G.Acyclic, D.Cons(G.Arc(0, "p", 1), D.Cons(G.Arc(0, "p", 2), D.Cons(G.Arc(1, "q", 3), D.Cons(G.Arc(2, "q", 4), D.Cons(G.Arc(3, "v", 5), D.Cons(G.Arc(4, "v", 6), D.Cons(G.Typed(5, S.Symbol("sg")), D.Cons(G.Typed(6, S.Symbol("pl")), D.Nil)))))))))
    expect feasible(G.Acyclic, D.Cons(G.Arc(0, "p", 1), D.Cons(G.Arc(0, "p", 2), D.Cons(G.Arc(1, "q", 3), D.Cons(G.Arc(2, "q", 4), D.Cons(G.Arc(3, "v", 5), D.Cons(G.Arc(4, "v", 6), D.Cons(G.Typed(5, S.Symbol("sg")), D.Cons(G.Typed(6, S.Symbol("sg")), D.Nil)))))))))
```

## Control and shared paths

In the analysis in [Yasukawa (1984, Fig.
6)](https://doi.org/10.3115/980491.980565), the matrix object also serves as
the subject of the embedded predicate, as in *Jo persuaded Bo to leave*. The
graph `coindexed(i, j)` defined below has an `obj` arc to node $i$ and an
`xcomp subj` path to node $j$, so that the two paths converge just in case
$i = j$.

The node identifiers can vary independently of whether the two paths
converge, and so the test uses [subsumption and
generalization](../comparison.qvr.md) to compare what the paths require. A
graph that keeps the paths apart subsumes one that identifies them, and not
conversely. And if only one description requires that the two paths
converge, generalizing the descriptions should lose this requirement,
whichever of the two comes first. The five expectations check these four
claims and the case in which both descriptions identify the paths.

```qvr
define coindexed(i : Int, j : Int) : G.Graph !{} =
    G.rooted(D.Cons(G.Arc(0, "obj", i), D.Cons(G.Arc(0, "xcomp", 1), D.Cons(G.Arc(1, "subj", j), D.Nil))))

define retained(a : G.Graph, b : G.Graph) : Bool !{} =
    let common <- B.generalize(S.Flat, G.Acyclic, a, b)
    case common
        D.Some(g) =>
            G.shared(g, 0, D.Cons("obj", D.Nil), 0, D.Cons("xcomp", D.Cons("subj", D.Nil)))
        D.None =>
            return false

test "a shared object also serves as the embedded subject" =
    expect B.subsumes(S.Flat, G.Acyclic, coindexed(2, 3), coindexed(5, 5))
    expect not B.subsumes(S.Flat, G.Acyclic, coindexed(2, 2), coindexed(5, 6))
    expect retained(coindexed(2, 2), coindexed(5, 5))
    expect not retained(coindexed(2, 2), coindexed(5, 6))
    expect not retained(coindexed(2, 3), coindexed(5, 5))
```

## A cycle at the root

The first graph in the test below requires that following `f` from the root
lead back to the root. A graph in which `f` leads to a second node that bears
this relation to itself also contains a cycle. But the root of the first
graph cannot be mapped to the root of the second while preserving the `f`
arc: the morphism $h$ would need to satisfy both $h(0) = 0$, since roots map
to roots, and $h(0) = h(\delta(0, \mathtt{f})) = \delta'(0, \mathtt{f}) = 1$.
Subsumption thus fails from the first graph to the second, though the first
graph subsumes itself.

```qvr
test "a finite map witnesses subsumption on cyclic graphs" =
    expect B.subsumes(S.Flat, G.Rational, G.rooted(D.Cons(G.Arc(0, "f", 0), D.Nil)), G.rooted(D.Cons(G.Arc(0, "f", 0), D.Nil)))
    expect not B.subsumes(S.Flat, G.Rational, G.rooted(D.Cons(G.Arc(0, "f", 0), D.Nil)), G.rooted(D.Cons(G.Arc(0, "f", 1), D.Cons(G.Arc(1, "f", 1), D.Nil))))
```

## Checking inherited constraints at a leaf

A word that leaves `agr` unspecified satisfies the requirement it inherits
from *sign* under the [partial policy](../appropriateness.qvr.md), while the
total policy requires a value. The two policies agree on which
values `agr` can take and which other attributes a word can bear: a value of
the sort *case*, which is not a subtype of *number*, is rejected, as is an
attribute that no declaration introduces. The test checks the last two cases
under the partial policy only.

```qvr
define agreement(typing : A.Typing, arcs : D.List[G.Fact]) : Bool !{} =
    let h = S.Below("word", "sign", S.Below("singular", "number", S.Flat))
    let schema = A.Field(S.Kind("sign"), "agr", S.Kind("number"), A.End)
    let g <- G.rooted(D.Cons(G.Typed(0, S.Kind("word")), arcs))
    A.well_typed(h, G.Acyclic, schema, typing, g)

test "appropriateness is inherited and covers terminal nodes" =
    expect agreement(A.Partial, D.Nil)
    expect not agreement(A.Total, D.Nil)
    expect agreement(A.Total, D.Cons(G.Arc(0, "agr", 1), D.Cons(G.Typed(1, S.Kind("singular")), D.Nil)))
    expect not agreement(A.Partial, D.Cons(G.Arc(0, "agr", 1), D.Cons(G.Typed(1, S.Kind("case")), D.Nil)))
    expect not agreement(A.Partial, D.Cons(G.Arc(0, "unknown", 1), D.Nil))
    expect not agreement(A.Partial, D.Cons(G.Arc(0, "agr", 1), D.Nil))
    expect not agreement(A.Total, D.Cons(G.Arc(0, "agr", 1), D.Nil))
    expect not agreement(A.Total, D.Cons(G.Arc(0, "agr", 1), D.Cons(G.Typed(1, S.Kind("singular")), D.Cons(G.Arc(0, "unknown", 2), D.Nil))))
```

The second test adds a declaration for *word* that requires the value of
`agr` to be *singular*. A word whose `agr` has the sort *singular* satisfies
both declarations. A word whose `agr` has the sort *number* satisfies only
the declaration it inherits from *sign*, and it is rejected.

```qvr
define doubly_required(value : S.Sort) : Bool !{} =
    let h = S.Below("word", "sign", S.Below("singular", "number", S.Flat))
    let schema = A.Field(S.Kind("sign"), "agr", S.Kind("number"), A.Field(S.Kind("word"), "agr", S.Kind("singular"), A.End))
    let g <- G.rooted(D.Cons(G.Typed(0, S.Kind("word")), D.Cons(G.Arc(0, "agr", 1), D.Cons(G.Typed(1, value), D.Nil))))
    A.well_typed(h, G.Acyclic, schema, A.Partial, g)

test "a node must satisfy every declaration it inherits for one attribute" =
    expect doubly_required(S.Kind("singular"))
    expect not doubly_required(S.Kind("number"))
```

## Following arbitrarily many complements

In *the song, Bo thinks Jo sang*, the topic is the object of an embedded
complement. The helper `topic` below models the embedding with a graph in
which following `comp` twice leads back to the root. The object reached after
any odd number of `comp` steps is thus the same object, which is also the
value of the `topic` attribute. The [path expression](../paths.qvr.md)
$\mathtt{comp}^{\ast}\ \mathtt{obj}$ matches infinitely many paths in this
graph, and the first expectation checks that one of them shares its endpoint
with that attribute.

Allowing the empty path as an alternative to `comp` at each step, as in
$(\varepsilon + \mathtt{comp})^{\ast}\ \mathtt{obj}$, should preserve this
identity, even though the body of the star can then be traversed without
making progress, and the last expectation checks that it does. The two
negative expectations show that the star is needed, since the root itself
has no `obj`, and that the final step is checked, since no node has a
`subj`.

```qvr
define topic(path : P.Path) : Bool !{} =
    let links = D.Cons(G.Arc(0, "comp", 1), D.Cons(G.Arc(1, "comp", 0), D.Nil))
    let graph <- G.rooted(D.Cons(G.Arc(0, "topic", 2), D.Cons(G.Arc(1, "obj", 2), links)))
    P.coincides(graph, 0, P.Step("topic"), 0, path)

test "unbounded functional paths over a cyclic graph" =
    expect topic(P.Then(P.Star(P.Step("comp")), P.Step("obj")))
    expect not topic(P.Step("obj"))
    expect not topic(P.Then(P.Star(P.Step("comp")), P.Step("subj")))
    expect topic(P.Then(P.Star(P.Either(P.Epsilon, P.Step("comp"))), P.Step("obj")))
```

In the graph above, one pass through the body of the star already reaches the
node that bears `obj`. In the graph `deeper` below, `comp` leads around a
cycle of three nodes and only the third bears `obj`, so the star must be
iterated twice before the final step applies. The second and third
expectations show that one `comp` step does not reach the object and that two
fixed steps do.

```qvr
define deeper(path : P.Path) : Bool !{} =
    let links = D.Cons(G.Arc(0, "comp", 1), D.Cons(G.Arc(1, "comp", 2), D.Cons(G.Arc(2, "comp", 0), D.Nil)))
    let graph <- G.rooted(D.Cons(G.Arc(0, "topic", 3), D.Cons(G.Arc(2, "obj", 3), links)))
    P.coincides(graph, 0, P.Step("topic"), 0, path)

test "a star iterated twice around a longer cycle" =
    expect deeper(P.Then(P.Star(P.Step("comp")), P.Step("obj")))
    expect not deeper(P.Then(P.Step("comp"), P.Step("obj")))
    expect deeper(P.Then(P.Then(P.Step("comp"), P.Step("comp")), P.Step("obj")))
    expect not deeper(P.Then(P.Star(P.Step("comp")), P.Step("subj")))
```

## Combining all the restrictions on a node

A node of both sort $a$ and sort $b$ could be of sort $c$ or sort $d$,
neither of which is a subtype of the other. If the node is further required
to be of sort $c$, the description has a unique solution, since
$\bigwedge \lbrace a, b, c \rbrace = c$ in the [sort
hierarchy](../sorts.qvr.md). The solver should return this solution whether
the last requirement is imposed before or after the other two, and the test
below checks both orders.

```qvr
test "a third sort can resolve an ambiguous pair in either order" =
    let h = S.Below("c", "a", S.Below("c", "b", S.Below("d", "a", S.Below("d", "b", S.Flat))))
    let a = G.Typed(0, S.Kind("a"))
    let b = G.Typed(0, S.Kind("b"))
    let c = G.Typed(0, S.Kind("c"))
    let x = G.rooted(D.Cons(a, D.Cons(b, D.Cons(c, D.Nil))))
    let y = G.rooted(D.Cons(c, D.Cons(b, D.Cons(a, D.Nil))))
    let z = G.rooted(D.Cons(c, D.Nil))
    expect G.solve(h, G.Acyclic, x) == D.Some(z)
    expect G.solve(h, G.Acyclic, y) == D.Some(z)
```

The [agreement example](attributes.qvr.md) tests the corresponding
properties of descriptions without shared values.

## References

- Wintner, S., & Francez, N. (1995). Parsing with typed feature structures. *Proceedings of the Fourth International Workshop on Parsing Technologies*, 273–287. [aclanthology.org/1995.iwpt-1.33](https://aclanthology.org/1995.iwpt-1.33/)
- Yasukawa, H. (1984). LFG system in Prolog. *Proceedings of the 10th International Conference on Computational Linguistics and 22nd Annual Meeting of the Association for Computational Linguistics*, 358–361. [doi:10.3115/980491.980565](https://doi.org/10.3115/980491.980565)

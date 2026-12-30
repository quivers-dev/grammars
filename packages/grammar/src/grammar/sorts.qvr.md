---
title: "Sort hierarchies"
description: "Represents sort hierarchies with multiple inheritance, with subtype tests, an acyclicity check, and the meet and join of sorts."
---

An English gerund such as *Jo's singing the song* suggests that a sign can be both nominal and verbal, since the phrase has the external distribution of a noun phrase and the internal structure of a verb phrase. Whether a particular grammar allows this depends on which sorts, if any, that
grammar allows to be subtypes of both *nominal* and *verbal*.

This module represents a sort hierarchy as a list of declared subtype
relations and provides three operations on it: (i) the subtype test; (ii) a
check that the declarations are acyclic; and (iii) the meet and join of
sorts, which [feature structures](structures.qvr.md) use to combine the sort
requirements on a node and which [graph comparison](comparison.qvr.md) uses
to generalize them.

## Sorts and declarations

There are three kinds of sort. `AnySort` is the sort of every value, written
$\top$ below. `Kind(a)` is a structured sort named $a$, and `Symbol(a)` is an
atomic value named $a$. A structured sort is distinct from an atomic symbol
that happens to have the same name: `Kind("sg")` and `Symbol("sg")` are
different sorts, and only the former can have subtypes or attributes.

A `Hierarchy` is a finite list of declarations `Below(a, b)`, each of which
states that the kind $a$ is an immediate subtype of the kind $b$. A sort can
be declared below several sorts, and so the hierarchy permits [multiple
inheritance](https://en.wikipedia.org/wiki/Multiple_inheritance). The block
below declares both types.

```qvr
import std.data as D
import std.semiring

export family Sort : Type deriving (Eq, Show)
    constructor AnySort : Sort
    constructor Kind : String -> Sort
    constructor Symbol : String -> Sort

export family Hierarchy : Type deriving (Eq, Show, Fold)
    constructor Flat : Hierarchy
    constructor Below : String, String, Hierarchy -> Hierarchy
```

## The subtype order

Let $E$ be the set of declared pairs $(a, b)$ and $E^{\ast}$ its
reflexive-transitive closure on names. The subtype relation $\le$ is the
least relation on sorts that satisfies the following three clauses.

$$
x \le \top
\qquad\qquad
x \le x
\qquad\qquad
\mathtt{Kind}(a) \le \mathtt{Kind}(b) \text{ if } (a, b) \in E^{\ast}
$$

A symbol is thus a subtype only of itself and of $\top$, and a kind that no
declaration mentions is comparable only with itself and $\top$.

`Subtypes` states the closure $E^{\ast}$ as a Boolean deduction. Its input
items `below(a, b)` are the declared pairs, and its derived items `above(a, b)`
are the pairs that a chain of one or more declarations connects. `order` takes
the closure of a hierarchy's declarations, which is finite and terminates on a
cyclic hierarchy, and `subtype` decides the relation for two kinds by asking
whether `above(a, b)` is among the derived items.

```qvr
object Point : FinSet 1

#! `above(a, b)` holds when a chain of one or more declarations leads up from
#! `a` to `b`.
export deduction Subtypes[W = std.semiring.Boolean] : Point -> Point
    constructor below : String, String -> Item
    constructor above : String, String -> Item
    rule declared : below(A, B) |- above(A, B)
    rule chain : above(A, B), below(B, C) |- above(A, C)

#! List the items derived from the declarations of `h`.
export define order(h : Hierarchy) : Subtypes.WeightedItems !{} =
    let facts <- Hierarchy.fold[Subtypes.WeightedItems](none, declare, h)
    Subtypes.closure(facts)
where
    define none(nothing : Unit) : Subtypes.WeightedItems !{} =
        return Subtypes.weighted_nil

    define declare(fields : String * String * Subtypes.WeightedItems) : Subtypes.WeightedItems !{} =
        let (child, parent, rest) = fields
        return Subtypes.weighted_cons(Subtypes.below(child, parent), true, rest)

define derived(closure : Subtypes.WeightedItems, goal : Subtypes.Item) : Bool !{} =
    Subtypes.WeightedItems.fold[Bool](none, hit, closure)
where
    define none(nothing : Unit) : Bool !{} =
        return false

    define hit(cell : Subtypes.Item * Bool * Bool) : Bool !{} =
        let (item, weight, rest) = cell
        return rest || (weight && item == goal)

define precedes(closure : Subtypes.WeightedItems, x : Sort, y : Sort) : Bool !{} =
    case (x, y)
        (_, AnySort) =>
            return true
        (Kind(a), Kind(b)) =>
            if a == b then
                return true
            else
                derived(closure, Subtypes.above(a, b))
        _ =>
            let same <- Sort.eq(x, y)
            return same

#! Check whether `x` is a subtype of `y`.
#! example "the subtype order":
#!     expect subtype(Below("word", "sign", Below("sign", "top", Flat)), Kind("word"), Kind("top"))
#!     expect not subtype(Below("word", "sign", Flat), Kind("sign"), Kind("word"))
#!     expect subtype(Flat, Symbol("x"), AnySort)
#!     expect not subtype(Flat, AnySort, Symbol("x"))
#!     expect subtype(Flat, Kind("x"), Kind("x"))
#!     expect not subtype(Below("x", "y", Below("y", "x", Flat)), Kind("x"), Kind("z"))
#!     expect subtype(Below("x", "y", Below("y", "x", Flat)), Kind("y"), Kind("x"))
export define subtype(h : Hierarchy, x : Sort, y : Sort) : Bool !{} =
    case (x, y)
        (Kind(_), Kind(_)) =>
            let closure <- order(h)
            precedes(closure, x, y)
        _ =>
            precedes(Subtypes.weighted_nil, x, y)
```

## Checking strictness

For $\le$ to be a [partial
order](https://ncatlab.org/nlab/show/partial+order), it must be
antisymmetric, and this holds just in case the declarations contain no cycle.
A declared pair $(a, b)$ together with $b \le a$ yields a chain of declarations
from $a$ back to $a$, and conversely a chain from a name back to itself begins
with a declared pair whose upper member is below its lower one. The
declarations are thus acyclic just in case the closure derives no item
`above(a, a)`, and this is what `valid` checks.

No other operation in this module calls `valid`. The claims about meets and
joins below assume a hierarchy for which it returns `true`. On a cyclic
hierarchy two distinct kinds can each be a subtype of the other, and the
bound that the search returns then depends on the order of the declarations.

```qvr
#! Check the strict subtype declarations for cycles.
#! example "acyclic and cyclic declarations":
#!     expect valid(Flat)
#!     expect valid(Below("c", "a", Below("c", "b", Below("d", "a", Below("d", "b", Flat)))))
#!     expect not valid(Below("a", "b", Below("b", "c", Below("c", "a", Flat))))
#!     expect not valid(Below("a", "a", Flat))
export define valid(h : Hierarchy) : Bool !{} =
    let closure <- order(h)
    Subtypes.WeightedItems.fold[Bool](none, strict, closure)
where
    define none(nothing : Unit) : Bool !{} =
        return true

    define strict(cell : Subtypes.Item * Bool * Bool) : Bool !{} =
        let (item, weight, rest) = cell
        case item
            Subtypes.above(a, b) =>
                return rest && not (weight && a == b)
            _ =>
                return rest
```

## Finding a bound

Unifying two descriptions calls for the most general sort that satisfies
both, that is, their greatest lower bound in the subtype order. For a finite
set $R$ of required sorts, the *meet* $\bigwedge R$ is the sort $m$ such that

$$
m \le r \text{ for all } r \in R
\qquad \text{and} \qquad
l \le m \text{ for every } l \text{ such that } l \le r \text{ for all } r \in R
$$

Generalizing two descriptions calls for their least upper bound, the *join*
$\bigvee R$, which is defined by the same conditions with the order reversed.
One search thus serves both cases, with the flag `down` selecting the
direction: `true` for a meet and `false` for a join.

The search has two steps. `candidates` first collects the lower (or upper)
bounds of $R$ among a finite set of candidate sorts, and `greatest`, defined
in the next section, then looks for a candidate that is above (or below) all
the others.

Restricting attention to the candidates is sound for the following reason.
A lower bound of two or more sorts is a member of $R$, or $\top$, or a kind
strictly below some kind in $R$, and a kind that is strictly below another
must occur as the first member of a declared pair. Thus, apart from the sorts
in $R$ and $\top$, only sorts that occur on the lower side of a declaration
need be considered, and these are the sorts that `endpoints` gathers. The
argument for upper bounds is the same with the second member of each pair.

```qvr
define before(closure : Subtypes.WeightedItems, down : Bool, x : Sort, y : Sort) : Bool !{} =
    if down then
        precedes(closure, x, y)
    else
        precedes(closure, y, x)

define bound(h : Hierarchy, down : Bool, requirements : D.List[Sort]) : D.Option[Sort] !{} =
    let closure <- order(h)
    let names <- endpoints(down, h, D.Cons(AnySort, requirements))
    let options <- candidates(closure, down, requirements, names)
    greatest(closure, down, options, options)

define endpoints(down : Bool, edges : Hierarchy, names : D.List[Sort]) : D.List[Sort] !{} =
    let declared <- Hierarchy.fold[D.List[Sort]](none, side, edges)
    let latest_first <- D.reverse[Sort](declared)
    D.append[Sort](latest_first, names)
where
    define none(nothing : Unit) : D.List[Sort] !{} =
        return D.Nil

    define side(fields : String * String * D.List[Sort]) : D.List[Sort] !{} =
        let (child, parent, rest) = fields
        if down then
            return D.Cons(Kind(child), rest)
        else
            return D.Cons(Kind(parent), rest)

define candidates(closure : Subtypes.WeightedItems, down : Bool, requirements : D.List[Sort], names : D.List[Sort]) : D.List[Sort] !{} =
    D.filter[Sort](fits, names)
where
    define fits(c : Sort) : Bool !{} =
        dominates(closure, not down, c, requirements)
```

## More than two constraints

Suppose that $c$ and $d$ are incomparable and that each is a subtype of both
$a$ and $b$. If these are the only common subtypes, requiring that a node be
of sorts $a$ and $b$ leaves open whether it is of sort $c$ or sort $d$: the
set $\lbrace a, b \rbrace$ has two maximal lower bounds and thus no meet. A
further requirement that the node be of sort $c$ resolves this
indeterminacy, since $\bigwedge \lbrace a, b, c \rbrace = c$.

Meets of this kind do not decompose into binary steps, since $(a \wedge b)
\wedge c$ is undefined though $\bigwedge \lbrace a, b, c \rbrace$ is not.
`meet_all` thus takes all the requirements on a node at once and looks for a
unique bound among them. The meet of the empty list is $\top$, and the meet
of a single sort is that sort, whether or not any declaration mentions it.

The block below defines `meet_all` together with the two private operations
that complete the search. `dominates` tests whether a candidate bounds every
sort in a list, and `greatest` returns the first candidate that bounds all
the candidates, or `D.None` if there is none.

```qvr
#! Find the meet of all the sorts required at a node. The meet may exist even
#! when a pair of the requirements leaves a choice between incomparable lower
#! bounds.
export define meet_all(h : Hierarchy, requirements : D.List[Sort]) : D.Option[Sort] !{} =
    case requirements
        D.Nil =>
            return D.Some(AnySort)
        D.Cons(x, D.Nil) =>
            return D.Some(x)
        _ =>
            bound(h, true, requirements)

define greatest(closure : Subtypes.WeightedItems, down : Bool, all : D.List[Sort], rest : D.List[Sort]) : D.Option[Sort] !{} =
    D.find[Sort](bounds_all, rest)
where
    define bounds_all(candidate : Sort) : Bool !{} =
        dominates(closure, down, candidate, all)

define dominates(closure : Subtypes.WeightedItems, down : Bool, candidate : Sort, xs : D.List[Sort]) : Bool !{} =
    D.all[Sort](below_candidate, xs)
where
    define below_candidate(x : Sort) : Bool !{} =
        before(closure, down, x, candidate)
```

## Failure and underspecification

Failure to find a meet has two possible sources. Either the requirements are
inconsistent, in that they have no common subtype, or they admit several
maximal common subtypes without a unique most general one. In both cases
`meet` returns `D.None`, and its result does not say which case arose.

A hierarchy in which the second source of failure never arises is [bounded
complete](https://en.wikipedia.org/wiki/Bounded_complete_poset): every set of
sorts with a lower bound has a greatest one. This is the condition that
[Carpenter (1992)](https://doi.org/10.1017/CBO9780511530098) imposes on type
hierarchies, stated there for the dual order.

One might object that the module should enforce the condition when a
hierarchy is declared. While doing so would make unification fail only on
inconsistency, it would also reject hierarchies whose problematic pairs never
co-occur on a node. We thus leave the condition unchecked, and the failure is
reported at the point where a description requires the missing meet. In an
acyclic hierarchy the order of the declarations cannot resolve a choice
between incomparable bounds.

Joins fail less often, because $\top$ is an upper bound of every set of
sorts. The join of two distinct symbols, for instance, is $\top$. But a join
can still be undefined: in the hierarchy above, $c$ and $d$ have the two
minimal upper bounds $a$ and $b$.

The documentation examples below check four cases for `meet` and `valid` and four for `join`: a unique common subtype, two incomparable common subtypes, a symbol against a kind of the same name, a two-element cycle, a declared common supertype, two symbols whose only common supertype is $\top$, the undefined join of $c$ and $d$ in the hierarchy above, and a join that is reached through two declarations.

```qvr
#! Return the most general common subtype if it is unique. The order of the
#! declarations cannot resolve a choice between incomparable bounds.
#! example "multiple inheritance":
#!     expect meet(Below("c", "a", Below("c", "b", Flat)), Kind("a"), Kind("b")) == D.Some(Kind("c"))
#!     expect meet(Below("c", "a", Below("c", "b", Below("d", "a", Below("d", "b", Flat)))), Kind("a"), Kind("b")) == D.None
#!     expect meet(Flat, Symbol("a"), Kind("a")) == D.None
#!     expect not valid(Below("x", "y", Below("y", "x", Flat)))
export define meet(h : Hierarchy, x : Sort, y : Sort) : D.Option[Sort] !{} =
    meet_all(h, D.Cons(x, D.Cons(y, D.Nil)))

#! Find the least common supertype in the same hierarchy.
#! example "a common supertype":
#!     expect join(Below("a", "p", Below("b", "p", Flat)), Kind("a"), Kind("b")) == D.Some(Kind("p"))
#!     expect join(Flat, Symbol("sg"), Symbol("pl")) == D.Some(AnySort)
#!     expect join(Below("c", "a", Below("c", "b", Below("d", "a", Below("d", "b", Flat)))), Kind("c"), Kind("d")) == D.None
#!     expect join(Below("a", "p", Below("p", "q", Flat)), Kind("a"), Kind("q")) == D.Some(Kind("q"))
export define join(h : Hierarchy, x : Sort, y : Sort) : D.Option[Sort] !{} =
    bound(h, false, D.Cons(x, D.Cons(y, D.Nil)))
```

[Feature structures](structures.qvr.md) use meets in solving a description,
and [graph comparison](comparison.qvr.md) uses joins.
[Appropriateness](appropriateness.qvr.md) uses the subtype test to decide
which attribute declarations a node inherits. The [structure sharing
examples](examples/conformance.qvr.md) test the case of three requirements
imposed in either order.

## The laws as properties

The properties below check the laws stated above on hierarchies drawn over
four names, so that drawn declarations often share a sort, branch and form
cycles, and on sorts drawn as $\top$, kinds and symbols over the same names.
`Drawn` is the family of such hierarchies and `Picked` the family of such
sorts. `meet` and `join` are commutative on every hierarchy. On a hierarchy
that `valid` accepts, a sort is its own meet and its own join, a sort below
another is their meet and the other is their join, a meet that is defined is
a lower bound that every common lower bound is below, and a join that is
defined is an upper bound that is below every common upper bound. On a cyclic
hierarchy two kinds can each be below the other, so these laws are not stated
there. Each property checks its law on the cases it draws and proves nothing.

```qvr
family Name : Type
    constructor Na : Name
    constructor Nb : Name
    constructor Nc : Name
    constructor Nd : Name

family Drawn : Type
    constructor Done : Drawn
    constructor Declare : Name, Name, Drawn -> Drawn

family Picked : Type
    constructor PickTop : Picked
    constructor PickKind : Name -> Picked
    constructor PickSymbol : Name -> Picked

define label(n : Name) : String !{} =
    case n
        Na =>
            return "a"
        Nb =>
            return "b"
        Nc =>
            return "c"
        Nd =>
            return "d"

define hierarchy(d : Drawn) : Hierarchy !{} =
    case d
        Done =>
            return Flat
        Declare(child, parent, rest) =>
            let c <- label(child)
            let p <- label(parent)
            let tail <- hierarchy(rest)
            return Below(c, p, tail)

define picked(x : Picked) : Sort !{} =
    case x
        PickTop =>
            return AnySort
        PickKind(n) =>
            let k <- label(n)
            return Kind(k)
        PickSymbol(n) =>
            let k <- label(n)
            return Symbol(k)

define same_sort(u : D.Option[Sort], v : D.Option[Sort]) : Bool !{} =
    D.Option.eq[Sort](Sort.eq, u, v)

define commutes(d : Drawn, x : Picked, y : Picked) : Bool !{} =
    let h <- hierarchy(d)
    let a <- picked(x)
    let b <- picked(y)
    let ab <- meet(h, a, b)
    let ba <- meet(h, b, a)
    let jab <- join(h, a, b)
    let jba <- join(h, b, a)
    let m <- same_sort(ab, ba)
    let j <- same_sort(jab, jba)
    return m && j

define idempotent(d : Drawn, x : Picked) : Bool !{} =
    let h <- hierarchy(d)
    let a <- picked(x)
    let ok <- valid(h)
    let m <- meet(h, a, a)
    let j <- join(h, a, a)
    let mm <- same_sort(m, D.Some(a))
    let jj <- same_sort(j, D.Some(a))
    return not ok || (mm && jj)

define ordered(d : Drawn, x : Picked, y : Picked) : Bool !{} =
    let h <- hierarchy(d)
    let a <- picked(x)
    let b <- picked(y)
    let ok <- valid(h)
    let below <- subtype(h, a, b)
    let m <- meet(h, a, b)
    let j <- join(h, a, b)
    let mm <- same_sort(m, D.Some(a))
    let jj <- same_sort(j, D.Some(b))
    return not (ok && below) || (mm && jj)

define greatest_lower(d : Drawn, x : Picked, y : Picked, z : Picked) : Bool !{} =
    let h <- hierarchy(d)
    let a <- picked(x)
    let b <- picked(y)
    let c <- picked(z)
    let ok <- valid(h)
    let m <- meet(h, a, b)
    case m
        D.None =>
            return true
        D.Some(g) =>
            let ga <- subtype(h, g, a)
            let gb <- subtype(h, g, b)
            let ca <- subtype(h, c, a)
            let cb <- subtype(h, c, b)
            let cg <- subtype(h, c, g)
            return not ok || (ga && gb && (not (ca && cb) || cg))

define least_upper(d : Drawn, x : Picked, y : Picked, z : Picked) : Bool !{} =
    let h <- hierarchy(d)
    let a <- picked(x)
    let b <- picked(y)
    let c <- picked(z)
    let ok <- valid(h)
    let j <- join(h, a, b)
    case j
        D.None =>
            return true
        D.Some(l) =>
            let al <- subtype(h, a, l)
            let bl <- subtype(h, b, l)
            let ac <- subtype(h, a, c)
            let bc <- subtype(h, b, c)
            let lc <- subtype(h, l, c)
            return not ok || (al && bl && (not (ac && bc) || lc))

property "meet and join commute" [cases=300, size=5] forall (d : Drawn, x : Picked, y : Picked) =
    expect commutes(d, x, y)

property "a sort is its own meet and join" [cases=300, size=5] forall (d : Drawn, x : Picked) =
    expect idempotent(d, x)

property "a sort below another is their meet and the other their join" [cases=400, size=5] forall (d : Drawn, x : Picked, y : Picked) =
    expect ordered(d, x, y)

property "a meet is the greatest lower bound and a join the least upper bound" [cases=400, size=5] forall (d : Drawn, x : Picked, y : Picked, z : Picked) =
    expect greatest_lower(d, x, y, z)
    expect least_upper(d, x, y, z)
```

## References

- Carpenter, B. (1992). *The logic of typed feature structures*. Cambridge University Press. [doi:10.1017/CBO9780511530098](https://doi.org/10.1017/CBO9780511530098)

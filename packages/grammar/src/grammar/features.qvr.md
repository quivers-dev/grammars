---
title: "Feature bundles with atomic values"
description: "Unifies, compares, and generalizes feature bundles with atomic values, using a canonical form to decide agreement."
---

A noun phrase specified for number may be underspecified for person. If it
must agree with an expression that is specified for person but underspecified
for number, the values of both features follow for both expressions. In *the
dog barks*, for instance, the verb requires a third person singular subject,
the noun contributes singular number, and nothing conflicts. In *the dogs
barks*, the two requirements on number cannot both hold.

[Unification](https://en.wikipedia.org/wiki/Unification_(computer_science))
makes this reasoning precise ([Kay,
1979](https://doi.org/10.3765/bls.v5i0.3262)): it combines two partial
descriptions into the least informative description that entails both, and it
fails when no such description exists. This module implements unification,
the information order that it respects, and its dual for *feature bundles*,
by which we mean descriptions wherein every attribute has an atomic value. A
description whose values have attributes of their own, or which requires two
paths to lead to the same value, is a [feature structure](structures.qvr.md).

## Bundles as partial functions

Let $\mathrm{Attr}$ and $\mathrm{Val}$ be sets of attribute names and atomic
values, both represented as strings. A `Bundle` is a finite sequence of
attribute–value pairs.

$$
B = \langle (k_1, v_1), \ldots, (k_n, v_n) \rangle
\qquad k_i \in \mathrm{Attr},\ v_i \in \mathrm{Val}
$$

A bundle is *consistent* if it assigns no attribute two distinct values, that
is, if $k_i = k_j$ implies $v_i = v_j$. A consistent bundle denotes a finite
[partial function](https://en.wikipedia.org/wiki/Partial_function)

$$
\mathrm{den}(B) : \mathrm{Attr} \rightharpoonup \mathrm{Val}
\qquad \mathrm{den}(B)(k_i) = v_i
$$

and two consistent bundles that differ only in the order or the repetition of
their pairs denote the same function.

The block below declares bundles as the object language `Features`, whose
sort `Bundle` has the two constructors `Empty` and `Feature` and whose
attribute names and values are `Label` data, derives its fold, names the sort
`Bundle`, and defines its one accessor. The [attribute
notation](notation.qvr.md) writes the terms of the same syntax. `lookup` reads
a bundle as written: it returns the value of the first pair for the attribute
and `D.None` if there is no such pair. The result is $\mathrm{den}(B)(k)$
whenever $B$ is consistent, and for an inconsistent bundle it depends on the
order of the pairs. Both declarations have the empty effect row and neither
can fail.

```qvr
import std.data as D

export syntax Features
    sorts
        Bundle : object
        Label : data
    constructors
        Empty : Bundle
        Feature : Label, Label, Bundle -> Bundle

deriving (Fold) for Features.Bundle

export family Bundle : Type = Features.Bundle

#! The value of the first field named `key`, if any.
#! example "the first field with the key":
#!     expect lookup("n", Feature("p", "3", Feature("n", "sg", Empty))) == D.Some("sg")
#!     expect lookup("n", Feature("n", "pl", Feature("n", "sg", Empty))) == D.Some("pl")
#!     expect lookup("sg", Feature("n", "sg", Empty)) == D.None
#!     expect lookup("n", Empty) == D.None
export define lookup(key : String, bundle : Bundle) : D.Option[String] !{} =
    Features.Bundle.fold[D.Option[String]](absent, first_match, bundle)
where
    define absent(nothing : Unit) : D.Option[String] !{} =
        return D.None

    define first_match(fields : String * String * D.Option[String]) : D.Option[String] !{} =
        let (name, value, later) = fields
        if key == name then
            return D.Some(value)
        else
            return later
```

## A canonical form

Stating twice that a noun phrase is singular leaves the description
equivalent to stating it once, while adding a plural specification makes the
description inconsistent. Both questions are decided by bringing a bundle
into a canonical form, in which the pairs are sorted by attribute under the
string order `D.ord_string` and each attribute occurs in exactly one pair.

The two private operations below construct this form. `insert` adds one pair
to a bundle that is already canonical: it places a fresh attribute in order,
returns the bundle unchanged if the same pair is present, and returns
`D.None` if the attribute is present with another value. `collect` inserts
every pair of its first argument into its second. Thus `collect(B, Empty)` is
defined just in case $B$ is consistent, and two consistent bundles have the
same canonical form just in case they denote the same partial function.
Neither operation checks that its `into` argument is canonical, and the
exported operations only ever pass one that is.

```qvr
define insert(key : String, value : String, into : Bundle) : D.Option[Bundle] !{} =
    case into
        Empty =>
            return D.Some(Feature(key, value, Empty))
        Feature(k, v, tail) =>
            let order <- D.ord_string(key, k)
            if order < 0 then
                return D.Some(Feature(key, value, into))
            else
                if order == 0 then
                    if value == v then
                        return D.Some(into)
                    else
                        return D.None
                else
                    let merged <- insert(key, value, tail)
                    case merged
                        D.None =>
                            return D.None
                        D.Some(rest) =>
                            return D.Some(Feature(k, v, rest))

define collect(source : Bundle, into : Bundle) : D.Option[Bundle] !{} =
    Features.Bundle.fold[D.Option[Bundle]](start, add, source)
where
    define start(nothing : Unit) : D.Option[Bundle] !{} =
        return D.Some(into)

    define add(fields : String * String * D.Option[Bundle]) : D.Option[Bundle] !{} =
        let (k, v, rest) = fields
        case rest
            D.None =>
                return D.None
            D.Some(checked) =>
                insert(k, v, checked)
```

## Unification

Partial functions are ordered by extension. A function $f$ *subsumes* $g$,
written $f \sqsubseteq g$, just in case $g$ is defined wherever $f$ is and
agrees with it there. This is the order of increasing information, and so the
empty bundle, which denotes the nowhere-defined function $\bot$, subsumes
every consistent bundle.

$$
f \sqsubseteq g \iff \forall k \in \mathrm{dom}(f).\ k \in \mathrm{dom}(g)
\text{ and } g(k) = f(k)
$$

The unification of $f$ and $g$ is their
[join](https://en.wikipedia.org/wiki/Join_and_meet) in this order, that is,
the least $h$ such that $f \sqsubseteq h$ and $g \sqsubseteq h$. Viewing the
functions as sets of pairs, the join is their union, and it exists just in
case the union is itself a function.

$$
f \sqcup g = f \cup g
\qquad \text{if } f(k) = g(k) \text{ for all } k \in \mathrm{dom}(f) \cap \mathrm{dom}(g)
$$

If the two functions disagree on some shared attribute, $f \sqcup g$ is
undefined.

`unify` computes this join by collecting the right bundle into the empty
bundle and then the left bundle into the result. It returns `D.None` when
either bundle is inconsistent or when the two conflict, and it otherwise
returns the join in canonical form. Since the canonical form does not depend
on the order of insertion, `unify` is commutative and associative wherever it
is defined, and unifying a consistent bundle with itself returns its
canonical form, which is the bundle itself only if it was already canonical.

These laws follow from the definition, and nothing in the module proves them
mechanically. The five expectations in the documentation example below check
one conflict across bundles, the empty bundle as a right identity, an
inconsistent argument on each side, and one join that reorders its pairs. The
[agreement example](examples/attributes.qvr.md) checks commutativity for one
pair of descriptions, person and number.

```qvr
#! Unify the two bundles. Unification fails if the constraints conflict within a
#! bundle or across bundles.
#! example "agreement":
#!     expect unify(Feature("number", "sg", Empty), Feature("number", "pl", Empty)) == D.None
#!     expect unify(Feature("number", "sg", Empty), Empty) == D.Some(Feature("number", "sg", Empty))
#!     expect unify(Empty, Feature("n", "sg", Feature("n", "pl", Empty))) == D.None
#!     expect unify(Feature("n", "sg", Feature("n", "pl", Empty)), Empty) == D.None
#!     expect unify(Feature("n", "sg", Empty), Feature("case", "acc", Feature("n", "sg", Empty))) == D.Some(Feature("case", "acc", Feature("n", "sg", Empty)))
#!     expect unify(Feature("n", "sg", Feature("p", "3", Empty)), Feature("case", "nom", Empty)) == D.Some(Feature("case", "nom", Feature("n", "sg", Feature("p", "3", Empty))))
#!     expect unify(Feature("n", "sg", Empty), Feature("case", "nom", Feature("p", "3", Empty))) == D.Some(Feature("case", "nom", Feature("n", "sg", Feature("p", "3", Empty))))
export define unify(left : Bundle, right : Bundle) : D.Option[Bundle] !{} =
    let checked <- collect(right, Empty)
    case checked
        D.None =>
            return D.None
        D.Some(bundle) =>
            let result <- collect(left, bundle)
            return result
```

## Subsumption

Since unification is a join, subsumption can be recovered from it.

$$
f \sqsubseteq g \iff f \sqcup g = g
$$

`subsumes` thus tests whether `general` subsumes `specific` by asking whether
unifying the two yields the canonical form of `specific`. An inconsistent
bundle denotes no partial function, and so it neither subsumes nor is
subsumed by any bundle: the operation returns `false` whenever either
argument is inconsistent.

A potential worry is that this choice departs from the convention on which an
inconsistent description is the greatest element $\top$ of the order,
subsumed by everything. While adding $\top$ would turn the order into a
lattice, it would also make `subsumes` true of a pair whose second member
describes no expression at all, and a grammar that checks subsumption before
combining two constituents would need to exclude that case separately. We thus
leave $\top$ out.

The documentation example checks the least element in both directions and
the inconsistent case on the right. It does not check an inconsistent bundle
on the left.

```qvr
#! Check whether the first bundle subsumes the second.
#! example "information order":
#!     expect subsumes(Empty, Feature("n", "sg", Empty))
#!     expect not subsumes(Feature("n", "sg", Empty), Empty)
#!     expect not subsumes(Empty, Feature("n", "sg", Feature("n", "pl", Empty)))
#!     expect not subsumes(Feature("n", "sg", Feature("n", "pl", Empty)), Feature("n", "sg", Empty))
#!     expect subsumes(Feature("p", "3", Empty), Feature("n", "sg", Feature("p", "3", Empty)))
export define subsumes(general : Bundle, specific : Bundle) : Bool !{} =
    let common <- unify(general, specific)
    let checked <- collect(specific, Empty)
    case checked
        D.Some(_) =>
            let same <- D.Option.eq[Bundle](Features.Bundle.eq, common, checked)
            return same
        D.None =>
            return false
```

## Generalization

An expression that is known to be either third person singular or third
person plural is third person, though its number is not determined. The *generalization* of two bundles is the most informative
description that subsumes both, that is, their meet. Viewing the functions as
sets of pairs, the meet is their intersection.

$$
f \sqcap g = \lbrace (k, v) : f(k) = v \text{ and } g(k) = v \rbrace
$$

Unlike the join, the meet of two consistent bundles always exists, since the
intersection of two functions is a function. `generalize` thus returns
`D.None` only when one of its arguments is inconsistent, and it otherwise
returns the meet in canonical form, since the local `intersection` keeps a
subsequence of a canonical bundle. The documentation example checks the one
case just described.

```qvr
#! Return the attribute–value pairs that the two consistent bundles have in
#! common.
#! example "common attributes":
#!     expect generalize(Feature("n", "sg", Feature("p", "3", Empty)), Feature("n", "pl", Feature("p", "3", Empty))) == D.Some(Feature("p", "3", Empty))
#!     expect generalize(Feature("n", "sg", Feature("n", "pl", Empty)), Feature("n", "sg", Empty)) == D.None
#!     expect generalize(Feature("n", "sg", Empty), Feature("n", "sg", Feature("n", "pl", Empty))) == D.None
#!     expect generalize(Feature("p", "3", Feature("n", "sg", Empty)), Feature("n", "sg", Feature("p", "3", Empty))) == D.Some(Feature("n", "sg", Feature("p", "3", Empty)))
export define generalize(left : Bundle, right : Bundle) : D.Option[Bundle] !{} =
    let a <- collect(left, Empty)
    let b <- collect(right, Empty)
    case (a, b)
        (D.Some(x), D.Some(y)) =>
            let shared <- intersection(x, y)
            return D.Some(shared)
        _ =>
            return D.None

define intersection(x : Bundle, y : Bundle) : Bundle !{} =
    Features.Bundle.fold[Bundle](none, keep, x)
where
    define none(nothing : Unit) : Bundle !{} =
        return Empty

    define keep(fields : String * String * Bundle) : Bundle !{} =
        let (k, v, shared) = fields
        let found <- lookup(k, y)
        let equal <- D.Option.eq[String](D.eq_string, found, D.Some(v))
        if equal then
            return Feature(k, v, shared)
        else
            return shared
```

## The laws as properties

The properties below check the laws stated above on bundles drawn from two
attributes and two values, so that drawn bundles often share an attribute,
agree on it or conflict on it, and are sometimes inconsistent by themselves.
`Drawn` is the family of such bundles and `drawn` reads one as a `Bundle`. A
property states its law as a computation on drawn bundles that returns whether
the law holds of them. `associates` unifies across an optional bundle on each
side, so that associativity is checked where either side is undefined as well.
Each property checks its law on the cases it draws and proves nothing.
Since `subsumes` is defined from `unify`, `contained` states subsumption
independently, as agreement on each of the two attributes between consistent
bundles, and the last three properties state that the join is the least upper
bound, that the meet is the greatest lower bound, and that the meet of a bundle
with a join above it returns the bundle.

```qvr
family Drawn : Type
    constructor Done : Drawn
    constructor Pair : Bool, Bool, Drawn -> Drawn

define drawn(d : Drawn) : Bundle !{} =
    case d
        Done =>
            return Empty
        Pair(k, v, rest) =>
            let tail <- drawn(rest)
            if k then
                if v then
                    return Feature("n", "sg", tail)
                else
                    return Feature("n", "pl", tail)
            else
                if v then
                    return Feature("p", "1", tail)
                else
                    return Feature("p", "3", tail)

define commutes(x : Drawn, y : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let ab <- unify(a, b)
    let ba <- unify(b, a)
    D.Option.eq[Bundle](Features.Bundle.eq, ab, ba)

define associates(x : Drawn, y : Drawn, z : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let c <- drawn(z)
    let ab <- unify(a, b)
    let bc <- unify(b, c)
    let left <- after(ab, c)
    let right <- before(a, bc)
    D.Option.eq[Bundle](Features.Bundle.eq, left, right)
where
    define after(u : D.Option[Bundle], w : Bundle) : D.Option[Bundle] !{} =
        case u
            D.None =>
                return D.None
            D.Some(v) =>
                unify(v, w)

    define before(w : Bundle, u : D.Option[Bundle]) : D.Option[Bundle] !{} =
        case u
            D.None =>
                return D.None
            D.Some(v) =>
                unify(w, v)

define canonical_identities(x : Drawn) : Bool !{} =
    let a <- drawn(x)
    let canonical <- collect(a, Empty)
    let itself <- unify(a, a)
    let right <- unify(a, Empty)
    let left <- unify(Empty, a)
    let one <- D.Option.eq[Bundle](Features.Bundle.eq, itself, canonical)
    let two <- D.Option.eq[Bundle](Features.Bundle.eq, right, canonical)
    let three <- D.Option.eq[Bundle](Features.Bundle.eq, left, canonical)
    return one && two && three

define join_bounds(x : Drawn, y : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let joined <- unify(a, b)
    case joined
        D.None =>
            return true
        D.Some(j) =>
            let left <- subsumes(a, j)
            let right <- subsumes(b, j)
            return left && right

define least(x : Drawn) : Bool !{} =
    let a <- drawn(x)
    let canonical <- collect(a, Empty)
    let consistent <- D.is_some[Bundle](canonical)
    let bottom <- subsumes(Empty, a)
    let reflexive <- subsumes(a, a)
    return bottom == consistent && reflexive == consistent

define meet_bounds(x : Drawn, y : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let met <- generalize(a, b)
    let swapped <- generalize(b, a)
    let symmetric <- D.Option.eq[Bundle](Features.Bundle.eq, met, swapped)
    case met
        D.None =>
            return symmetric
        D.Some(m) =>
            let left <- subsumes(m, a)
            let right <- subsumes(m, b)
            return symmetric && left && right

define agrees(key : String, general : Bundle, specific : Bundle) : Bool !{} =
    let g <- lookup(key, general)
    case g
        D.None =>
            return true
        D.Some(v) =>
            let s <- lookup(key, specific)
            D.Option.eq[String](D.eq_string, s, D.Some(v))

define contained(x : Drawn, y : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let ca <- collect(a, Empty)
    let cb <- collect(b, Empty)
    let consistent <- D.is_some[Bundle](ca)
    let both <- D.is_some[Bundle](cb)
    let n <- agrees("n", a, b)
    let p <- agrees("p", a, b)
    return consistent && both && n && p

define join_least(x : Drawn, y : Drawn, z : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let c <- drawn(z)
    let left <- subsumes(a, c)
    let right <- subsumes(b, c)
    if left && right then
        let joined <- unify(a, b)
        case joined
            D.None =>
                return false
            D.Some(j) =>
                subsumes(j, c)
    else
        return true

define meet_greatest(x : Drawn, y : Drawn, z : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let c <- drawn(z)
    let left <- subsumes(c, a)
    let right <- subsumes(c, b)
    if left && right then
        let met <- generalize(a, b)
        case met
            D.None =>
                return false
            D.Some(m) =>
                subsumes(c, m)
    else
        return true

define absorbs(x : Drawn, y : Drawn) : Bool !{} =
    let a <- drawn(x)
    let b <- drawn(y)
    let joined <- unify(a, b)
    case joined
        D.None =>
            return true
        D.Some(j) =>
            let met <- generalize(a, j)
            let canonical <- collect(a, Empty)
            D.Option.eq[Bundle](Features.Bundle.eq, met, canonical)

property "unify commutes" [cases=300, size=5] forall (x : Drawn, y : Drawn) =
    expect commutes(x, y)

property "unify associates" [cases=300, size=4] forall (x : Drawn, y : Drawn, z : Drawn) =
    expect associates(x, y, z)

property "unify with itself or the empty bundle gives the canonical form" [cases=300, size=5] forall (x : Drawn) =
    expect canonical_identities(x)

property "the join is an upper bound of its arguments" [cases=300, size=5] forall (x : Drawn, y : Drawn) =
    expect join_bounds(x, y)

property "the empty bundle is least and an inconsistent bundle is unordered" [cases=300, size=5] forall (x : Drawn) =
    expect least(x)

property "the meet is symmetric and a lower bound of its arguments" [cases=300, size=5] forall (x : Drawn, y : Drawn) =
    expect meet_bounds(x, y)

property "subsumption is containment of consistent bundles" [cases=400, size=4] forall (x : Drawn, y : Drawn) =
    expect subsumes(drawn(x), drawn(y)) == contained(x, y)

property "the join is below every common upper bound" [cases=400, size=3] forall (x : Drawn, y : Drawn, z : Drawn) =
    expect join_least(x, y, z)

property "the meet is above every common lower bound and absorbs the join" [cases=400, size=3] forall (x : Drawn, y : Drawn, z : Drawn) =
    expect meet_greatest(x, y, z)
    expect absorbs(x, y)
```

Consistent bundles, taken up to canonical form, thus form a partial order
under subsumption with a least element, total meets, and partial joins. The
same three operations are defined for graphs with shared values in [feature
structures](structures.qvr.md) and [graph comparison](comparison.qvr.md),
where the order is no longer given by set inclusion. [Attribute
notation](notation.qvr.md) writes bundles in a form closer to the
attribute–value matrices of the linguistics literature.

## References

- Kay, M. (1979). Functional grammar. *Annual Meeting of the Berkeley Linguistics Society*, 5, 142–158. [doi:10.3765/bls.v5i0.3262](https://doi.org/10.3765/bls.v5i0.3262)

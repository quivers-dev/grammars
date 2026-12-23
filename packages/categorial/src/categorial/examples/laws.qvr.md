---
title: "The laws of the category operations"
description: "Checks the inverse laws of the category operations, the laws of unification, and the balance of the rules as properties over drawn categories."
---

The modules of the package state laws about their operations: `unslash` inverts `slash` ([categories](../category.qvr.md#slashes-and-their-arguments)), `rebuild` inverts `binary` ([decomposition](../category.qvr.md#decomposing-and-rebuilding-a-category)), unification is a commutative and associative least upper bound and `canonical` is idempotent ([compatibility](../compatibility.qvr.md)), `curried` inverts the spine, unification keeps the counts of the atoms, and every rule of the root module balances ([structural measures](../structure.qvr.md)). This example states each law as a property and checks it on drawn categories. A property checks its law on the cases it draws and proves nothing.

## Drawn categories

A category drawn with arbitrary strings for its atoms, attributes and values would almost never share an atom with another one, and the laws of unification would hold of such pairs only because unification fails. `Drawn` therefore draws from two atoms, two modes, and bundles over one attribute with two values, with an optional second attribute, so that two drawn categories often unify, often conflict, and are sometimes inconsistent by themselves. `category` reads a drawn value as a category, and every connective of the categories occurs in it.

```qvr
import std.data as D
import categorial as C
import categorial.structure as S

family Drawn : Type
    constructor Bare : Bool -> Drawn
    constructor Marked : Bool * Bool * Bool -> Drawn
    constructor Over : Bool * Drawn * Drawn -> Drawn
    constructor Under : Bool * Drawn * Drawn -> Drawn
    constructor Times : Bool * Drawn * Drawn -> Drawn
    constructor Possibly : Bool * Drawn -> Drawn
    constructor Necessarily : Bool * Drawn -> Drawn
    constructor Identity : Drawn
    constructor Conjoined : Drawn * Drawn -> Drawn
    constructor Disjoined : Drawn * Drawn -> Drawn

define atom(b : Bool) : String !{} =
    if b then
        return "N"
    else
        return "S"

define number(singular : Bool) : String !{} =
    if singular then
        return "sg"
    else
        return "pl"

define mode(b : Bool) : C.Mode !{} =
    if b then
        return C.Plain
    else
        return C.Restricted("i")

define category(d : Drawn) : C.Category !{} =
    case d
        Bare(b) =>
            let p <- atom(b)
            return C.Atom(p)
        Marked(b, singular, person) =>
            let p <- atom(b)
            let n <- number(singular)
            if person then
                return C.Featured(p, C.Feature("n", n, C.Last("p", "3")))
            else
                return C.Featured(p, C.Last("n", n))
        Over(m, x, y) =>
            let k <- mode(m)
            let a <- category(x)
            let b <- category(y)
            return C.Forward(k, a, b)
        Under(m, x, y) =>
            let k <- mode(m)
            let a <- category(x)
            let b <- category(y)
            return C.Backward(k, a, b)
        Times(m, x, y) =>
            let k <- mode(m)
            let a <- category(x)
            let b <- category(y)
            return C.Tensor(k, a, b)
        Possibly(m, x) =>
            let k <- mode(m)
            let a <- category(x)
            return C.Diamond(k, a)
        Necessarily(m, x) =>
            let k <- mode(m)
            let a <- category(x)
            return C.Boxed(k, a)
        Identity =>
            return C.One
        Conjoined(x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Meet(a, b)
        Disjoined(x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Join(a, b)
```

## Decomposition and reconstruction

`slash` followed by `unslash` returns the four components, `product` followed by `unproduct` returns the three, and taking a category apart with `unslash`, `unproduct` or `binary` and putting it back together returns the category. `resliced`, `remultiplied` and `rebuilt` put a category back together after taking it apart, and return any category that the decomposition does not apply to unchanged.

```qvr
define resliced(c : C.Category) : C.Category !{} =
    let parts <- C.unslash(c)
    case parts
        D.Some((d, m, x, y)) =>
            C.slash(d, m, x, y)
        D.None =>
            return c

define remultiplied(c : C.Category) : C.Category !{} =
    let parts <- C.unproduct(c)
    case parts
        D.Some((m, x, y)) =>
            C.product(m, x, y)
        D.None =>
            return c

define rebuilt(c : C.Category) : C.Category !{} =
    let parts <- C.binary(c)
    case parts
        D.Some((op, x, y)) =>
            C.rebuild(op, x, y)
        D.None =>
            return c

property "unslash inverts slash" [cases=200, size=4] forall (d : C.Direction, m : Bool, x : Drawn, y : Drawn) =
    expect C.unslash(C.slash(d, mode(m), category(x), category(y))) == D.Some((d, mode(m), category(x), category(y)))

property "unproduct inverts product" [cases=200, size=4] forall (m : Bool, x : Drawn, y : Drawn) =
    expect C.unproduct(C.product(mode(m), category(x), category(y))) == D.Some((mode(m), category(x), category(y)))

property "a category taken apart and put back together is unchanged" [cases=300, size=5] forall (x : Drawn) =
    expect resliced(category(x)) == category(x)
    expect remultiplied(category(x)) == category(x)
    expect rebuilt(category(x)) == category(x)
```

## Unification

Unification is commutative, and it is associative wherever either side is defined. It is an upper bound of its arguments, so unifying an argument with the result returns the result, and it is the least one: whenever both arguments subsume a third category, so does their unification. `canonical` is idempotent. `after` and `before` unify across an optional category, so that each law is stated over the cases where unification fails as well. `least` states the third law for a third category in canonical form, which both arguments subsume just in case unifying each with it returns it.

```qvr
define after(u : D.Option[C.Category], c : C.Category) : D.Option[C.Category] !{} =
    case u
        D.None =>
            return D.None
        D.Some(v) =>
            C.unify(v, c)

define before(c : C.Category, u : D.Option[C.Category]) : D.Option[C.Category] !{} =
    case u
        D.None =>
            return D.None
        D.Some(v) =>
            C.unify(c, v)

define recanonical(u : D.Option[C.Category]) : D.Option[C.Category] !{} =
    case u
        D.None =>
            return D.None
        D.Some(v) =>
            C.canonical(v)

define least(x : C.Category, y : C.Category, z : C.Category) : Bool !{} =
    let bound <- C.canonical(z)
    case bound
        D.None =>
            return true
        D.Some(w) =>
            let xw <- C.unify(x, w)
            let yw <- C.unify(y, w)
            let below_x <- D.Option.eq[C.Category](C.Categories.Category.eq, xw, bound)
            let below_y <- D.Option.eq[C.Category](C.Categories.Category.eq, yw, bound)
            if below_x && below_y then
                let xy <- C.unify(x, y)
                let joined <- after(xy, w)
                D.Option.eq[C.Category](C.Categories.Category.eq, joined, bound)
            else
                return true

property "unify commutes" [cases=300, size=5] forall (x : Drawn, y : Drawn) =
    expect C.unify(category(x), category(y)) == C.unify(category(y), category(x))

property "unify associates" [cases=300, size=4] forall (x : Drawn, y : Drawn, z : Drawn) =
    expect after(C.unify(category(x), category(y)), category(z)) == before(category(x), C.unify(category(y), category(z)))

property "unification is an upper bound of its arguments" [cases=300, size=5] forall (x : Drawn, y : Drawn) =
    expect before(category(x), C.unify(category(x), category(y))) == C.unify(category(x), category(y))
    expect before(category(y), C.unify(category(x), category(y))) == C.unify(category(x), category(y))

property "unification is below every common upper bound" [cases=400, size=2] forall (x : Drawn, y : Drawn, z : Drawn) =
    expect least(category(x), category(y), category(z))

property "canonical is idempotent" [cases=300, size=5] forall (x : Drawn) =
    expect recanonical(C.canonical(category(x))) == C.canonical(category(x))
```

## The spine and the counts

`curried` applied to the target and the spine of a category returns the category, and the arity is the length of the spine. Two categories that unify have the same counts, so each balances against their unification. Each rule of the [root module](../../categorial.qvr.md) balances: forward and backward application, harmonic composition, the formation of a product, and currying. `same_counts` states the first of these laws over the case where unification fails.

```qvr
define same_counts(x : C.Category, y : C.Category) : Bool !{} =
    let u <- C.unify(x, y)
    case u
        D.None =>
            return true
        D.Some(z) =>
            let left <- S.balanced(D.Cons(x, D.Nil), z)
            let right <- S.balanced(D.Cons(y, D.Nil), z)
            return left && right

property "curried inverts the spine" [cases=300, size=5] forall (x : Drawn) =
    expect S.curried(S.target(category(x)), S.arguments(category(x))) == category(x)
    expect S.arity(category(x)) == D.length[C.Direction * C.Mode * C.Category](S.arguments(category(x)))

property "unification keeps the counts" [cases=300, size=5] forall (x : Drawn, y : Drawn) =
    expect same_counts(category(x), category(y))

property "every rule balances" [cases=200, size=3] forall (m : Bool, x : Drawn, y : Drawn, z : Drawn) =
    expect S.balanced(D.Cons(C.Forward(mode(m), category(x), category(y)), D.Cons(category(y), D.Nil)), category(x))
    expect S.balanced(D.Cons(category(y), D.Cons(C.Backward(mode(m), category(x), category(y)), D.Nil)), category(x))
    expect S.balanced(D.Cons(C.Forward(mode(m), category(x), category(y)), D.Cons(C.Forward(mode(m), category(y), category(z)), D.Nil)), C.Forward(mode(m), category(x), category(z)))
    expect S.balanced(D.Cons(category(x), D.Cons(category(y), D.Nil)), C.Tensor(mode(m), category(x), category(y)))
    expect S.balanced(D.Cons(C.Forward(mode(m), category(x), C.Tensor(mode(m), category(y), category(z))), D.Nil), C.Forward(mode(m), C.Forward(mode(m), category(x), category(z)), category(y)))
```

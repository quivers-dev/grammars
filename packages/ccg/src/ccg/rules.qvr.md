---
title: "Operations on categories"
description: "States D and type raising as partial functions on categories, with the target and arity of a category."
---

A grammar writer may need to know whether a particular rule applies to a particular pair of categories and, if so, what category it derives. A [chart](../ccg.qvr.md) settles this for every pair of adjacent constituents at once, under the rule instances that its signature fixes in advance. A chart checks a single step of its own rules with `Certificate.check_step`. Comparing two formulations of a rule calls for the rule as a partial function on categories that takes its degree and its direction as arguments.

This module defines those functions for the D combinator and type raising, together with two measures of a category. Each returns `None` when the rule does not apply, so a caller can distinguish a derivable category from a blocked step. The operations work over the categories of [`categorial`](../../../categorial/src/categorial.qvr.md), with plain slashes or with slashes that bear one of the four [modes](modal.qvr.md). They do not consult the meanings assigned to the premises, which the [semantic operations](semantics.qvr.md#applying-a-rule-directly-to-terms) compute separately. All of them are pure, and the only failure they report is `None`.

## Targets and arities

Two measures of a category recur in statements of restrictions on rules. The *target* of a category is the category reached by following the result of each slash, and its *arity* is the number of slashes on that path:

$$\mathrm{tgt}(A) = A, \qquad \mathrm{tgt}(X|Y) = \mathrm{tgt}(X), \qquad \mathrm{ar}(A) = 0, \qquad \mathrm{ar}(X|Y) = \mathrm{ar}(X) + 1.$$

Each argument contributes one to the arity regardless of how many arguments it takes in turn, so $S/(S\backslash NP)$ has arity one. A rule can restrict the targets it admits, as the grammars of [Vijay-Shanker and Weir (1994)](https://doi.org/10.1007/BF01191624) do, and a bound on arity limits the set of categories that a grammar can derive.

`target` and `arity` are total. On a category that is not a slash, `target` returns the category itself and `arity` returns zero.

```qvr
# The operations on categories can be checked independently of the meanings
# assigned to the premises.
import categorial as C
import ccg.permissions as M
import std.data as D

define profile(c : C.Category) : C.Category * Int !{} =
    let parts <- C.unslash(c)
    case parts
        D.None =>
            return (c, 0)
        D.Some((_, _, result, _)) =>
            let inner <- profile(result)
            return (inner[0], inner[1] + 1)

#! Following the result of each slash gives the target of the functor.
#! A rule can restrict which targets it admits.
export define target(c : C.Category) : C.Category !{} =
    let p <- profile(c)
    return p[0]

#! Each argument contributes one to the arity of the functor, regardless of
#! how many arguments it takes in turn.
export define arity(c : C.Category) : Int !{} =
    let p <- profile(c)
    return p[1]
```

## D

In D, the primary $X|_d(Y|_i Z)$ combines with a secondary $Y'|_e W$ to give $X|_e(W|_i Z)$. The outer slash of the result takes its direction from the secondary, and the embedded slash keeps the direction it has in the argument of the primary. `lifted` generalizes the rule to an embedded functor with $n \ge 1$ arguments, and `distribute` is the case $n = 1$:

$$\mathrm{D}^n_d\big(X|_d((\cdots(Y|_{i_n} Z_n)\cdots)|_{i_1} Z_1),\ Y'|_e W\big) = X|_e((\cdots(W|_{i_n} Z_n)\cdots)|_{i_1} Z_1).$$

The secondary slash must license one step with the outer slash of the primary and one with each embedded slash, where a step is crossed if the two slashes it compares differ in direction. Each slash of the result bears the mode of its own step. If the steps require different permissions, only a secondary slash that admits both will do. `lifted` returns `None` when $n < 1$, when the primary slash does not point in direction $d$, when the primary's argument has fewer than $n$ slashes, when $Y$ and $Y'$ do not match, or when one of these steps is not licensed.

To check the restrictions on D, the [category tests](examples/conformance.qvr.md#sharing-and-embedding) change a single direction or mode while keeping the other parts of the premises fixed.

```qvr
#! In combining X|(Y|Z) with Y|W, D derives X|(W|Z). The outer slash takes
#! its direction from Y|W and the embedded slash from Y|Z. If the two steps
#! require different permissions, the secondary slash must admit both.
export define distribute(d : C.Direction, primary : C.Category, secondary : C.Category) : D.Option[C.Category] !{} =
    lifted(d, 1, primary, secondary)

#! Lift over n slashes in the primary's argument, checking the corresponding
#! permission on the secondary slash at each step.
export define lifted(d : C.Direction, n : Int, primary : C.Category, secondary : C.Category) : D.Option[C.Category] !{} =
    let f <- C.unslash(primary)
    let g <- C.unslash(secondary)
    case (f, g)
        (D.Some((side, p, x, yz)), D.Some((e, q, y, w))) if n > 0 =>
            let oriented <- C.Direction.eq(side, d)
            let same <- C.Direction.eq(d, e)
            let mode <- M.result_mode(p, q, not same)
            case mode
                D.Some(m) if oriented =>
                    let inner <- replace(n, yz, e, q, y, w)
                    case inner
                        D.Some(wz) =>
                            let out <- C.slash(e, m, x, wz)
                            return D.Some(out)
                        D.None =>
                            return D.None
                _ =>
                    return D.None
        _ =>
            return D.None
where
    define replace(k : Int, source : C.Category, direction : C.Direction, secondary_mode : C.Mode, old : C.Category, new : C.Category) : D.Option[C.Category] !{} =
        if k == 0 then
            let compatible <- C.matches(source, old)
            if compatible then
                return D.Some(new)
            else
                return D.None
        else
            let inner <- C.unslash(source)
            case inner
                D.Some((i, r, arg, z)) =>
                    let aligned <- C.Direction.eq(i, direction)
                    let mode <- M.result_mode(r, secondary_mode, not aligned)
                    case mode
                        D.Some(result_mode) =>
                            let rest <- replace(k - 1, arg, direction, secondary_mode, old, new)
                            case rest
                                D.Some(base) =>
                                    let out <- C.slash(i, result_mode, base, z)
                                    return D.Some(out)
                                D.None =>
                                    return D.None
                        D.None =>
                            return D.None
                D.None =>
                    return D.None
```

## Type raising

Raising a category $X$ over a target $T$ in direction $d$ gives $T/(T\backslash X)$ when $d$ is rightward and $T\backslash(T/X)$ when it is leftward. Both new slashes bear the mode the caller specifies, and `raise_to` returns `None` unless that mode is plain or one of the four known modes.

A grammar that raises freely over complex targets derives categories of unbounded size. If the grammar bounds the number of arguments a target can take, `arity` gives the relevant count, since it counts each argument once even when the argument is itself a functor.

The example below checks both points on one instance: the raised subject category $S/(S\backslash NP)$ has arity one, and `raise_to` returns it for a plain rightward raise of $NP$ over $S$.

```qvr example
let s = C.Atom("S")
let x = C.Atom("NP")
expect arity(C.Forward(C.Plain, s, C.Backward(C.Plain, s, x))) == 1
expect raise_to(C.Right, C.Plain, x, s) == D.Some(C.Forward(C.Plain, s, C.Backward(C.Plain, s, x)))
```

`raise_to(d, mode, x, t)` takes the direction, the mode of the two new slashes, the category to raise and the target, in that order.

```qvr
#! Give both slashes introduced by type raising the specified mode.
export define raise_to(d : C.Direction, mode : C.Mode, x : C.Category, t : C.Category) : D.Option[C.Category] !{} =
    let known <- M.known(mode)
    if known then
        case d
            C.Right =>
                let inner <- C.slash(C.Left, mode, t, x)
                let out <- C.slash(C.Right, mode, t, inner)
                return D.Some(out)
            C.Left =>
                let inner <- C.slash(C.Right, mode, t, x)
                let out <- C.slash(C.Left, mode, t, inner)
                return D.Some(out)
    else
        return D.None
```

The type checker establishes only the signatures of these operations. The conditions stated above are checked on the finite cases of the [conformance tests](examples/conformance.qvr.md) and on the example in this module. The [derivation tests](examples/derivations.qvr.md#restricting-a-rule-instance) show a chart vetoing particular instances of its rules. For the same rules stated as chart schemata, see the [root module](../ccg.qvr.md) and the [modal signatures](modal.qvr.md).

## References

- Vijay-Shanker, K., & Weir, D. J. (1994). The equivalence of four extensions of context-free grammars. *Mathematical Systems Theory*, 27(6), 511–546. [doi:10.1007/BF01191624](https://doi.org/10.1007/BF01191624)

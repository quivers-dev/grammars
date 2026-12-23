---
title: "Operations on categories"
description: "States composition, substitution, D, and type raising as partial functions on categories, parameterized by degree, direction, and mode."
---

A grammar writer may need to know whether a particular rule applies to a particular pair of categories and, if so, what category it derives. A [chart](../ccg.qvr.md) settles this for every pair of adjacent constituents at once, under the rule instances that its signature fixes in advance. A chart checks a single step of its own rules with `Certificate.check_step`. Comparing two formulations of a rule, or replaying a derivation against restrictions supplied at run time, calls for each rule as a partial function on categories that takes its degree, its direction and the grammar's restrictions as arguments.

This module defines those functions for composition, substitution, the D combinator and type raising. Each returns `None` when the rule does not apply, so a caller can distinguish a derivable category from a blocked step. The operations work over the categories of [`categorial`](https://github.com/quivers-dev/grammars/blob/main/packages/categorial/src/categorial.qvr.md), with plain slashes or with slashes that bear one of the four [modes](modal.qvr.md). They do not consult the meanings assigned to the premises, which the [semantic operations](semantics.qvr.md#applying-a-rule-directly-to-terms) compute separately. All of them are pure, and the only failure they report is `None`.

## Harmonic and crossed steps

A composition is harmonic or crossed according to how its transferred slashes relate to the primary slash, and a grammar may admit one kind and exclude the other. A value of `Crossing` states which kinds a grammar admits for a particular step: `Both`, `HarmonicOnly` or `CrossedOnly`. At degree one the classification is unambiguous. At higher degrees it depends on which transferred slashes are inspected. In combining $X/Y$ with $(Y/Z)\backslash W$, the slash taking $Z$ points in the same direction as the primary slash, while the slash taking $W$ points in the opposite direction ([Kuhlmann, Koller, & Satta, 2010, §4.3](https://aclanthology.org/P10-1055/)).

A value of `Spine` selects one of three ways to resolve the classification. Let $e_1, \ldots, e_n$ be the directions of the transferred slashes from the innermost outward, and let $d$ be the direction of the primary slash.

- `Innermost` classifies the step as crossed just in case $e_1 \ne d$. The example is harmonic, because the slash taking $Z$ agrees with the primary slash.
- `AnyOpposite` classifies the step as crossed just in case $e_k \ne d$ for some $k$. The example is crossed, because the slash taking $W$ points the other way.
- `Uniform` classifies as `Innermost` does and also requires $e_1 = \cdots = e_n$. It excludes the example.

The [category tests](examples/conformance.qvr.md#three-readings-of-a-mixed-spine) apply all three policies to this pair of premises.

## Targets and arities

Two measures of a category recur in statements of restrictions on rules. The *target* of a category is the category reached by following the result of each slash, and its *arity* is the number of slashes on that path:

$$\mathrm{tgt}(A) = A, \qquad \mathrm{tgt}(X|Y) = \mathrm{tgt}(X), \qquad \mathrm{ar}(A) = 0, \qquad \mathrm{ar}(X|Y) = \mathrm{ar}(X) + 1.$$

Each argument contributes one to the arity regardless of how many arguments it takes in turn, so $S/(S\backslash NP)$ has arity one. A rule can restrict the targets it admits, as the grammars of [Vijay-Shanker and Weir (1994)](https://doi.org/10.1007/BF01191624) do, and a bound on arity limits the set of categories that a grammar can derive.

The fence below defines `Spine` and `Crossing` and exports `target` and `arity`. Both functions are total: on a category that is not a slash, `target` returns the category itself and `arity` returns zero.

```qvr
# The operations on categories can be checked independently of the meanings
# assigned to the premises.
import categorial as C
import ccg.permissions as M
import std.data as D

#! A grammar specifies which of the transferred slashes determine whether
#! composition is harmonic or crossed.
export family Spine : Type deriving (Eq, Show)
    constructor Uniform : Spine
    constructor Innermost : Spine
    constructor AnyOpposite : Spine

export family Crossing : Type deriving (Eq, Show)
    constructor Both : Crossing
    constructor HarmonicOnly : Crossing
    constructor CrossedOnly : Crossing

define accepts(choice : Crossing, crossed : Bool) : Bool !{} =
    case choice
        Both =>
            return true
        HarmonicOnly =>
            return not crossed
        CrossedOnly =>
            return crossed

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

## Composition

To test a composition of degree $n$ in direction $d$, `compose` removes the outermost $n$ arguments of the secondary functor and checks that what remains is compatible with the category sought by the primary. Restoring those arguments to the primary's result preserves their order, their directions and the modes of all but the innermost slash:

$$\mathrm{B}^n_d\big(X|_d Y,\ (\cdots(Y'|_{e_1} Z_1)\cdots)|_{e_n} Z_n\big) = (\cdots(X|_{e_1} Z_1)\cdots)|_{e_n} Z_n \qquad \text{if } Y \text{ and } Y' \text{ unify.}$$

Compatibility is [unification](https://en.wikipedia.org/wiki/Unification_(computer_science)) of the feature bundles at the atoms of the two categories, as `categorial.matches` defines it. A primary seeking a noun phrase unspecified for number thus accepts a secondary whose result is singular.

The arguments of `compose` are the direction $d$, the degree $n$, the grammar's `Spine` and `Crossing`, and the primary and secondary categories, in that order. The primary comes first whether the rule is forward or backward. The operation returns `None` in five cases: (i) the primary is not a slash pointing in direction $d$; (ii) $n$ is negative; (iii) the secondary has fewer than $n$ arguments; (iv) the `Crossing` excludes the classification that the `Spine` assigns; or (v) the modes of the primary slash and the innermost transferred slash do not jointly [license](permissions.qvr.md#the-test-on-one-pair) the step. When they do, the innermost slash of the result bears the mode of the rule. At degree zero the operation reduces to application, which requires only a known mode on the primary slash and ignores the `Spine` and the `Crossing`.

The [chart](../ccg.qvr.md#mixed-directions) instantiates mixed combinations through degree three, whereas `compose` takes the degree as an argument. The [conformance tests](examples/conformance.qvr.md#degree-and-arity) compose at degree four.

```qvr
#! In B^n, the innermost transferred slash participates in the mode check and
#! each remaining slash retains its original mode. At degree zero, B^n
#! reduces to application.
export define compose(d : C.Direction, n : Int, spine : Spine, choice : Crossing, primary : C.Category, secondary : C.Category) : D.Option[C.Category] !{} =
    let parts <- C.unslash(primary)
    case parts
        D.Some((side, mode, x, y)) =>
            let oriented <- C.Direction.eq(side, d)
            if not oriented || n < 0 then
                return D.None
            else
                if n == 0 then
                    let allowed <- M.known(mode)
                    let matches <- C.matches(y, secondary)
                    if allowed && matches then
                        return D.Some(x)
                    else
                        return D.None
                else
                    let out <- transfer(d, mode, x, y, secondary, n, spine, choice, false, false)
                    return out
        D.None =>
            return D.None
where
    define transfer(direction : C.Direction, p : C.Mode, x : C.Category, y : C.Category, c : C.Category, remaining : Int, strategy : Spine, allow : Crossing, parallel : Bool, opposite : Bool) : D.Option[C.Category] !{} =
        let parts <- C.unslash(c)
        case parts
            D.None =>
                return D.None
            D.Some((e, q, base, z)) =>
                let same <- C.Direction.eq(direction, e)
                let aligned = parallel || same
                let reversed = opposite || not same
                if remaining > 1 then
                    let result <- transfer(direction, p, x, y, base, remaining - 1, strategy, allow, aligned, reversed)
                    case result
                        D.Some(inner) =>
                            let out <- C.slash(e, q, inner, z)
                            return D.Some(out)
                        D.None =>
                            return D.None
                else
                    let uniform <- Spine.eq(strategy, Uniform)
                    let any <- Spine.eq(strategy, AnyOpposite)
                    let crossing = not same || (any && reversed)
                    let permitted <- accepts(allow, crossing)
                    let matches <- C.matches(y, base)
                    if (uniform && aligned && reversed) || not permitted || not matches then
                        return D.None
                    else
                        let admitted <- M.result_mode(p, q, crossing)
                        case admitted
                            D.Some(m) =>
                                let out <- C.slash(e, m, x, z)
                                return D.Some(out)
                            D.None =>
                                return D.None
```

## Substitution and D

In substitution, the primary $(X|_d Y)|_e Z$ and the secondary $Y'|_e W$ seek their last argument on the same side $e$, and the inner slash of the primary points in the direction $d$ of the rule. The two occurrences of the shared argument can differ in how fully they specify its features. As long as the two specifications are compatible, the result bears their unification:

$$\mathrm{S}_d\big((X|_d Y)|_e Z,\ Y'|_e W\big) = X|_e (Z \sqcup W) \qquad \text{if } Y \text{ and } Y' \text{ unify and } Z \sqcup W \text{ exists.}$$

The step is harmonic if $e = d$ and crossed otherwise, and `substitute` returns `None` when the `Crossing` it receives excludes that kind. With marked slashes, the primary's outer slash must license the step both with the secondary slash and with the primary's inner slash, and the result retains the mode of the primary's outer slash, as in the [modal variant](modal.qvr.md#modal-substitution).

In D, the primary $X|_d(Y|_i Z)$ combines with a secondary $Y'|_e W$ to give $X|_e(W|_i Z)$. The outer slash of the result takes its direction from the secondary, and the embedded slash keeps the direction it has in the argument of the primary. `lifted` generalizes the rule to an embedded functor with $n \ge 1$ arguments, and `distribute` is the case $n = 1$:

$$\mathrm{D}^n_d\big(X|_d((\cdots(Y|_{i_n} Z_n)\cdots)|_{i_1} Z_1),\ Y'|_e W\big) = X|_e((\cdots(W|_{i_n} Z_n)\cdots)|_{i_1} Z_1).$$

The secondary slash must license one step with the outer slash of the primary and one with each embedded slash, where a step is crossed if the two slashes it compares differ in direction. Each slash of the result bears the mode of its own step. If the steps require different permissions, only a secondary slash that admits both will do. `lifted` returns `None` when $n < 1$, when the primary slash does not point in direction $d$, when the primary's argument has fewer than $n$ slashes, when $Y$ and $Y'$ do not match, or when one of these steps is not licensed.

To check the restrictions on substitution and D, the [category tests](examples/conformance.qvr.md#sharing-and-embedding) change a single direction or mode while keeping the other parts of the premises fixed.

```qvr
#! Both occurrences of the shared argument must unify, and the slashes taking
#! them must point in the same direction.
export define substitute(d : C.Direction, choice : Crossing, primary : C.Category, secondary : C.Category) : D.Option[C.Category] !{} =
    let f <- C.unslash(primary)
    let g <- C.unslash(secondary)
    case (f, g)
        (D.Some((e, p, xy, z)), D.Some((other, q, y, w))) =>
            let inner <- C.unslash(xy)
            let same <- C.Direction.eq(e, other)
            let harmonic <- C.Direction.eq(d, e)
            let permitted <- accepts(choice, not harmonic)
            let shared <- C.unify(z, w)
            case (inner, shared)
                (D.Some((side, r, x, arg)), D.Some(u)) =>
                    let oriented <- C.Direction.eq(side, d)
                    let matches <- C.matches(arg, y)
                    let outer <- M.result_mode(p, q, not harmonic)
                    let inside <- M.result_mode(p, r, not harmonic)
                    case (outer, inside)
                        (D.Some(_), D.Some(_)) if permitted && same && oriented && matches =>
                            let out <- C.slash(e, p, x, u)
                            return D.Some(out)
                        _ =>
                            return D.None
                _ =>
                    return D.None
        _ =>
            return D.None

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

The fence below defines `raise_to`.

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

The type checker establishes only the signatures of these operations. The conditions stated above are checked on the finite cases of the [conformance tests](examples/conformance.qvr.md) and on the example in this module. The [proof checker](licensing.qvr.md#the-four-conditions) calls the operations with the `Crossing` returned by a grammar's permission function, and the [derivation tests](examples/derivations.qvr.md#restricting-a-rule-instance) show a grammar vetoing particular instances. For the same rules stated as chart schemata, see the [root module](../ccg.qvr.md) and the [modal signatures](modal.qvr.md).

## References

- Kuhlmann, M., Koller, A., & Satta, G. (2010). The importance of rule restrictions in CCG. *Proceedings of the 48th Annual Meeting of the Association for Computational Linguistics*, 534–543. [aclanthology.org/P10-1055](https://aclanthology.org/P10-1055/)
- Vijay-Shanker, K., & Weir, D. J. (1994). The equivalence of four extensions of context-free grammars. *Mathematical Systems Theory*, 27(6), 511–546. [doi:10.1007/BF01191624](https://doi.org/10.1007/BF01191624)

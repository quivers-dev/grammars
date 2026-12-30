---
title: "Unifying categories"
description: "Unifies categories whose atoms bear feature bundles, explains a failed unification by a path and a reason, and tests compatibility."
---

When the atoms of a category bear features, a functor combines with an argument whose category is compatible with the one it seeks and need not be identical to it. This module defines the unification of such categories, a diagnostic that reports where and why a unification fails, and two tests of compatibility built on unification. [`categorial`](../categorial.qvr.md) exports it.

## Unification

Unifying an `NP` whose number is left unspecified with a singular `NP` yields a
singular `NP`. More generally, two categories unify just in case they are built
from the same connectives and the feature bundles on corresponding atoms are
consistent, in which case the result contains the information in both.

To make this precise, treat a bundle $\phi$ as a finite partial function from
attributes to values and an atom $p$ as the featured atom $p[\varnothing]$. Two
bundles are *consistent* if they agree on every attribute for which both are
defined, and the unification $\phi \sqcup \psi$ of two consistent bundles is
their union. The definition in (3) extends $\sqcup$ to categories, where $\circ$
ranges over the binary connectives, each taken with its direction and mode, and
$\triangle$ ranges over the two unary operators, each taken with its mode.

$$
\begin{aligned}
p[\phi] \sqcup p[\psi] &= p[\phi \sqcup \psi] \\
(X_1 \circ X_2) \sqcup (Y_1 \circ Y_2) &= (X_1 \sqcup Y_1) \circ (X_2 \sqcup Y_2) \\
\triangle X \sqcup \triangle Y &= \triangle (X \sqcup Y) \\
I \sqcup I &= I
\end{aligned}
\tag{3}
$$

In every other case, $X \sqcup Y$ is undefined, and it is undefined whenever
the right-hand side of a clause in (3) is. This operation is a least upper
bound. Say that $X$ *subsumes* $Y$ when the two have the same connectives and
each bundle in $X$ is contained in the corresponding bundle in $Y$. Then
$X \sqcup Y$ is the most general category that both $X$ and $Y$ subsume, and it
is undefined exactly when no category is subsumed by both. Under the opposite
convention, wherein the more specific category is the lower one, the same
operation is a meet.

Categories contain no variables, and so (3) constrains each pair of
corresponding atoms separately. Specifying that the argument of `NP / NP` is
singular thus leaves the number of the result open, since the two occurrences
of `NP` are independent. To require that they agree in number, use [a feature
structure in which they share a
value](unification.qvr.md).

`unify` returns `Some` of $X \sqcup Y$ where (3) is defined and `None`
otherwise. It discards the diagnostic of
[`explain_unification`](#explaining-a-mismatch), and so the two interfaces
cannot disagree about which pairs unify. A bundle that assigns two values to
one attribute is a list of features but not a partial function, and `unify`
returns `None` whenever either argument contains one. The documented example
checks two successes and one failure for each of five kinds of difference: direction,
feature value, the mode of a product, the choice of additive connective, and
the choice of unary operator.

```qvr
import std.data as D
import grammar.features as F
import categorial.category as K
open K

define nominal(c : Category) : D.Option[String * F.Bundle] !{} =
    case c
        Atom(x) =>
            return D.Some((x, F.Empty))
        Featured(x, f) =>
            let fields <- features(f)
            return D.Some((x, fields))
        Forward(_, _, _) =>
            return D.None
        Backward(_, _, _) =>
            return D.None
        Tensor(_, _, _) =>
            return D.None
        Diamond(_, _) =>
            return D.None
        Boxed(_, _) =>
            return D.None
        One =>
            return D.None
        Meet(_, _) =>
            return D.None
        Join(_, _) =>
            return D.None

#! Unify the feature bundles at corresponding leaves, requiring the modes on
#! corresponding connectives to agree.
#! example "atomic agreement inside a slash":
#!     expect unify(Forward(Plain, Atom("S"), Atom("N")), Forward(Plain, Atom("S"), Featured("N", Last("case", "acc")))) == D.Some(Forward(Plain, Atom("S"), Featured("N", Last("case", "acc"))))
#!     expect not matches(Backward(Plain, Atom("A"), Atom("B")), Forward(Plain, Atom("A"), Atom("B")))
#!     expect not matches(Featured("N", Last("n", "sg")), Featured("N", Last("n", "pl")))
#!     expect not matches(Tensor(Restricted("x"), One, One), Tensor(Plain, One, One))
#!     expect not matches(Meet(One, One), Join(One, One))
#!     expect not matches(Diamond(Plain, One), Boxed(Plain, One))
#!     expect unify(Boxed(Plain, Tensor(Plain, One, Atom("N"))), Boxed(Plain, Tensor(Plain, One, Atom("N")))) == D.Some(Boxed(Plain, Tensor(Plain, One, Atom("N"))))
export define unify(left : Category, right : Category) : D.Option[Category] !{} =
    let result <- explain_unification(left, right)
    D.result_to_option[Mismatch, Category](result)
```

## Explaining a mismatch

When two categories fail to unify, a grammar writer needs to know where they
differ and in what respect. A position in a category is identified with a path
from its root, that is, a sequence over `FirstChild`, `SecondChild`, and
`UnaryChild`. A slash has its result under `FirstChild` and its argument under
`SecondChild`. For a product or additive connective, these indices follow the
order of its operands. The body of a unary operator is under `UnaryChild`.

`explain_unification` returns either $X \sqcup Y$ or a path $\pi$ paired with
the reason that the components of $X$ and $Y$ at $\pi$ are incompatible. There
are five such reasons: (i) the two components are headed by different
connectives; (ii) both are slashes that differ in direction; (iii) both are
slashes of the same direction, both products, or both instances of the same
unary operator, and they differ in mode; (iv) both are atoms with different
names; and (v) both are atoms with the same name whose bundles do not unify,
whether because they conflict with each other or because one of them is
inconsistent by itself. When two slashes differ in both direction and mode,
the direction is reported.

At a binary connective, the operator is checked before its operands and the
first operand is visited before the second. The reported path is thus the first
position, in a preorder traversal of the two categories, at which (3) is
undefined, including when the two categories differ in several places.

A potential worry about this diagnostic is that a single position may
misrepresent a failure with several causes. This worry is warranted for
unification over terms with variables ([Robinson,
1965](https://doi.org/10.1145/321250.321253)), where a failure can arise from
the interaction of bindings made at distinct positions. But since the clauses in
(3) share no information across positions, $X \sqcup Y$ is defined just in case
every pair of corresponding components is compatible, and so each incompatible
position is by itself sufficient for the failure. The first mismatch does not
indicate how many others there are, though, since repairing it may reveal a
second.

The [diagnostic examples](examples/diagnostics.qvr.md) test one
instance of each of the five reasons, with the path at which it is reported.
The documented examples of `explain_unification` check the precedence of direction over mode and the preorder choice among several mismatches. They also check that an inconsistent bundle against an empty one is reported as a `FeatureConflict`, and that unary operators and products with different modes are reported as a `ModeMismatch`.

The block below first defines the three families of the diagnostic. A
`Component` is one step of a path, an `Incompatibility` is one of the five
reasons with the two components that disagree, and a `Mismatch` pairs a path
with a reason through its constructor `At`.

```qvr
export family Component : Type deriving (Eq, Show)
    constructor FirstChild : Component
    constructor SecondChild : Component
    constructor UnaryChild : Component

export family Incompatibility : Type deriving (Eq, Show)
    constructor ConnectiveMismatch : Category, Category -> Incompatibility
    constructor DirectionMismatch : Direction, Direction -> Incompatibility
    constructor ModeMismatch : Mode, Mode -> Incompatibility
    constructor AtomMismatch : String, String -> Incompatibility
    constructor FeatureConflict : F.Bundle, F.Bundle -> Incompatibility

export family Mismatch : Type deriving (Eq, Show)
    constructor At : D.List[Component], Incompatibility -> Mismatch

define rejected(backward : D.List[Component], reason : Incompatibility) : D.Result[Mismatch, Category] !{} =
    let path <- D.reverse[Component](backward)
    return D.Err(At(path, reason))

define different_binary(op : Binary, other : Binary, left : Category, right : Category) : Incompatibility !{} =
    case (op, other)
        (Divide(d, m), Divide(e, n)) =>
            let same <- Direction.eq(d, e)
            if same then
                return ModeMismatch(m, n)
            else
                return DirectionMismatch(d, e)
        (Multiply(m), Multiply(n)) =>
            return ModeMismatch(m, n)
        _ =>
            return ConnectiveMismatch(left, right)

define unify_at(left : Category, right : Category, backward : D.List[Component]) : D.Result[Mismatch, Category] !{} =
    case (left, right)
        (One, One) =>
            return D.Ok(One)
        (Diamond(m, x), Diamond(n, y)) =>
            unify_unary(m, n, x, y, true, backward)
        (Boxed(m, x), Boxed(n, y)) =>
            unify_unary(m, n, x, y, false, backward)
        _ =>
            let lhs <- binary(left)
            let rhs <- binary(right)
            case (lhs, rhs)
                (D.Some((op, a, b)), D.Some((other, c, d))) =>
                    let same <- Binary.eq(op, other)
                    if same then
                        let ac <- unify_at(a, c, D.Cons(FirstChild, backward))
                        case ac
                            D.Err(mismatch) =>
                                return D.Err(mismatch)
                            D.Ok(x) =>
                                let bd <- unify_at(b, d, D.Cons(SecondChild, backward))
                                case bd
                                    D.Err(mismatch) =>
                                        return D.Err(mismatch)
                                    D.Ok(y) =>
                                        let combined <- rebuild(op, x, y)
                                        return D.Ok(combined)
                    else
                        let cause <- different_binary(op, other, left, right)
                        rejected(backward, cause)
                _ =>
                    let a <- nominal(left)
                    let b <- nominal(right)
                    case (a, b)
                        (D.Some((x, f)), D.Some((y, g))) =>
                            if x == y then
                                let fields <- F.unify(f, g)
                                case fields
                                    D.Some(h) =>
                                        let unified <- featured(x, h)
                                        return D.Ok(unified)
                                    D.None =>
                                        rejected(backward, FeatureConflict(f, g))
                            else
                                rejected(backward, AtomMismatch(x, y))
                        _ =>
                            rejected(backward, ConnectiveMismatch(left, right))

define unify_unary(m : Mode, n : Mode, x : Category, y : Category, diamond : Bool, backward : D.List[Component]) : D.Result[Mismatch, Category] !{} =
    let same <- Mode.eq(m, n)
    if same then
        let inner <- unify_at(x, y, D.Cons(UnaryChild, backward))
        case inner
            D.Ok(c) =>
                if diamond then
                    return D.Ok(Diamond(m, c))
                else
                    return D.Ok(Boxed(m, c))
            D.Err(mismatch) =>
                return D.Err(mismatch)
    else
        rejected(backward, ModeMismatch(m, n))

#! example "the reported position and reason":
#!     expect explain_unification(Forward(Plain, Atom("S"), Atom("N")), Backward(Restricted("m"), Atom("S"), Atom("N"))) == D.Err(At(D.Nil, DirectionMismatch(Right, Left)))
#!     expect explain_unification(Forward(Plain, Atom("A"), Atom("B")), Forward(Plain, Atom("X"), Atom("Y"))) == D.Err(At(D.Cons(FirstChild, D.Nil), AtomMismatch("A", "X")))
#!     expect explain_unification(Featured("N", Feature("n", "sg", Last("n", "pl"))), Atom("N")) == D.Err(At(D.Nil, FeatureConflict(F.Feature("n", "sg", F.Feature("n", "pl", F.Empty)), F.Empty)))
#!     expect explain_unification(Diamond(Restricted("a"), Atom("N")), Diamond(Restricted("b"), Atom("N"))) == D.Err(At(D.Nil, ModeMismatch(Restricted("a"), Restricted("b"))))
#!     expect explain_unification(Boxed(Plain, Atom("N")), Boxed(Restricted("b"), Atom("N"))) == D.Err(At(D.Nil, ModeMismatch(Plain, Restricted("b"))))
#!     expect explain_unification(Tensor(Restricted("a"), One, One), Tensor(Restricted("b"), One, One)) == D.Err(At(D.Nil, ModeMismatch(Restricted("a"), Restricted("b"))))
#!     expect explain_unification(Tensor(Restricted("x"), One, One), Tensor(Plain, One, One)) == D.Err(At(D.Nil, ModeMismatch(Restricted("x"), Plain)))
export define explain_unification(left : Category, right : Category) : D.Result[Mismatch, Category] !{} =
    unify_at(left, right, D.Nil)
```

## Testing compatibility

Unifying a category with itself checks whether any of its bundles assigns two
values to one attribute. If the unification succeeds, `canonical` returns the
resulting category, in which each bundle is sorted by attribute without repetitions. Since $X \sqcup X$ contains
exactly the information in $X$, `canonical` is idempotent wherever it is
defined. `matches` returns only whether two categories unify.

```qvr
#! Check the consistency of the feature bundles and put each one in its
#! canonical form.
#! example "canonical forms":
#!     expect canonical(Featured("N", Feature("p", "3", Last("n", "sg")))) == D.Some(Featured("N", Feature("n", "sg", Last("p", "3"))))
#!     expect canonical(Featured("N", Feature("n", "sg", Last("n", "sg")))) == D.Some(Featured("N", Last("n", "sg")))
#!     expect canonical(Featured("N", Feature("n", "sg", Last("n", "pl")))) == D.None
#!     expect canonical(Forward(Plain, Atom("S"), Featured("N", Feature("p", "3", Last("n", "sg"))))) == D.Some(Forward(Plain, Atom("S"), Featured("N", Feature("n", "sg", Last("p", "3")))))
#!     expect canonical(Forward(Plain, Atom("S"), Featured("N", Feature("n", "sg", Last("p", "3"))))) == D.Some(Forward(Plain, Atom("S"), Featured("N", Feature("n", "sg", Last("p", "3")))))
#!     expect canonical(Tensor(Plain, Diamond(Restricted("i"), One), Atom("N"))) == D.Some(Tensor(Plain, Diamond(Restricted("i"), One), Atom("N")))
export define canonical(c : Category) : D.Option[Category] !{} =
    let result <- unify(c, c)
    return result

export define matches(left : Category, right : Category) : Bool !{} =
    let merged <- unify(left, right)
    let ok <- D.is_some[Category](merged)
    return ok
```

## References

- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)

---
title: "Categories and their connectives"
description: "Defines categories with slashes, products, unary operators, and additive connectives, and decomposes and rebuilds them uniformly."
---

A categorial grammar assigns each expression a category that records what the expression combines with and what results. This module defines the categories, with slashes, products, unary operators and additive connectives, and the operations that build them, take them apart and rebuild them uniformly. [`categorial`](../categorial.qvr.md) exports it.

## Categories

Let $\mathcal{A}$ be a set of atomic categories and let a *mode* $m$ be either
plain or a name $i$. The categories over $\mathcal{A}$ are given by the grammar
in (1), where $p \in \mathcal{A}$ and $\phi$ is a [feature
bundle](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar/features.qvr.md),
that is, a finite assignment of values to attributes.

$$
X, Y \quad ::= \quad p \mid p[\phi] \mid X /_m Y \mid X \backslash_m Y \mid X \bullet_m Y \mid I \mid \Diamond_m X \mid \Box_m X \mid X \wedge Y \mid X \vee Y \tag{1}
$$

In both $X / Y$ and $X \backslash Y$, the result $X$ is written before the
argument $Y$, in the mathematics as in the constructors. An expression of
category $X / Y$ thus takes a $Y$ on its right to yield an $X$, and one of
category $X \backslash Y$ takes a $Y$ on its left to yield an $X$. The
[notation declarations](notation.qvr.md) also provide a notation in
which the argument of the backward slash is written first.

The remaining connectives are those of the Lambek calculus and its extensions:
(i) the product $X \bullet Y$ and its unit $I$ ([Lambek,
1958](https://doi.org/10.1080/00029890.1958.11989160)); (ii) the additive
conjunction $X \wedge Y$ and disjunction $X \vee Y$ ([Kanazawa,
1992](https://doi.org/10.1007/BF00171695)); and (iii) the unary operators
$\Diamond_m X$ and $\Box_m X$, which along with the modes on the binary
connectives make up the multimodal systems that [Moortgat
(1997)](https://doi.org/10.1016/B978-044481714-3/50005-9) surveys. A mode
distinguishes, for instance, a slash that admits composition from one restricted
to application ([Baldridge & Kruijff,
2003](https://doi.org/10.3115/1067807.1067836)).

Table 1 pairs each constructor with the notation in (1). A plain slash or
product has a constructor of its own, and so a category with a plain connective
can be written in two ways: `Over(X, Y)` and `Forward(Plain, X, Y)` both stand
for $X / Y$. The operations below build the former and treat the two alike,
though the derived equality of `Category` distinguishes them.

| Constructor | Category |
|---|---|
| `Atom(p)` | $p$ |
| `Featured(p, f)` | $p[\phi]$ |
| `Over(X, Y)`, `Forward(m, X, Y)` | $X / Y$, $X /_m Y$ |
| `Under(X, Y)`, `Backward(m, X, Y)` | $X \backslash Y$, $X \backslash_m Y$ |
| `Times(X, Y)`, `Tensor(m, X, Y)` | $X \bullet Y$, $X \bullet_m Y$ |
| `One` | $I$ |
| `Diamond(m, X)`, `Boxed(m, X)` | $\Diamond_m X$, $\Box_m X$ |
| `Meet(X, Y)`, `Join(X, Y)` | $X \wedge Y$, $X \vee Y$ |

The block below declares `Mode` and `Category` with the constructors of Table 1.
The type checker establishes only that a value is built from these
constructors. Nothing restricts the strings that name atoms and modes, and a
feature bundle may be inconsistent until [`canonical`](compatibility.qvr.md#testing-compatibility)
has checked it.

```qvr
import std.data as D
import grammar.features as F

#! Use `Plain` for an unmarked connective and `Restricted` to name its mode.
export family Mode : Type deriving (Eq, Ord, Show)
    constructor Plain : Mode
    constructor Restricted : String -> Mode

#! Represent `X / Y` as `Over(X, Y)`, `X \ Y` as `Under(X, Y)`, and the product
#! of `X` and `Y` as `Times(X, Y)`.
#! example "a transitive verb":
#!     expect Over(Under(Atom("S"), Atom("NP")), Atom("NP")) == Over(Under(Atom("S"), Atom("NP")), Atom("NP"))
#!     expect not (Over(Atom("S"), Atom("NP")) == Under(Atom("S"), Atom("NP")))
export family Category : Type deriving (Eq, Ord, Show)
    constructor Atom : String -> Category
    constructor Over : Category * Category -> Category
    constructor Under : Category * Category -> Category
    constructor Times : Category * Category -> Category
    constructor Featured : String * F.Bundle -> Category
    constructor Forward : Mode * Category * Category -> Category
    constructor Backward : Mode * Category * Category -> Category
    constructor Diamond : Mode * Category -> Category
    constructor Boxed : Mode * Category -> Category
    constructor Tensor : Mode * Category * Category -> Category
    constructor One : Category
    constructor Meet : Category * Category -> Category
    constructor Join : Category * Category -> Category
```

## Slashes and their arguments

Three questions arise about a category headed by a slash, such as that of a
verb phrase: (i) what category of expression it combines with; (ii) on which
side it takes that expression; and (iii) what category the resulting expression
has. `unslash` returns all three, along with the mode, and it returns `None` for
a category that is not headed by a slash.

`slash` builds a category from these four components, and it is inverse to
`unslash` up to the choice of constructor for a plain slash. For a direction
$d$, mode $m$, and categories $X$ and $Y$,

$$
\mathrm{unslash}(\mathrm{slash}(d, m, X, Y)) = (d, m, X, Y),
$$

while `slash` applied to the components of `Forward(Plain, X, Y)` returns
`Over(X, Y)`. Both operations are total and have no effects. The documented
example checks one instance of each clause that it mentions, and the equation
above is otherwise read off the two definitions by cases. The [structural
measures](structure.qvr.md) iterate `unslash` to list every argument
that a functor seeks.

```qvr
#! The direction specifies where the argument occurs relative to the functor.
export family Direction : Type deriving (Eq, Ord, Show)
    constructor Right : Direction
    constructor Left : Direction

#! Pass the result before the argument in either direction. For a plain slash,
#! `slash` returns `Over` or `Under`.
#! example "direction and mode":
#!     expect slash(Left, Plain, Atom("S"), Atom("N")) == Under(Atom("S"), Atom("N"))
#!     expect unslash(Over(Atom("S"), Atom("N"))) == D.Some((Right, Plain, Atom("S"), Atom("N")))
#!     expect unslash(Backward(Restricted("i"), Atom("S"), Atom("N"))) == D.Some((Left, Restricted("i"), Atom("S"), Atom("N")))
export define slash(direction : Direction, mode : Mode, result : Category, argument : Category) : Category !{} =
    case (direction, mode)
        (Right, Plain) =>
            return Over(result, argument)
        (Left, Plain) =>
            return Under(result, argument)
        (Right, _) =>
            return Forward(mode, result, argument)
        (Left, _) =>
            return Backward(mode, result, argument)

export define unslash(category : Category) : D.Option[Direction * Mode * Category * Category] !{} =
    case category
        Over(x, y) =>
            return D.Some((Right, Plain, x, y))
        Under(x, y) =>
            return D.Some((Left, Plain, x, y))
        Forward(m, x, y) =>
            return D.Some((Right, m, x, y))
        Backward(m, x, y) =>
            return D.Some((Left, m, x, y))
        _ =>
            return D.None
```

## Products

The order of the factors in a product matters even though neither factor takes
the other as its argument, since this order relates the product to the two
slashes. In the calculus of [Lambek
(1958)](https://doi.org/10.1080/00029890.1958.11989160), derivability $\le$
satisfies the residuation laws in (2), which make the categories a
[residuated](https://ncatlab.org/nlab/show/residuated+lattice) ordered
structure.

$$
A \bullet B \le C \iff A \le C / B \iff B \le C \backslash A \tag{2}
$$

In a multimodal system, (2) holds separately for each mode, with $\bullet_m$,
$/_m$, and $\backslash_m$ in place of the plain connectives. A grammar might
thus permit the two factors of a product bearing one mode to be exchanged while
requiring that their order be preserved in a product bearing another ([Moortgat,
1997](https://doi.org/10.1016/B978-044481714-3/50005-9)).

This module does not itself define $\le$, and so no declaration in it proves an
instance of (2). The laws are the standard against which the rules for
[application](rules.qvr.md#selecting-the-directions-of-application),
[composition](rules.qvr.md#composition), and [products](rules.qvr.md#currying-a-product) are stated
below, and each grammar chooses which of their consequences to admit.

`product` and `unproduct` are the counterparts of `slash` and `unslash`.
`product` returns `Times` for the plain mode and `Tensor` for a named one, and
`unproduct` returns the mode and the two factors of either constructor, in
order, or `None` for any other category.

```qvr
export define product(mode : Mode, left : Category, right : Category) : Category !{} =
    case mode
        Plain =>
            return Times(left, right)
        Restricted(_) =>
            return Tensor(mode, left, right)

export define unproduct(category : Category) : D.Option[Mode * Category * Category] !{} =
    case category
        Times(x, y) =>
            return D.Some((Plain, x, y))
        Tensor(m, x, y) =>
            return D.Some((m, x, y))
        _ =>
            return D.None
```

## Decomposing and rebuilding a category

For two categories headed by a slash to unify, the slashes must agree in
direction and mode. Whether the arguments unify and whether the results unify
are then independent questions. `binary` and `rebuild` decompose a category in
this way and reconstruct it after unification, and they do so uniformly across
the binary connectives.

A value of `Binary` identifies a binary connective apart from its operands: a
slash with its direction and mode, a product with its mode, or one of the two
additive connectives. For every category $X$ headed by a binary connective, if
`binary` returns the connective $\circ$ and the operands $X_1$ and $X_2$, then
$\mathrm{rebuild}(\circ, X_1, X_2)$ is $X$ with a plain connective at its root
written in its own constructor. The operands of a slash are its result and its
argument, in that order. `binary` returns `None` for an atom, the unit, and a
category headed by a unary operator.

```qvr
export family Binary : Type deriving (Eq)
    constructor Divide : Direction * Mode -> Binary
    constructor Multiply : Mode -> Binary
    constructor Both : Binary
    constructor Either : Binary

export define binary(c : Category) : D.Option[Binary * Category * Category] !{} =
    let division <- unslash(c)
    case division
        D.Some((d, m, x, y)) =>
            return D.Some((Divide(d, m), x, y))
        D.None =>
            let pair <- unproduct(c)
            case pair
                D.Some((m, x, y)) =>
                    return D.Some((Multiply(m), x, y))
                D.None =>
                    case c
                        Meet(a, b) =>
                            return D.Some((Both, a, b))
                        Join(a, b) =>
                            return D.Some((Either, a, b))
                        _ =>
                            return D.None

export define rebuild(op : Binary, a : Category, b : Category) : Category !{} =
    case op
        Divide(d, m) =>
            let c <- slash(d, m, a, b)
            return c
        Multiply(m) =>
            let c <- product(m, a, b)
            return c
        Both =>
            return Meet(a, b)
        Either =>
            return Join(a, b)
```

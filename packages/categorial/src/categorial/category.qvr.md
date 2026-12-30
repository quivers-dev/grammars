---
title: "Categories and their connectives"
description: "Defines categories with slashes, products, unary operators, and additive connectives, and decomposes and rebuilds them uniformly."
---

A categorial grammar assigns each expression a category that records what the expression combines with and what results. This module defines the categories, with slashes, products, unary operators and additive connectives, and the operations that build them, take them apart and rebuild them uniformly. [`categorial`](../categorial.qvr.md) exports it.

## Categories

Let $\mathcal{A}$ be a set of atomic categories and let a *mode* $m$ be either
plain or a name $i$. The categories over $\mathcal{A}$ are given by the grammar
in (1), where $p \in \mathcal{A}$ and $\phi$ is a [feature
bundle](../../../grammar/src/grammar/features.qvr.md),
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

Table 1 pairs each constructor with the notation in (1). Each connective has
one constructor, and a plain connective is the constructor at the mode
`Plain`: `Forward(Plain, X, Y)` stands for $X / Y$.

| Constructor | Category |
|---|---|
| `Atom(p)` | $p$ |
| `Featured(p, f)` | $p[\phi]$ |
| `Forward(m, X, Y)` | $X /_m Y$ |
| `Backward(m, X, Y)` | $X \backslash_m Y$ |
| `Tensor(m, X, Y)` | $X \bullet_m Y$ |
| `One` | $I$ |
| `Diamond(m, X)`, `Boxed(m, X)` | $\Diamond_m X$, $\Box_m X$ |
| `Meet(X, Y)`, `Join(X, Y)` | $X \wedge Y$, $X \vee Y$ |

The block below declares the categories as the object language `Categories`,
whose sorts `Category` and `Mode` have the constructors of Table 1 and whose
atoms, attributes, values and mode names are `Name` data. The feature bundle of
a featured atom is a term of the sort `Bundle`, built from `Last` and
`Feature`. The block derives the folds of `Category` and `Bundle` and names the
sorts, and the [notations](notation.qvr.md) write the terms of `Categories`.
The type checker establishes only that a value is built from these
constructors. Nothing restricts the strings that name atoms and modes, and a
feature bundle may be inconsistent until [`canonical`](compatibility.qvr.md#testing-compatibility)
has checked it.

```qvr
import std.data as D
import grammar.features as F

# A `Bundle` holds at least one pair, so `Atom(p)` is the only term for an atom
# without features and every `Featured(p, f)` bears a feature. This is a choice
# of representation, not an equation `Featured(p, Empty) = Atom(p)`: the
# modules compare categories by structural equality, with `==` and with the
# generated `Categories.Category.eq`, and an equation would make that equality
# distinguish two terms for one category unless every comparison normalized
# first. With the representation, structural equality is the equality of
# categories, and `featured` builds the one term from a bundle of
# `grammar.features`.

#! Use `Plain` for an unmarked connective and `Restricted` to name its mode.
#! Represent `X / Y` as `Forward(Plain, X, Y)`, `X \ Y` as
#! `Backward(Plain, X, Y)`, and the product of `X` and `Y` as
#! `Tensor(Plain, X, Y)`.
#! example "a transitive verb":
#!     expect Forward(Plain, Backward(Plain, Atom("S"), Atom("NP")), Atom("NP")) == Forward(Plain, Backward(Plain, Atom("S"), Atom("NP")), Atom("NP"))
#!     expect not (Forward(Plain, Atom("S"), Atom("NP")) == Backward(Plain, Atom("S"), Atom("NP")))
export syntax Categories
    sorts
        Category : object
        Bundle : object
        Mode : object
        Name : data
    constructors
        Plain : Mode
        Restricted : Name -> Mode
        Last : Name, Name -> Bundle
        Feature : Name, Name, Bundle -> Bundle
        Atom : Name -> Category
        Featured : Name, Bundle -> Category
        Forward : Mode, Category, Category -> Category
        Backward : Mode, Category, Category -> Category
        Tensor : Mode, Category, Category -> Category
        Diamond : Mode, Category -> Category
        Boxed : Mode, Category -> Category
        One : Category
        Meet : Category, Category -> Category
        Join : Category, Category -> Category

deriving (Fold) for Categories.Category

deriving (Fold) for Categories.Bundle

export family Category : Type = Categories.Category

export family Bundle : Type = Categories.Bundle

export family Mode : Type = Categories.Mode
```

## Feature bundles

A bundle of a featured atom is a nonempty bundle of
[`grammar.features`](../../../grammar/src/grammar/features.qvr.md).
`features` reads a bundle of a category as a bundle of `grammar.features`,
whose unification the [compatibility module](compatibility.qvr.md) uses,
`bundle` reads it back and returns `D.None` for the empty bundle, and
`featured` builds an atom from a name and a bundle of `grammar.features`. The
tests check that the two folds are inverse on bundles of one and three pairs
and that `featured` gives `Atom` for the empty bundle.

```qvr
export define features(b : Bundle) : F.Bundle !{} =
    Categories.Bundle.fold[F.Bundle](last, feature, b)
where
    define last(pair : String * String) : F.Bundle !{} =
        let (key, value) = pair
        return F.Feature(key, value, F.Empty)
    define feature(fields : String * String * F.Bundle) : F.Bundle !{} =
        let (key, value, rest) = fields
        return F.Feature(key, value, rest)

export define bundle(b : F.Bundle) : D.Option[Bundle] !{} =
    F.Features.Bundle.fold[D.Option[Bundle]](empty, feature, b)
where
    define empty(nothing : Unit) : D.Option[Bundle] !{} =
        return D.None
    define feature(fields : String * String * D.Option[Bundle]) : D.Option[Bundle] !{} =
        let (key, value, rest) = fields
        case rest
            D.None =>
                return D.Some(Last(key, value))
            D.Some(more) =>
                return D.Some(Feature(key, value, more))

export define featured(name : String, b : F.Bundle) : Category !{} =
    let read <- bundle(b)
    case read
        D.None =>
            return Atom(name)
        D.Some(f) =>
            return Featured(name, f)

test "the two readings of a bundle are inverse" =
    let three = Feature("p", "3", Feature("n", "sg", Last("p", "1")))
    expect bundle(features(Last("n", "pl"))) == D.Some(Last("n", "pl"))
    expect bundle(features(three)) == D.Some(three)
    expect features(three) == F.Feature("p", "3", F.Feature("n", "sg", F.Feature("p", "1", F.Empty)))
    expect bundle(F.Empty) == D.None
    expect features(Last("n", "pl")) == F.Feature("n", "pl", F.Empty)
    expect not (features(Last("n", "sg")) == F.Feature("n", "pl", F.Empty))

test "an atom without features has one representation" =
    expect featured("N", F.Empty) == Atom("N")
    expect featured("N", F.Feature("n", "sg", F.Empty)) == Featured("N", Last("n", "sg"))
    expect featured("N", F.Feature("p", "3", F.Feature("n", "sg", F.Empty))) == Featured("N", Feature("p", "3", Last("n", "sg")))
```

## Slashes and their arguments

Three questions arise about a category headed by a slash, such as that of a
verb phrase: (i) what category of expression it combines with; (ii) on which
side it takes that expression; and (iii) what category the resulting expression
has. `unslash` returns all three, along with the mode, and it returns `None` for
a category that is not headed by a slash. The side is a `Direction`, which is
`Right` for a forward slash and `Left` for a backward one.

`slash` builds a category from these four components, and it is inverse to
`unslash`. For a direction $d$, mode $m$, and categories $X$ and $Y$,

$$
\mathrm{unslash}(\mathrm{slash}(d, m, X, Y)) = (d, m, X, Y),
$$

and `slash` applied to the components of a slash returns that slash. Both operations are total and have no effects. The documented
example checks one instance of each clause that it mentions, and the equation
above is otherwise read off the two definitions by cases. The [structural
measures](structure.qvr.md) use `unslash` to list every argument
that a functor seeks.

```qvr
#! The direction specifies where the argument occurs relative to the functor.
export family Direction : Type deriving (Eq, Ord, Show)
    constructor Right : Direction
    constructor Left : Direction

#! Pass the result before the argument in either direction.
#! example "direction and mode":
#!     expect slash(Left, Plain, Atom("S"), Atom("N")) == Backward(Plain, Atom("S"), Atom("N"))
#!     expect unslash(Forward(Plain, Atom("S"), Atom("N"))) == D.Some((Right, Plain, Atom("S"), Atom("N")))
#!     expect unslash(Tensor(Plain, Atom("S"), Atom("N"))) == D.None
#!     expect unslash(Backward(Restricted("i"), Atom("S"), Atom("N"))) == D.Some((Left, Restricted("i"), Atom("S"), Atom("N")))
export define slash(direction : Direction, mode : Mode, result : Category, argument : Category) : Category !{} =
    case direction
        Right =>
            return Forward(mode, result, argument)
        Left =>
            return Backward(mode, result, argument)

export define unslash(category : Category) : D.Option[Direction * Mode * Category * Category] !{} =
    case category
        Forward(m, x, y) =>
            return D.Some((Right, m, x, y))
        Backward(m, x, y) =>
            return D.Some((Left, m, x, y))
        Atom(_) =>
            return D.None
        Featured(_, _) =>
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
`product` returns `Tensor` at the given mode, and `unproduct` returns the mode
and the two factors of a product, in order, or `None` for any other category.

```qvr
export define product(mode : Mode, left : Category, right : Category) : Category !{} =
    return Tensor(mode, left, right)

export define unproduct(category : Category) : D.Option[Mode * Category * Category] !{} =
    case category
        Tensor(m, x, y) =>
            return D.Some((m, x, y))
        Atom(_) =>
            return D.None
        Featured(_, _) =>
            return D.None
        Forward(_, _, _) =>
            return D.None
        Backward(_, _, _) =>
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
$\mathrm{rebuild}(\circ, X_1, X_2)$ is $X$. The operands of a slash are its result and its
argument, in that order. `binary` returns `None` for an atom, the unit, and a
category headed by a unary operator.

```qvr
export family Binary : Type deriving (Eq)
    constructor Divide : Direction, Mode -> Binary
    constructor Multiply : Mode -> Binary
    constructor Both : Binary
    constructor Either : Binary

export define binary(c : Category) : D.Option[Binary * Category * Category] !{} =
    case c
        Forward(m, x, y) =>
            return D.Some((Divide(Right, m), x, y))
        Backward(m, x, y) =>
            return D.Some((Divide(Left, m), x, y))
        Tensor(m, x, y) =>
            return D.Some((Multiply(m), x, y))
        Meet(a, b) =>
            return D.Some((Both, a, b))
        Join(a, b) =>
            return D.Some((Either, a, b))
        Atom(_) =>
            return D.None
        Featured(_, _) =>
            return D.None
        Diamond(_, _) =>
            return D.None
        Boxed(_, _) =>
            return D.None
        One =>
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

## References

- Baldridge, J., & Kruijff, G.-J. M. (2003). Multi-modal combinatory categorial grammar. *Proceedings of the 10th Conference of the European Chapter of the Association for Computational Linguistics*, 211–218. [doi:10.3115/1067807.1067836](https://doi.org/10.3115/1067807.1067836)
- Kanazawa, M. (1992). The Lambek calculus enriched with additional connectives. *Journal of Logic, Language and Information*, 1(2), 141–171. [doi:10.1007/BF00171695](https://doi.org/10.1007/BF00171695)
- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154–170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
- Moortgat, M. (1997). Categorial type logics. In J. van Benthem & A. ter Meulen (Eds.), *Handbook of logic and language* (pp. 93–177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)

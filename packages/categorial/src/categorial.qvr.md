---
title: "Categorial grammars"
description: "Defines categories with slashes, products, and modalities, their unification with diagnostics, and deduction signatures for grammars to extend."
---

In a [categorial grammar](https://en.wikipedia.org/wiki/Categorial_grammar), the
category of an expression records which expressions it combines with and what
results. In the bidirectional notation of [Bar-Hillel
(1953)](https://doi.org/10.2307/410452), a transitive verb like *likes* is
assigned a category that seeks a noun phrase on its right and then one on its
left, and [Lambek (1958)](https://doi.org/10.1080/00029890.1958.11989160) shows
that categories of this kind form a calculus in which the two slashes are the
residuals of a product. Consider two grammars that assign *likes* the same
category. Both might allow us to combine *likes* with *Sandy* to form a verb
phrase, but only one might allow us to combine *likes* with an expression that
still requires an argument. Where in the grammar do we state this difference?

We distinguish (i) the categories we can assign to expressions from (ii) the
rules by which we can derive an expression of one category from expressions of
other categories. This module provides the first as a datatype with operations
for building, decomposing, and unifying categories, and it provides the second
as [deduction
signatures](https://quivers.dev/reference/qvr/composable-deductions/) that a
grammar can extend with its own atomic categories and lexical entries. The
[application example](categorial/examples/application.qvr.md) changes the rule
inventory while holding the lexicon fixed.

We begin with the categories and the operations that take them apart: slashes,
products, and a uniform view of the binary connectives. We then define the
unification of categories whose atoms bear features, along with a diagnostic
that locates the cause of a failure. The remaining sections relate categories
to chart items and state the rules for application, harmonic composition,
products, and modalities.

## Categories

Let $\mathcal{A}$ be a set of atomic categories and let a *mode* $m$ be either
plain or a name $i$. The categories over $\mathcal{A}$ are given by the grammar
in (1), where $p \in \mathcal{A}$ and $\phi$ is a [feature
bundle](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar/features.qvr.md),
that is, a finite assignment of values to attributes.

$$
X, Y \quad ::= \quad p \mid p[\phi] \mid X /_m Y \mid X \backslash_m Y \mid X \bullet_m Y \mid I \mid \Diamond_m X \mid \Box_m X \mid X \wedge Y \mid X \vee Y \tag{1}
$$

For both $X / Y$ and $X \backslash Y$, we write the result $X$ before the
argument $Y$, in the mathematics as in the constructors. An expression of
category $X / Y$ thus takes a $Y$ on its right to yield an $X$, and one of
category $X \backslash Y$ takes a $Y$ on its left to yield an $X$. The
[notation declarations](categorial/notation.qvr.md) allow us to vary the order
in which we write the argument and result of the backward slash.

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
for $X / Y$. The operations below build the former and treat the two alike.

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

```qvr
import std.data as D
import grammar as G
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

Given a verb phrase, we might ask (i) what category of expression it combines
with, (ii) on which side it takes that expression, and (iii) what category the
resulting expression has. We can recover all three pieces of information, along
with the mode, by applying `unslash` to the category of the verb phrase.

The operation `slash` builds a category from these four components, and it is
inverse to `unslash` up to the choice of constructor for a plain slash. For a
direction $d$, mode $m$, and categories $X$ and $Y$,

$$
\mathrm{unslash}(\mathrm{slash}(d, m, X, Y)) = (d, m, X, Y),
$$

while `slash` applied to the components of `Forward(Plain, X, Y)` returns
`Over(X, Y)`. The [structural measures](categorial/structure.qvr.md) iterate
`unslash` to list every argument a functor seeks.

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
thus allow us to exchange the two factors of a product bearing one mode while
requiring that we preserve their order in a product bearing another ([Moortgat,
1997](https://doi.org/10.1016/B978-044481714-3/50005-9)). This module does not
itself define $\le$. The laws in (2) are the standard against which we state the
rules for [application](#selecting-the-directions-of-application),
[composition](#composition), and [products](#currying-a-product) below, and each
grammar chooses which of their consequences to admit.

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
direction and mode. We can then ask independently whether the arguments unify
and whether the results unify. The operations `binary` and `rebuild` allow us to
decompose a category in this way and reconstruct it after unification,
generalizing across the binary connectives.

A value of `Binary` names a binary connective apart from its operands: a slash
with its direction and mode, a product with its mode, or one of the two
additive connectives. For every category $X$ headed by a binary connective, if
`binary` returns the connective $\circ$ and the operands $X_1$ and $X_2$, then
$\mathrm{rebuild}(\circ, X_1, X_2)$ is $X$ with a plain connective at its root
written in its own constructor. The operands of a slash are its result and its
argument, in that order.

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

## Unification

Suppose we unify an `NP` whose number we have left unspecified with a singular
`NP`. The result is a singular `NP`. More generally, two categories unify just
in case they are built from the same connectives and the feature bundles on
corresponding atoms are consistent, in which case the result carries the
information in both.

To make this precise, we treat a bundle $\phi$ as a finite partial function
from attributes to values and an atom $p$ as the featured atom $p[\varnothing]$.
Two bundles are *consistent* if they agree on every attribute for which both
are defined, and the unification $\phi \sqcup \psi$ of two consistent bundles is
their union. We extend $\sqcup$ to categories as in (3), where $\circ$ ranges
over the binary connectives, each taken with its direction and mode, and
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
bound. If we say that $X$ *subsumes* $Y$ when the two have the same connectives
and each bundle in $X$ is contained in the corresponding bundle in $Y$, then
$X \sqcup Y$ is the most general category that both $X$ and $Y$ subsume, and it
is undefined exactly when no category is subsumed by both. Under the opposite
convention, wherein the more specific category is the lower one, the same
operation is a meet.

Categories contain no variables, and so (3) constrains each pair of
corresponding atoms separately. Specifying that the argument of
`NP / NP` is singular thus leaves the number of the result open, since the two
occurrences of `NP` are independent. To require that they agree in number,
we can use [a feature structure in which they share a
value](categorial/unification.qvr.md).

```qvr
define nominal(c : Category) : D.Option[String * F.Bundle] !{} =
    case c
        Atom(x) =>
            return D.Some((x, F.Empty))
        Featured(x, f) =>
            return D.Some((x, f))
        _ =>
            return D.None

#! Unify the feature bundles at corresponding leaves, requiring the modes on
#! corresponding connectives to agree.
#! example "atomic agreement inside a slash":
#!     expect unify(Forward(Plain, Atom("S"), Atom("N")), Over(Atom("S"), Featured("N", F.Feature("case", "acc", F.Empty)))) == D.Some(Over(Atom("S"), Featured("N", F.Feature("case", "acc", F.Empty))))
#!     expect not matches(Under(Atom("A"), Atom("B")), Over(Atom("A"), Atom("B")))
#!     expect not matches(Featured("N", F.Feature("n", "sg", F.Empty)), Featured("N", F.Feature("n", "pl", F.Empty)))
#!     expect not matches(Tensor(Restricted("x"), One, One), Times(One, One))
#!     expect not matches(Meet(One, One), Join(One, One))
#!     expect not matches(Diamond(Plain, One), Boxed(Plain, One))
#!     expect unify(Boxed(Plain, Tensor(Plain, One, Atom("N"))), Boxed(Plain, Times(One, Atom("N")))) == D.Some(Boxed(Plain, Times(One, Atom("N"))))
export define unify(left : Category, right : Category) : D.Option[Category] !{} =
    let result <- explain_unification(left, right)
    D.result_to_option[Mismatch, Category](result)
```

## Explaining a mismatch

When two categories fail to unify, we would like to know where they differ and
in what respect. We identify a position in a category with a path from its
root, that is, a sequence over `FirstChild`, `SecondChild`, and `UnaryChild`. A
slash has its result under `FirstChild` and its argument under `SecondChild`.
For a product or additive connective, these indices follow the order of its
operands. The body of a unary operator is under `UnaryChild`.

`explain_unification` returns either $X \sqcup Y$ or a path $\pi$ paired with
the reason the components of $X$ and $Y$ at $\pi$ are incompatible. There are
five such reasons: (i) the two components are headed by different connectives;
(ii) both are slashes that differ in direction; (iii) both are slashes of the
same direction, both products, or both instances of the same unary operator,
and they differ in mode; (iv) both are atoms with different names; and (v) both
are atoms with the same name whose bundles are inconsistent. When two slashes
differ in both direction and mode, we report the direction.

At a binary connective, we check the operator before its operands and visit the
first operand before the second. The path we report is thus the first position,
in a preorder traversal of the two categories, at which (3) is undefined,
including when the two categories differ in several places.

A potential worry about this diagnostic is that a single position may
misrepresent a failure with several causes. This worry is warranted for
unification over terms with variables ([Robinson,
1965](https://doi.org/10.1145/321250.321253)), where a failure can arise from
the interaction of bindings made at distinct positions. But since the clauses in
(3) share no information across positions, $X \sqcup Y$ is defined just in case
every pair of corresponding components is compatible, and so each incompatible
position is by itself sufficient for the failure. The first mismatch does not
tell us how many others there are, though, since repairing it may reveal a
second. See the [failed argument
examples](categorial/examples/diagnostics.qvr.md).

```qvr
export family Component : Type deriving (Eq, Show)
    constructor FirstChild : Component
    constructor SecondChild : Component
    constructor UnaryChild : Component

export family Incompatibility : Type deriving (Eq, Show)
    constructor ConnectiveMismatch : Category * Category -> Incompatibility
    constructor DirectionMismatch : Direction * Direction -> Incompatibility
    constructor ModeMismatch : Mode * Mode -> Incompatibility
    constructor AtomMismatch : String * String -> Incompatibility
    constructor FeatureConflict : F.Bundle * F.Bundle -> Incompatibility

export family Mismatch : Type deriving (Eq, Show)
    constructor At : D.List[Component] * Incompatibility -> Mismatch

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
                                    D.Some(F.Empty) =>
                                        return D.Ok(Atom(x))
                                    D.Some(h) =>
                                        return D.Ok(Featured(x, h))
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

export define explain_unification(left : Category, right : Category) : D.Result[Mismatch, Category] !{} =
    unify_at(left, right, D.Nil)
```

## Testing compatibility

We can check whether a category imposes incompatible requirements on any of its
features by unifying it with itself. If this succeeds, `canonical` returns the
resulting category, in which each plain connective is written in its own
constructor and each bundle is sorted by attribute without repetitions. Since
$X \sqcup X$ carries exactly the information in $X$, `canonical` is idempotent
wherever it is defined. When we need only to know whether two categories unify,
we can use `matches`.

```qvr
#! Check the consistency of the feature bundles and put each plain connective in
#! its canonical form.
export define canonical(c : Category) : D.Option[Category] !{} =
    let result <- unify(c, c)
    return result

export define matches(left : Category, right : Category) : Bool !{} =
    let merged <- unify(left, right)
    let ok <- D.is_some[Category](merged)
    return ok
```

## Quoting a chart item

A deduction derives chart items of the form `span(I, J, X)`, which we write
$[i, j] : X$: the expression between positions $i$ and $j$ has category $X$.
The chart might contain several noun phrases occupying different intervals. If
we want to compare their categories, we can quote each item as the value of
`Category` corresponding to `X`. This quotation, which we write $q$, is
defined by (4). It depends on how we interpret the atoms and connectives in `X`
but is independent of where the noun phrase occurs.

$$
q([i, j] : X) = q(X), \qquad
q(\mathrm{Fwd}(X, Y)) = q(X) / q(Y), \qquad
q(\mathrm{Bwd}(X, Y)) = q(X) \backslash q(Y), \qquad
q(\mathrm{S}) = \mathrm{S} \tag{4}
$$

Each clause is a [morphism
clause](https://quivers.dev/reference/qvr/meta-and-deriving/) built with the
quotation operations of
[`grammar`](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar.qvr.md).
A grammar adds one clause for each atomic category it declares, using `atom`
or `atoms`.

```qvr
export meta define atom(constructor : String, label : String) : MorphClause !{} =
    G.quote_atom("Atom", constructor, label)

export meta define atoms(owner : String, labels : Seq[String]) : Seq[MorphClause] !{} =
    G.quote_atoms("Atom", owner, labels)

#! Quote `S` as an atom, `Fwd` and `Bwd` as slashes, and a span as its category.
meta define categorial_quote : Morph !{} =
    let s <- atom("G.Chart.S", "S")
    let fwd = MorphClause("Categorial.Fwd", ValueCall("Over", SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil))))
    let bwd = MorphClause("Categorial.Bwd", ValueCall("Under", SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil))))
    let span = MorphClause("G.Chart.span", ValueVar("arg2"))
    return Morph(SeqCons(s, SeqCons(fwd, SeqCons(bwd, SeqCons(span, SeqNil)))))
```

## Building a deduction

We can refer to a particular slash in a rule by writing `Fwd` or `Bwd` in the
pattern. When a rule generalizes across the two directions, we can instead let
an index range over `Dir`. A deduction that extends `Reified` inherits the
quotation clauses above and can add a clause for each atom it introduces.

```qvr
#! A functor headed by `Fwd` takes its argument on the right and one headed by
#! `Bwd` takes its argument on the left.
export index Dir = Fwd | Bwd

#! Add the two slash constructors to the chart signature.
export deduction signature Categorial
    extends G.Chart
    atoms Fwd, Bwd

#! Quote chart items as values of `Category`.
export deduction signature Reified deriving (Quote[Category via categorial_quote])
    extends Categorial
```

## Selecting the directions of application

In *the dog*, the determiner precedes its argument. In *Kim sleeps*, the verb
follows its argument. The two rules of application in (5) cover these cases.
Both require the two expressions to be adjacent, as indicated by the shared
endpoint $k$.

$$
\frac{[i, k] : X / Y \qquad [k, j] : Y}{[i, j] : X}
\qquad\qquad
\frac{[i, k] : Y \qquad [k, j] : X \backslash Y}{[i, j] : X} \tag{5}
$$

Application is the form [modus ponens](https://en.wikipedia.org/wiki/Modus_ponens)
takes when implication is sensitive to order. Both rules follow from (2):
instantiating $A \le C / B$ as $X / Y \le X / Y$ gives
$(X / Y) \bullet Y \le X$, and instantiating $B \le C \backslash A$ as
$X \backslash Y \le X \backslash Y$ gives $Y \bullet (X \backslash Y) \le X$. A
grammar with only these two rules is a basic categorial grammar of the kind
that [Bar-Hillel (1953)](https://doi.org/10.2307/410452) describes. We can see what each rule
contributes by [varying which of the two a grammar
inherits](categorial/examples/application.qvr.md).

```qvr
export deduction signature ForwardApplication
    extends Categorial
    rule forward_application : span(I, K, Fwd(X, Y)), span(K, J, Y) |- span(I, J, X)

export deduction signature BackwardApplication
    extends Categorial
    rule backward_application : span(I, K, Y), span(K, J, Bwd(X, Y)) |- span(I, J, X)

export deduction signature Application
    extends ForwardApplication, BackwardApplication
```

## Composition

If an expression of category $X / Y$ combines with one of category $Y / Z$, we
obtain an expression of category $X / Z$. More generally, the second expression
might require $n$ arguments to yield a $Y$. In forward harmonic composition,
each of those arguments must occur on the right. In backward harmonic
composition, each must occur on the left (see [Eisner, 1996,
§2](https://doi.org/10.3115/981863.981874)). The two rules are given in (6).

$$
\frac{[i, k] : X / Y \qquad [k, j] : (\cdots(Y / Z_1) \cdots) / Z_n}{[i, j] : (\cdots(X / Z_1) \cdots) / Z_n}
\qquad
\frac{[i, k] : (\cdots(Y \backslash Z_1) \cdots) \backslash Z_n \qquad [k, j] : X \backslash Y}{[i, j] : (\cdots(X \backslash Z_1) \cdots) \backslash Z_n} \tag{6}
$$

The number $n$ is the *degree* of the composition, and (6) at $n = 0$ is (5).
We include degrees one through three here. Because every slash in (6) has the
direction of the principal functor, both rules preserve the order of the
expressions involved, and each follows from (2) given that the product is
associative. The preservation of order distinguishes harmonic composition
from the crossed composition rules that
[`ccg`](https://github.com/quivers-dev/grammars/tree/main/packages/ccg) adds.

```qvr
#! To admit harmonic composition only up to degree `k`, write `extends
#! HarmonicComposition[n <= k]`.
export deduction signature HarmonicComposition
    extends Application
    rule forward_harmonic[n : Nat, e : Dir] : span(I, K, Fwd(X, Y)), span(K, J, Y |e Z ... n) |- span(I, J, X |e Z ... n)
    rule backward_harmonic[n : Nat, e : Dir] : span(I, K, Y |e Z ... n), span(K, J, Bwd(X, Y)) |- span(I, J, X |e Z ... n)
    rules forward_harmonic[n <= 3, e in {Fwd}] where n > 0, backward_harmonic[n <= 3, e in {Bwd}] where n > 0
```

## Currying a product

A functor that takes $A \bullet B$ on its right encounters $A$ first. If it
takes the same product on its left, $B$ is adjacent to the functor, and the
result of combining with $B$ must still take $A$ to its left. This difference
accounts for the order of the arguments in the two
[currying](https://en.wikipedia.org/wiki/Currying) rules, which appear in (7)
after the rule that forms a product from adjacent constituents.

$$
\frac{[i, k] : A \qquad [k, j] : B}{[i, j] : A \bullet B}
\qquad
\frac{[i, j] : X / (A \bullet B)}{[i, j] : (X / B) / A}
\qquad
\frac{[i, j] : X \backslash (A \bullet B)}{[i, j] : (X \backslash A) \backslash B} \tag{7}
$$

To see that the forward rule is sound with respect to (2), note that
$X / (A \bullet B) \le (X / B) / A$ holds just in case
$((X / (A \bullet B)) \bullet A) \bullet B \le X$, which follows from
application once the product is reassociated. The backward rule is the mirror
image. Since quotation must interpret the product constructor `Tns`, a
deduction that both extends `Product` and quotes its chart items includes
`product_clause` among its clauses.

```qvr
#! Form a product from adjacent constituents. In result-first notation the two
#! currying rules take `C/(A*B)` to `(C/B)/A` and `C\(A*B)` to `(C\A)\B`,
#! respectively.
export deduction signature Product
    extends Categorial
    atoms Tns
    rule product_introduction : span(I, K, A), span(K, J, B) |- span(I, J, Tns(A, B))
    rule curry_forward : span(I, J, Fwd(X, Tns(A, B))) |- span(I, J, Fwd(Fwd(X, B), A))
    rule curry_backward : span(I, J, Bwd(X, Tns(A, B))) |- span(I, J, Bwd(Bwd(X, A), B))

#! Quote `Tns(A, B)` as `Times(A, B)`.
export meta define product_clause : MorphClause !{} =
    return MorphClause("Product.Tns", ValueCall("Times", SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil))))
```

## Modalities

Two grammars might distinguish the same modes but differ in which of those modes
admit composition. A deduction extending `Modalities` inherits the constructors
for marking categories: `ModeFwd` and `ModeBwd` for slashes that bear a mode,
and `Dia` and `Box` for the unary operators. In the systems that [Moortgat
(1997)](https://doi.org/10.1016/B978-044481714-3/50005-9) surveys, the unary
operators are themselves a residuated pair, with $\Diamond_m A \le B$ just in
case $A \le \Box_m B$. But this signature states no rules, and so the rules of
the extending deduction determine which combinations each marking licenses.

```qvr
export deduction signature Modalities
    extends Categorial
    atoms Dia, Box, ModeFwd, ModeBwd
```

The categories and signatures above are the common ground of the packages that
extend them:
[`ccg`](https://github.com/quivers-dev/grammars/tree/main/packages/ccg) adds the
combinators of combinatory categorial grammar, and
[`tlg`](https://github.com/quivers-dev/grammars/tree/main/packages/tlg) adds the
logical and structural rules of type-logical grammar. Within this package,
[`categorial.notation`](categorial/notation.qvr.md) provides two conventions for
writing categories, [`categorial.structure`](categorial/structure.qvr.md)
measures their argument structure, and
[`categorial.unification`](categorial/unification.qvr.md) uses feature
structures to relate the argument and result of a functor, allowing a modifier,
for instance, to agree in number with the noun it modifies.

## References

- Baldridge, J., & Kruijff, G.-J. M. (2003). Multi-modal combinatory categorial grammar. *Proceedings of the 10th Conference of the European Chapter of the Association for Computational Linguistics*, 211–218. [doi:10.3115/1067807.1067836](https://doi.org/10.3115/1067807.1067836)
- Bar-Hillel, Y. (1953). A quasi-arithmetical notation for syntactic description. *Language*, 29(1), 47–58. [doi:10.2307/410452](https://doi.org/10.2307/410452)
- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Kanazawa, M. (1992). The Lambek calculus enriched with additional connectives. *Journal of Logic, Language and Information*, 1(2), 141–171. [doi:10.1007/BF00171695](https://doi.org/10.1007/BF00171695)
- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154–170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
- Moortgat, M. (1997). Categorial type logics. In J. van Benthem & A. ter Meulen (Eds.), *Handbook of logic and language* (pp. 93–177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)
- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)

## Package references

The works below are cited in the modules and examples of this package. Each entry is followed by the places that cite it.

- Baldridge, J., & Kruijff, G.-J. M. (2003). Multi-modal combinatory categorial grammar. *Proceedings of the 10th Conference of the European Chapter of the Association for Computational Linguistics*, 211–218. [doi:10.3115/1067807.1067836](https://doi.org/10.3115/1067807.1067836)
  Cited in [`categorial`](categorial.qvr.md).

- Bar-Hillel, Y. (1953). A quasi-arithmetical notation for syntactic description. *Language*, 29(1), 47–58. [doi:10.2307/410452](https://doi.org/10.2307/410452)
  Cited in [README](../README.md), [`categorial`](categorial.qvr.md).

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
  Cited in [`categorial`](categorial.qvr.md), [`categorial.notation`](categorial/notation.qvr.md).

- Goodman, J. (1999). Semiring parsing. *Computational Linguistics*, 25(4), 573–606. [aclanthology.org/J99-4004](https://aclanthology.org/J99-4004/)
  Cited in [the application example](categorial/examples/application.qvr.md).

- Kanazawa, M. (1992). The Lambek calculus enriched with additional connectives. *Journal of Logic, Language and Information*, 1(2), 141–171. [doi:10.1007/BF00171695](https://doi.org/10.1007/BF00171695)
  Cited in [`categorial`](categorial.qvr.md), [`categorial.structure`](categorial/structure.qvr.md).

- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154–170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
  Cited in [README](../README.md), [`categorial`](categorial.qvr.md), [`categorial.notation`](categorial/notation.qvr.md), [the lambek example](categorial/examples/lambek.qvr.md).

- Moortgat, M. (1997). Categorial type logics. In J. van Benthem & A. ter Meulen (Eds.), *Handbook of logic and language* (pp. 93–177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)
  Cited in [README](../README.md), [`categorial`](categorial.qvr.md).

- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)
  Cited in [`categorial`](categorial.qvr.md), [`categorial.unification`](categorial/unification.qvr.md).

- Steedman, M. (2000). *The syntactic process*. MIT Press. [doi:10.7551/mitpress/6591.001.0001](https://doi.org/10.7551/mitpress/6591.001.0001)
  Cited in [README](../README.md).

- Uszkoreit, H. (1986). Categorial unification grammars. *Coling 1986 Volume 1: The 11th International Conference on Computational Linguistics*, 187–194. [doi:10.3115/991365.991422](https://doi.org/10.3115/991365.991422)
  Cited in [`categorial.unification`](categorial/unification.qvr.md), [the conformance example](categorial/examples/conformance.qvr.md).

- van Benthem, J. (1991). *Language in action: Categories, lambdas and dynamic logic* (Studies in Logic and the Foundations of Mathematics, Vol. 130). North-Holland. [doi:10.1016/S0049-237X(09)X7024-2](https://doi.org/10.1016/S0049-237X%2809%29X7024-2)
  Cited in [`categorial.structure`](categorial/structure.qvr.md).

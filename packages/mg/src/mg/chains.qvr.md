---
title: "Chains, selection, and movement"
description: "Merge and Move as functions on tuples of chains, with a Rules record fixing argument order, locality, and extraction."
---

The original definition of a
[minimalist grammar](https://en.wikipedia.org/wiki/Minimalist_grammar) builds
trees: Merge joins two trees, and Move raises a subtree to the root
([Stabler, 1997](https://doi.org/10.1007/BFb0052152)). Most of each tree is
inert once it has been built, since later steps can see only the features of
its head and of the subtrees that still have to move.
[Stabler & Keenan (2003)](https://doi.org/10.1016/S0304-3975(01)00351-6) thus
replace the tree with a tuple of *chains*, each pairing a string with the
features it has yet to check, and restate Merge and Move as inference rules
over such tuples.

This module defines the values of that formulation: features and lexical
items, expressions of type `Expression`, and the `Rules` record that sets the
conditions that differ across proposals in the literature: (i) which side of a
selector an argument occupies; (ii) how many chains may compete for one
licensor; (iii) whether a specifier or adjunct is transparent to extraction;
and (iv) whether head movement, covert movement, and rightward movement are
available. [`mg.locality`](locality.qvr.md) states the conditions on stores,
and [`mg.operations`](operations.qvr.md) states Merge and Move as functions
that return `D.None` when their licensing conditions fail. To fix a lexicon and
the rules for an entire proof, use the
[derivation interpreter](derivations.qvr.md).

## Features and lexical items

A minimalist grammar is a tuple $G = (\Sigma, B, \mathrm{Lex}, c)$ of a
vocabulary $\Sigma$, a finite set $B$ of base features, a finite lexicon
$\mathrm{Lex}$, and a start category $c \in B$. Each $f \in B$ gives rise to
four *syntactic features*: the category $f$, the selector ${=}f$, the licensor
${+}f$, and the licensee ${-}f$. A lexical item pairs a string with a feature
sequence of the form

$$
\gamma \in \{{=}f, {+}f : f \in B\}^{*} \cdot B \cdot \{{-}f : f \in B\}^{*},
$$

that is, the selectors and licensors that the item checks as a head, then its
category, then the licensees that its maximal projection checks by moving.

The two families below split this sequence at the category. A `Stack` is the
positive part and ends in `Cat(f, tail)`, and a `Tail` is the sequence of
licensees that follows the category. Thus the lexical item
$\textit{who} :: d\ {-}\mathit{wh}$ has the stack
`Cat("d", Lce("wh", End))`, and the head ${=}d\ {+}\mathit{wh}\ c$ has the
stack `Sel(ByStatus, Separate, "d", Lic(Overt, "wh", Cat("c", End)))`. The
[feature notation](notation.qvr.md) writes such stacks in a form close to the first of each pair.

The remaining constructors extend this core. On a selector, `Side` fixes the
direction of selection and `Incorporation` requests head movement; on a
licensor, `Strength` distinguishes overt from covert checking. `Valued`,
`Temporary`, and `Cycle` are licensors that record a value on the chain they
check or leave its licensee in place (see
[case valuation](operations.qvr.md#case-valuation)). `All` and `Repeat` are the persistent
licensor and licensee of [dependency interpretation](dependencies.qvr.md);
`Adj` and `Deferred` belong to [adjunction](adjunction.qvr.md); `Seek` and
`Pivot` to [Third Merge](third.qvr.md); `Hypothesis` to
[missing expressions](hypotheses.qvr.md); and `Annotated` and `Specified` carry
the [subcategories](selection.qvr.md) of a feature.

```qvr
import std.data as D
import mg.selection as P

export family Side : Type deriving (Eq)
    constructor ByStatus : Side
    constructor OnLeft : Side
    constructor OnRight : Side

export family Incorporation : Type deriving (Eq)
    constructor Separate : Incorporation
    constructor Prefix : Incorporation
    constructor Suffix : Incorporation

export family Strength : Type deriving (Eq)
    constructor Overt : Strength
    constructor Covert : Strength

export family Tail : Type deriving (Eq)
    constructor End : Tail
    constructor Lce : String * Tail -> Tail
    constructor Extrapose : String -> Tail
    constructor Repeat : String * Tail -> Tail
    constructor Specified : P.Marks * Tail -> Tail
    constructor Hypothesis : String * Tail * Tail -> Tail
    constructor Dotted : String * String * Tail -> Tail
    constructor Checked : String * D.Option[String] * Tail -> Tail

export family Stack : Type deriving (Eq)
    constructor Sel : Side * Incorporation * String * Stack -> Stack
    constructor Lic : Strength * String * Stack -> Stack
    constructor Valued : String * String * Stack -> Stack
    constructor Temporary : String * String * Stack -> Stack
    constructor Cycle : String * Stack -> Stack
    constructor All : String * Stack -> Stack
    constructor Cat : String * Tail -> Stack
    constructor Adj : Side * String * Tail -> Stack
    constructor Deferred : Stack -> Stack
    constructor Seek : String * Stack -> Stack
    constructor Pivot : String * Tail -> Stack
    constructor Annotated : P.Marks * Stack -> Stack
```

## Expressions

An *expression* is a head chain together with the chains that are waiting to
move. Following Stabler & Keenan, we write

$$
\langle s \cdot \gamma,\ \alpha_1, \ldots, \alpha_k \rangle,
\qquad \alpha_i = t_i : \delta_i,
$$

where $s$ is the string of the head chain, $\gamma$ is its remaining feature
sequence, each $\alpha_i$ is a mover with string $t_i$ and remaining licensees
$\delta_i \neq \epsilon$, and the dot is $::$ for a lexical expression and $:$
for a derived one. The constructor `Expr` has one field for each of these four
components: the Boolean is true for a lexical expression, and the list of
`Mover` values is the *store* $\alpha_1, \ldots, \alpha_k$.

Two refinements of the string components are needed for the extensions below.
First, a head can incorporate into a higher head and leave its dependents in
place, and so a `Yield` keeps the material to the left of the head, the head
itself, and the material to its right apart, as a triple $(l, h, r)$ whose
*surface* is $l\,h\,r$. Second, a mover records whether it has been pronounced.
A `Pending` mover carries its string and will be pronounced where it lands; a
`Fixed` mover has been pronounced at an earlier position, and what remains in
the store is only its features.

```qvr
#! Keep track of the lexical head until selection of the entire phrase.
export family Yield : Type deriving (Eq)
    constructor Parts : String * String * String -> Yield

#! A Pending chain can be pronounced at its landing site. A Fixed chain has
#! already been pronounced, possibly as the empty string.
export family Pronunciation : Type deriving (Eq)
    constructor Pending : Pronunciation
    constructor Fixed : Pronunciation

export family Mover : Type deriving (Eq)
    constructor Waiting : Pronunciation * String * Tail -> Mover

#! The first field indicates whether the expression is lexical or derived.
export family Expression : Type deriving (Eq)
    constructor Expr : Bool * Yield * Stack * D.List[Mover] -> Expression
```

## Choosing the rules

The rules determine both where an argument merges and which movers a licensor
can attract. A caller varies these choices through the fields of `Rules`.
The [worked profiles](examples/rule_profiles.qvr.md) give the combinations used
in the examples.

The `order` field determines the side on which a selector with direction $d$
places its argument, as a partial function of $d$ and of whether the selector
is lexical. The table gives this function, which `direction` implements. Merge
fails for a combination marked as undefined.

| `order` | `ByStatus`, lexical | `ByStatus`, derived | `OnLeft` | `OnRight`, lexical | `OnRight`, derived |
|---|---|---|---|---|---|
| `Structural` | right | left | (undefined) | (undefined) | (undefined) |
| `HeadInitial` | right | right | (undefined) | (undefined) | (undefined) |
| `Directional` | (undefined) | (undefined) | left | right | (undefined) |
| `Flexible` | right | left | left | right | right |

The `locality` field bounds the store. Under `UniqueAtMove`, a licensor must
find exactly one matching chain. `Capacity(k)` also rejects any derived
expression in which more than $k$ chains expose the same licensee, and so with
$k = 1$ it excludes competing movers as soon as they arise instead of when a
licensor looks for them. The bound applies separately to each exposed feature,
so the total number of movers can exceed $k$. `Unrestricted` removes the bound
without imposing a preference among matching movers.

The `specifiers` field is the extraction policy for a derived selector's
argument (see [extraction across a boundary](locality.qvr.md#extraction-across-a-boundary)),
and the three Boolean fields enable head movement, covert movement, and
rightward movement.

```qvr
export family Order : Type
    constructor Structural : Order
    constructor HeadInitial : Order
    constructor Directional : Order
    constructor Flexible : Order

#! UniqueAtMove requires a unique target at Move. Capacity(1) additionally
#! excludes competing movers from the results of Merge and intermediate Move.
export family Locality : Type
    constructor UniqueAtMove : Locality
    constructor Capacity : Int -> Locality
    constructor Unrestricted : Locality

export family Extraction : Type
    constructor Transparent : Extraction
    constructor Island : Extraction
    constructor Shared : Extraction

export record Rules {order : Order, locality : Locality, specifiers : Extraction, heads : Bool, covert : Bool, rightward : Bool}

export define lexical(text : String, features : Stack) : D.Option[Expression] !{} =
    return D.Some(Expr(true, Parts("", text, ""), features, D.Nil))

export define surface(parts : Yield) : String !{} =
    let Parts(left, head, right) = parts
    return left + head + right
```

## Structure-building features and subcategories

A feature can have subcategories that restrict checking without determining
which mover slot a phrase occupies. Case is the standard instance: nominative
and accusative are subcategories of one licensee, so a subject and an object
with different case values still compete for the same licensor.
[Selectional requirements](selection.qvr.md) take the form `Annotated` on a
selector, licensor, or category and `Specified` on a licensee.

The functions below separate an annotation from the feature it marks.
`unmark` and `expose` return the marks on the first feature of a stack or tail
together with the unmarked remainder, where `expose` also skips the record of
earlier checking that [case valuation](operations.qvr.md#case-valuation) leaves on a tail. When
the checking feature bears a variable, `carry` passes the checked information
to each remaining position that is coindexed with that variable (see
[percolation](selection.qvr.md#percolation)).

```qvr
# Each annotation applies to one feature. Two chains compete under the Shortest
# Move Constraint (SMC) if their base features match, even when their
# subcategories differ.
export define unmark(stack : Stack) : P.Marks * Stack !{} =
    case stack
        Annotated(marks, rest) =>
            return (marks, rest)
        _ =>
            return (P.Bare, stack)

export define expose(tail : Tail) : P.Marks * Tail !{} =
    case tail
        Hypothesis(_, _, rest) =>
            expose(rest)
        Dotted(_, _, rest) =>
            expose(rest)
        Checked(_, _, rest) =>
            expose(rest)
        Specified(marks, rest) =>
            return (marks, rest)
        _ =>
            return (P.Bare, tail)

# A selectional variable can occur only at an annotated position.
define carry_tail(positive : P.Marks, negative : P.Marks, tail : Tail) : Tail !{} =
    case tail
        Specified(marks, more) =>
            let updated <- P.percolate(positive, negative, marks)
            let residual <- carry_tail(positive, negative, more)
            return Specified(updated, residual)
        Lce(f, more) =>
            let residual <- carry_tail(positive, negative, more)
            return Lce(f, residual)
        _ =>
            return tail

export define carry(positive : P.Marks, negative : P.Marks, stack : Stack) : Stack !{} =
    case (positive, negative, stack)
        (P.Bare, _, _) =>
            return stack
        (_, P.Bare, _) =>
            return stack
        (_, _, Annotated(marks, more)) =>
            let updated <- P.percolate(positive, negative, marks)
            let residual <- carry(positive, negative, more)
            return Annotated(updated, residual)
        (_, _, Sel(side, action, f, more)) =>
            let residual <- carry(positive, negative, more)
            return Sel(side, action, f, residual)
        (_, _, Lic(strength, f, more)) =>
            let residual <- carry(positive, negative, more)
            return Lic(strength, f, residual)
        (_, _, Valued(f, value, more)) =>
            let residual <- carry(positive, negative, more)
            return Valued(f, value, residual)
        (_, _, Temporary(f, value, more)) =>
            let residual <- carry(positive, negative, more)
            return Temporary(f, value, residual)
        (_, _, Cycle(f, more)) =>
            let residual <- carry(positive, negative, more)
            return Cycle(f, residual)
        (_, _, Cat(f, tail)) =>
            let residual <- carry_tail(positive, negative, tail)
            return Cat(f, residual)
        (_, _, Adj(side, f, tail)) =>
            let residual <- carry_tail(positive, negative, tail)
            return Adj(side, f, residual)
        _ =>
            return stack
```

## Convergence

A derivation *converges* at a start category $c$ when its head chain has
checked everything but $c$ and its store is empty:

$$
\frac{\langle s \cdot c \rangle}{s \in L(G)}
$$

An outstanding mover, an unsatisfied selector or licensor, or a remaining
licensee on the head blocks convergence. A lexical item can itself converge,
which is how a grammar derives a one-word sentence or, with a silent item of
the start category, the empty string. For a grammar with several start
categories, test convergence at each category in turn. The
[proof-checking tests](examples/conformance_extensions.qvr.md#proof-checking) vary each of
these conditions.

```qvr
#! A lexical item can itself project the start category, provided that it has
#! discharged all other requirements and the store is empty.
export define complete(start : String, tree : D.Option[Expression]) : D.Option[String] !{} =
    case tree
        D.Some(Expr(_, parts, stack, D.Nil)) =>
            let plain <- unmark(stack)
            case plain[1]
                Cat(name, End) if start == name =>
                    let text <- surface(parts)
                    return D.Some(text)
                _ =>
                    return D.None
        _ =>
            return D.None

export define attach(side : Side, parts : Yield, text : String) : Yield !{} =
    let Parts(left, head, right) = parts
    case side
        OnLeft =>
            return Parts(text + left, head, right)
        _ =>
            return Parts(left, head, right + text)
```

## References

- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
- Stabler, E. P., & Keenan, E. L. (2003). Structural similarity within and among languages. *Theoretical Computer Science*, 293(2), 345–363. [doi:10.1016/S0304-3975(01)00351-6](https://doi.org/10.1016/S0304-3975(01)00351-6)

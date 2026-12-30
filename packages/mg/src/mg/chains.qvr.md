---
title: "Chains, selection, and movement"
description: "Features, lexical items, and expressions as tuples of chains, with the Rules record fixing argument order, locality, and extraction."
---

A later step of a derivation can see only part of a phrase. The original
definition of a
[minimalist grammar](https://en.wikipedia.org/wiki/Minimalist_grammar) builds
trees, with Merge joining two trees and Move raising a subtree to the root
([Stabler, 1997](https://doi.org/10.1007/BFb0052152)). But most of each tree is
inert once it has been built, since later steps can see only the features of
its head and of the subtrees that still have to move.
[Stabler & Keenan (2003)](https://doi.org/10.1016/S0304-3975(01)00351-6) thus
replace the tree with a tuple of *chains*, each pairing a string with the
features it has yet to check, and restate Merge and Move as inference rules
over such tuples.

This module defines the values of that formulation: (i) features and lexical
items; (ii) expressions, of type `Expression`; and (iii) the `Rules` record,
which fixes the conditions on which proposals in the literature differ. Those
conditions are which side of a selector an argument occupies, how many chains
may compete for one licensor, whether a specifier or adjunct is transparent to
extraction, and whether head movement, covert movement, and rightward movement
are available.

[`mg.locality`](locality.qvr.md) states the conditions on stores, and
[`mg.operations`](operations.qvr.md) states Merge and Move as functions that
return `D.None` when their licensing conditions fail. To fix a lexicon and the
rules for an entire proof, use the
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

The families `Stack` and `Tail` split this sequence at the category. A `Stack`
is the positive part and ends in `Cat(f, tail)`, and a `Tail` is the sequence
of licensees that follows the category. Thus the lexical item
$\textit{who} :: d\ {-}\mathit{wh}$ has the stack
`Cat("d", Lce("wh", End))`, and the head ${=}d\ {+}\mathit{wh}\ c$ has the
stack `Sel(ByStatus, Separate, "d", Lic(Overt, "wh", Cat("c", End)))`. The
[feature notation](notation.qvr.md) writes such stacks in a form close to the
first of each pair.

The remaining constructors extend this core. On a selector, `Side` fixes the
direction of selection and `Incorporation` requests head movement, as a prefix
or a suffix of the selecting head. On a licensor, `Strength` distinguishes
overt from covert checking.

Three further licensors belong to
[case valuation](operations.qvr.md#case-valuation). `Valued` and `Temporary`
check a licensee and record a value on the chain that bears it, as a `Dotted`
or a `Checked` entry of that chain's tail, respectively, and `Cycle` attracts a
chain while leaving its licensee in place. `Extrapose` is the licensee of
[rightward movement](operations.qvr.md#move).

The other constructors each belong to one extension. `All` and `Repeat` are
the persistent licensor and licensee of
[dependency interpretation](dependencies.qvr.md); `Adj` and `Deferred` belong
to [adjunction](adjunction.qvr.md); `Seek` and `Pivot` to
[Third Merge](third.qvr.md); and `Hypothesis` to
[missing expressions](hypotheses.qvr.md). `Annotated` and `Specified` attach
the [subcategories](selection.qvr.md) of a feature to a positive feature and
to a licensee, respectively.

The following declarations define the three parameters of selectors and
licensors, then `Tail` and `Stack`. Each family derives a decidable equality,
which the operations use to compare features.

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

export family Tail : Type deriving (Eq, Fold)
    constructor End : Tail
    constructor Lce : String, Tail -> Tail
    constructor Extrapose : String -> Tail
    constructor Repeat : String, Tail -> Tail
    constructor Specified : P.Marks, Tail -> Tail
    constructor Hypothesis : String, Tail, Tail -> Tail
    constructor Dotted : String, String, Tail -> Tail
    constructor Checked : String, D.Option[String], Tail -> Tail

export family Stack : Type deriving (Eq, Fold)
    constructor Sel : Side, Incorporation, String, Stack -> Stack
    constructor Lic : Strength, String, Stack -> Stack
    constructor Valued : String, String, Stack -> Stack
    constructor Temporary : String, String, Stack -> Stack
    constructor Cycle : String, Stack -> Stack
    constructor All : String, Stack -> Stack
    constructor Cat : String, Tail -> Stack
    constructor Adj : Side, String, Tail -> Stack
    constructor Deferred : Stack -> Stack
    constructor Seek : String, Stack -> Stack
    constructor Pivot : String, Tail -> Stack
    constructor Annotated : P.Marks, Stack -> Stack
```

## Expressions

An *expression* is a head chain together with the chains that are waiting to
move. In the notation of Stabler & Keenan (2003), an expression has the form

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

The string components depart from that notation in two respects, both
required by the extensions. First, a head can incorporate into a higher head
and leave its dependents in place, and so a `Yield` keeps the material to the
left of the head, the head itself, and the material to its right apart, as a
triple $(l, h, r)$ whose *surface* is $l\,h\,r$. Second, a mover records
whether it has been pronounced. A `Pending` mover holds its string and is
pronounced where it lands; a `Fixed` mover has been pronounced at an earlier
position, and only its features remain in the store.

The four families below define yields, the two states of pronunciation,
movers, and expressions.

```qvr
#! Keep track of the lexical head until selection of the entire phrase.
export family Yield : Type deriving (Eq)
    constructor Parts : String, String, String -> Yield

#! A Pending chain can be pronounced at its landing site. A Fixed chain has
#! already been pronounced, possibly as the empty string.
export family Pronunciation : Type deriving (Eq)
    constructor Pending : Pronunciation
    constructor Fixed : Pronunciation

export family Mover : Type deriving (Eq)
    constructor Waiting : Pronunciation, String, Tail -> Mover

#! The first field indicates whether the expression is lexical or derived.
export family Expression : Type deriving (Eq)
    constructor Expr : Bool, Yield, Stack, D.List[Mover] -> Expression
```

## Choosing the rules

The rules determine both where an argument merges and which movers a licensor
can attract. A caller varies these choices through the fields of `Rules`.
The [worked profiles](examples/rule_profiles.qvr.md) give the combinations used
in the examples.

The `order` field determines the side on which a selector with direction $d$
places its argument, as a partial function of $d$ and of whether the selector
is lexical. The table gives this function, `side`, which
[Merge](operations.qvr.md#merge) and the [facts of the
recognizer](recognizer/facts.qvr.md#words-and-options) consult; Merge returns `D.None` for a
combination marked as undefined. `Structural` and `HeadInitial` thus reject a
selector with an explicit direction, `Directional` rejects one without, and
only `Flexible` accepts both kinds.

| `order` | `ByStatus`, lexical | `ByStatus`, derived | `OnLeft` | `OnRight`, lexical | `OnRight`, derived |
|---|---|---|---|---|---|
| `Structural` | right | left | (undefined) | (undefined) | (undefined) |
| `HeadInitial` | right | right | (undefined) | (undefined) | (undefined) |
| `Directional` | (undefined) | (undefined) | left | right | (undefined) |
| `Flexible` | right | left | left | right | right |

The `locality` field bounds the store. Under `UniqueAtMove`, a licensor must
find exactly one matching chain. `Capacity(k)` also rejects any derived
expression in which more than $k$ chains expose the same licensee, and so with
$k = 1$ it excludes competing movers when they arise, before any licensor
looks for them. The bound applies separately to each exposed feature, so the
total number of movers can exceed $k$, and a bound $k < 1$ admits no derived
expression at all. `Unrestricted` removes the bound without imposing a
preference among matching movers.

The `specifiers` field is the extraction policy for a derived selector's
argument (see [extraction across a boundary](locality.qvr.md#extraction-across-a-boundary)),
and the three Boolean fields enable head movement, covert movement, and
rightward movement.

The declarations below define the three parameter families and the record.
They also define `lexical`, which always succeeds and returns the lexical
expression with the given string as its head, empty material on both sides,
and an empty store, and `surface`, which concatenates the three parts of a
yield. `lexical` does not check that its stack is a well-formed feature
sequence.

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

#! The table of orders: the side on which a selector with the given direction
#! places its argument, or `D.None` where the order leaves it undefined. Merge
#! and the facts of the recognizer both read this table.
export define side(order : Order, simple : Bool, direction : Side) : D.Option[Side] !{} =
    case (order, direction)
        (Structural, ByStatus) =>
            by_status(simple)
        (Structural, OnLeft) =>
            return D.None
        (Structural, OnRight) =>
            return D.None
        (HeadInitial, ByStatus) =>
            return D.Some(OnRight)
        (HeadInitial, OnLeft) =>
            return D.None
        (HeadInitial, OnRight) =>
            return D.None
        (Directional, ByStatus) =>
            return D.None
        (Directional, OnLeft) =>
            return D.Some(OnLeft)
        (Directional, OnRight) =>
            if simple then
                return D.Some(OnRight)
            else
                return D.None
        (Flexible, ByStatus) =>
            by_status(simple)
        (Flexible, OnLeft) =>
            return D.Some(OnLeft)
        (Flexible, OnRight) =>
            return D.Some(OnRight)

# A lexical selector takes its complement on the right and a derived selector
# its specifier on the left.
define by_status(simple : Bool) : D.Option[Side] !{} =
    if simple then
        return D.Some(OnRight)
    else
        return D.Some(OnLeft)

export define lexical(text : String, features : Stack) : D.Option[Expression] !{} =
    return D.Some(Expr(true, Parts("", text, ""), features, D.Nil))

export define surface(parts : Yield) : String !{} =
    let Parts(left, head, right) = parts
    return left + head + right
```

The example checks `surface` on a yield whose three parts are all nonempty.

```qvr example
expect surface(parts=Parts("s", "v", "o")) == "svo"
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
together with the unmarked remainder, and `P.Bare` when that feature has no
marks. `expose` first skips the record of earlier checking that
[case valuation](operations.qvr.md#case-valuation) leaves on a tail, as well
as the type of a [hypothesis](hypotheses.qvr.md).

When the checking feature bears a variable, `carry` passes the checked
information to each remaining position that is coindexed with that variable
(see [percolation](selection.qvr.md#percolation)). It returns the stack
unchanged when either set of marks is `P.Bare`. Otherwise it reaches every later position of the stack, whatever constructor
that position has, and so a coindexed position that follows a persistent or
deferred feature, a Third Merge feature, a hypothesis, or a record of earlier
checking receives the information as well. `carry` and its counterpart on
tails, `carry_tail`, are the folds that `Stack` and `Tail` derive.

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
        End =>
            return (P.Bare, tail)
        Lce(_, _) =>
            return (P.Bare, tail)
        Extrapose(_) =>
            return (P.Bare, tail)
        Repeat(_, _) =>
            return (P.Bare, tail)

# A selectional variable can occur only at an annotated position. The generated
# folds visit every feature, so each later position is reached whatever
# features precede it.
define carry_tail(positive : P.Marks, negative : P.Marks, tail : Tail) : Tail !{} =
    Tail.fold[Tail](finish, licensee, rightward, persistent, specified, hypothesis, dotted, checked, tail)
where
    define finish(nothing : Unit) : Tail !{} =
        return End
    define licensee(fields : String * Tail) : Tail !{} =
        return Lce(fields[0], fields[1])
    define rightward(f : String) : Tail !{} =
        return Extrapose(f)
    define persistent(fields : String * Tail) : Tail !{} =
        return Repeat(fields[0], fields[1])
    define specified(fields : P.Marks * Tail) : Tail !{} =
        let updated <- P.percolate(positive, negative, fields[0])
        return Specified(updated, fields[1])
    define hypothesis(fields : String * Tail * Tail) : Tail !{} =
        return Hypothesis(fields[0], fields[1], fields[2])
    define dotted(fields : String * String * Tail) : Tail !{} =
        return Dotted(fields[0], fields[1], fields[2])
    define checked(fields : String * D.Option[String] * Tail) : Tail !{} =
        return Checked(fields[0], fields[1], fields[2])

export define carry(positive : P.Marks, negative : P.Marks, stack : Stack) : Stack !{} =
    case (positive, negative)
        (P.Bare, _) =>
            return stack
        (_, P.Bare) =>
            return stack
        _ =>
            Stack.fold[Stack](selector, licensor, valued, temporary, cycle, all, category, adjunct, deferred, seek, pivot, annotated, stack)
where
    define selector(fields : Side * Incorporation * String * Stack) : Stack !{} =
        return Sel(fields[0], fields[1], fields[2], fields[3])
    define licensor(fields : Strength * String * Stack) : Stack !{} =
        return Lic(fields[0], fields[1], fields[2])
    define valued(fields : String * String * Stack) : Stack !{} =
        return Valued(fields[0], fields[1], fields[2])
    define temporary(fields : String * String * Stack) : Stack !{} =
        return Temporary(fields[0], fields[1], fields[2])
    define cycle(fields : String * Stack) : Stack !{} =
        return Cycle(fields[0], fields[1])
    define all(fields : String * Stack) : Stack !{} =
        return All(fields[0], fields[1])
    define category(fields : String * Tail) : Stack !{} =
        let residual <- carry_tail(positive, negative, fields[1])
        return Cat(fields[0], residual)
    define adjunct(fields : Side * String * Tail) : Stack !{} =
        let residual <- carry_tail(positive, negative, fields[2])
        return Adj(fields[0], fields[1], residual)
    define deferred(rest : Stack) : Stack !{} =
        return Deferred(rest)
    define seek(fields : String * Stack) : Stack !{} =
        return Seek(fields[0], fields[1])
    define pivot(fields : String * Tail) : Stack !{} =
        let residual <- carry_tail(positive, negative, fields[1])
        return Pivot(fields[0], residual)
    define annotated(fields : P.Marks * Stack) : Stack !{} =
        let updated <- P.percolate(positive, negative, fields[0])
        return Annotated(updated, fields[1])
```

## Convergence

A derivation *converges* at a start category $c$ when its head chain has
checked everything but $c$ and its store is empty:

$$
\frac{\langle s \cdot c \rangle}{s \in L(G)}
$$

An outstanding mover, an unsatisfied selector or licensor, or a remaining
licensee on the head blocks convergence. A lexical item can itself converge,
and so a grammar can derive a one-word sentence or, with a silent item of the
start category, the empty string. For a grammar with several start categories,
test convergence at each category in turn. The
[proof-checking tests](examples/conformance_extensions.qvr.md#proof-checking) vary each of
these conditions.

`complete` implements the rule. It returns the surface string of an expression
whose store is empty and whose stack, once any marks on its first feature are
set aside, is exactly `Cat(start, End)`, and it returns `D.None` for any other
expression and for `D.None`. The second function, `attach`, adds a string to
one edge of a yield: the left edge under `OnLeft`, and the right edge under
`OnRight` and `ByStatus`.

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

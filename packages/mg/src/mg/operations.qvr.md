---
title: "Merge and Move on chains"
description: "Merge and Move as functions on tuples of chains, with the Rules record fixing argument order, pronunciation, head movement, and case valuation."
---

One step of Merge or Move transforms an expression, and the step is defined only under certain conditions. This module states the two operations as
functions on the [expressions of `mg.chains`](chains.qvr.md#expressions). The
function `merge` takes the selector first and the selected expression second,
`move_at` takes the expression to be updated, and each returns `D.None` when
its licensing conditions fail. Every expression they build is subject to the
[locality conditions](locality.qvr.md).

The module opens `mg.chains` and `mg.locality`, whose definitions appear
unqualified below, and imports `mg.selection` for the tests on marks.

```qvr
import std.data as D
import mg.selection as P
import mg.chains as M
import mg.locality as L

open M
open L
```

## Merge

Merge checks a selector ${=}f$ against a category $f$. Under structural
selection with transparent specifiers, the definition of
[Stabler & Keenan (2003)](https://doi.org/10.1016/S0304-3975(01)00351-6) has
the three cases displayed below, where $\mu$ and $\nu$ are stores, $\oplus$
is the [combination of stores](locality.qvr.md#extraction-across-a-boundary),
and $\delta \neq \epsilon$.

$$
\frac{\langle s :: {=}f\,\gamma \rangle \qquad \langle t \cdot f,\ \nu \rangle}
     {\langle s\,t : \gamma,\ \nu \rangle}\ \text{merge}_1
\qquad
\frac{\langle s : {=}f\,\gamma,\ \mu \rangle \qquad \langle t \cdot f,\ \nu \rangle}
     {\langle t\,s : \gamma,\ \mu \oplus \nu \rangle}\ \text{merge}_2
$$

$$
\frac{\langle s \cdot {=}f\,\gamma,\ \mu \rangle \qquad \langle t \cdot f\,\delta,\ \nu \rangle}
     {\langle s : \gamma,\ (t : \delta),\ \mu \oplus \nu \rangle}\ \text{merge}_3
$$

A lexical selector takes a complement on its right, a derived selector takes a
specifier on its left, and an argument that still has licensees to check is
stored unpronounced. In `merge`, the function `direction` generalizes the
choice of side in the first two rules to the
[table of orders](chains.qvr.md#choosing-the-rules), and Merge fails where
that table is undefined. The function `link` implements the choice between
pronouncing and storing: an argument with no licensees is attached to the
yield of the head, and any other argument is added to the front of the store.
A lexical selector always combines the stores transparently, since its own
store is empty, and a derived selector combines them under the `specifiers`
policy.

Two further options are attached to these rules. First, when `covert` is
enabled, an argument with licensees can be merged with the pronunciation
choice `Fixed`. It is then pronounced in its Merge position, on the side that
`direction` gives (the right, in the display), and its chain enters the store
with an empty string:

$$
\frac{\langle s \cdot {=}f\,\gamma,\ \mu \rangle \qquad \langle t \cdot f\,\delta,\ \nu \rangle}
     {\langle s\,t : \gamma,\ (\epsilon : \delta)^{\mathrm{fixed}},\ \mu \oplus \nu \rangle}
$$

The choice `Fixed` is rejected when `covert` is disabled and when the argument
has no licensees, since such an argument is pronounced in place under
`Pending`.

Second, when `heads` is enabled, a lexical selector marked `Prefix` or
`Suffix` incorporates the head of its argument. If the selector's yield is
$(\epsilon, h, \epsilon)$ and the argument's is $(l', h', r')$, `split`
returns the head $(\epsilon, h'h, \epsilon)$ for `Prefix` and
$(\epsilon, h\,h', \epsilon)$ for `Suffix`, and the remainder $l'r'$ of the
argument is what is attached or stored. Merge fails for such a selector when
`heads` is disabled or the selector is derived. Both head movement and the
distinction between overt and covert checking are part of the original
definition
([Stabler, 1997, §§1–2 and appendix](https://doi.org/10.1007/BFb0052152)), and
the [word-order tests](examples/conformance.qvr.md#overt-and-covert-checking)
vary incorporation independently of licensor strength.

When the selector or the category bears
[selectional marks](selection.qvr.md), `merge` also requires that the
selector's requirements hold of the category's properties, and it percolates
the category's marks to the coindexed positions that remain on the selector.
On an expression without marks, neither step has any effect. `move_at`
applies the same two steps to a licensor and the licensee it checks.

The definitions below are `direction`, `split`, `link`, and `merge`. Of these,
`link` and `merge` are exported; `merge` returns `D.None` if either argument
is `D.None`, if the first feature of the selector is not a selector for the
category of the selected expression, or if any condition above fails.

```qvr
define direction(order : Order, simple : Bool, side : Side) : D.Option[Side] !{} =
    case (order, side)
        (HeadInitial, ByStatus) =>
            return D.Some(OnRight)
        (HeadInitial, _) =>
            return D.None
        (Directional, ByStatus) =>
            return D.None
        (Directional, OnRight) if not simple =>
            return D.None
        (_, ByStatus) =>
            if simple then
                return D.Some(OnRight)
            else
                return D.Some(OnLeft)
        (Structural, _) =>
            return D.None
        _ =>
            return D.Some(side)

# Incorporation affects only the selected head. Keep the boundaries of the
# selecting head intact, since the dependents left behind may themselves move.
define split(action : Incorporation, parts : Yield, selected : Yield) : Yield * String !{} =
    let Parts(_, head, _) = parts
    let Parts(left, other, right) = selected
    case action
        Separate =>
            let text <- surface(selected)
            return (parts, text)
        Prefix =>
            return (Parts("", other + head, ""), left + right)
        Suffix =>
            return (Parts("", head + other, ""), left + right)

#! Store an argument with outstanding licensees and pronounce a saturated
#! argument in place.
export define link(rules : Rules, side : Side, spell : Pronunciation, parts : Yield, stack : Stack, text : String, tail : Tail, movers : D.List[Mover]) : D.Option[Expression] !{} =
    case (tail, spell)
        (End, Pending) =>
            let joined <- attach(side, parts, text)
            derived(rules, joined, stack, movers)
        (End, Fixed) =>
            return D.None
        (Hypothesis(_, _, _), Pending) if text == "" =>
            derived(rules, parts, stack, D.Cons(Waiting(Pending, "", tail), movers))
        (Hypothesis(_, _, _), _) =>
            return D.None
        (_, Fixed) if rules.covert =>
            let joined <- attach(side, parts, text)
            derived(rules, joined, stack, D.Cons(Waiting(Fixed, "", tail), movers))
        (_, Pending) =>
            derived(rules, parts, stack, D.Cons(Waiting(Pending, text, tail), movers))
        _ =>
            return D.None

#! The selector is always the first argument of Merge, even when its selectee
#! precedes it in the resulting string.
export define merge(rules : Rules, spell : Pronunciation, selector : D.Option[Expression], selected : D.Option[Expression]) : D.Option[Expression] !{} =
    case (selector, selected)
        (D.Some(Expr(simple, parts, s, xs)), D.Some(Expr(_, other, t, ys))) =>
            let positive <- unmark(s)
            let negative <- unmark(t)
            let compatible <- P.allows(positive[0], negative[0])
            case (positive[1], negative[1])
                (Sel(side, action, wanted, stack), Cat(actual, tail)) if wanted == actual && compatible =>
                    let slot <- direction(rules.order, simple, side)
                    let plain <- Incorporation.eq(action, Separate)
                    if not plain && not (simple && rules.heads) then
                        return D.None
                    else
                        let merged <- inherit_movers(select_policy(simple, rules.specifiers), xs, ys)
                        case (slot, merged)
                            (D.Some(at_side), D.Some(movers)) =>
                                let fields <- split(action, parts, other)
                                let residual <- carry(positive[0], negative[0], stack)
                                link(rules, at_side, spell, fields[0], residual, fields[1], tail, movers)
                            _ =>
                                return D.None
                _ =>
                    return D.None
        _ =>
            return D.None
where
    define select_policy(simple : Bool, policy : Extraction) : Extraction !{} =
        if simple then
            return Transparent
        else
            return policy
```

## Move

Move checks a licensor ${+}f$ on the head against a licensee ${-}f$ on a chain
of the store. Under the SMC there is exactly one such chain, and the two cases
of Stabler & Keenan's definition, displayed below, differ in whether it has a
further licensee.

$$
\frac{\langle s : {+}f\,\gamma,\ \mu,\ (t : {-}f),\ \mu' \rangle}
     {\langle t\,s : \gamma,\ \mu,\ \mu' \rangle}\ \text{move}_1
\qquad
\frac{\langle s : {+}f\,\gamma,\ \mu,\ (t : {-}f\,\delta),\ \mu' \rangle}
     {\langle s : \gamma,\ (t : \delta),\ \mu,\ \mu' \rangle}\ \text{move}_2
\quad (\delta \neq \epsilon)
$$

A chain that checks its last licensee lands to the left of the head. A chain
with a further licensee returns to the store, and since `link` adds it to the
front, it becomes the most recently stored chain.

The function `move_at` generalizes these rules in three respects. First, under
`Capacity(k)` with $k > 1$ or under `Unrestricted`, several chains may match,
and the index passed to `move_at` picks one, counting matching chains from zero
at the front of the store. Each choice gives rise to a separate derivation.
Under `UniqueAtMove`, Move is undefined unless exactly one chain matches.

Second, when `covert` is enabled, the pronunciation argument lets a chain that
lands at an intermediate overt position be pronounced there: with `Fixed`,
$\text{move}_2$ attaches $t$ to the left of the head and returns
$(\epsilon : \delta)$ to the store as a fixed chain. Third, a `Covert`
licensor attracts only a fixed chain, and so checks a feature without changing
the string, as in the rule

$$
\frac{\langle s : {+}f_{\mathrm{covert}}\,\gamma,\ \mu,\ (\epsilon : {-}f\,\delta)^{\mathrm{fixed}},\ \mu' \rangle}
     {\langle s : \gamma,\ [(\epsilon : \delta)^{\mathrm{fixed}}],\ \mu,\ \mu' \rangle}
$$

where the bracketed chain is present just in case $\delta \neq \epsilon$. An
`Overt` licensor conversely requires a pending chain, so a phrase pronounced
too early cannot satisfy it.

When `rightward` is enabled, a category $f$ on a derived head is also a
target for a chain whose exposed licensee is `Extrapose(f)`. The chain lands
to the right of the head and the category is not consumed, so the phrase
remains available for selection.

The two private definitions below prepare a step of Move. `trigger` reads the
first feature of the head and returns the licensee it attracts, the strength
of the licensor, the side on which the chain lands, the features that remain
on the head, and the licensor's marks. `consume` removes the checked licensee
from a chain.

```qvr
# Ordinary Move checks a licensor, while R_MOVE targets a selectee that remains
# available for subsequent selection.
define trigger(rules : Rules, stack : Stack) : D.Option[Tail * Strength * Side * Stack * P.Marks] !{} =
    let feature <- unmark(stack)
    case feature[1]
        Lic(strength, name, rest) =>
            return D.Some((Lce(name, End), strength, OnLeft, rest, feature[0]))
        Valued(name, _, rest) =>
            return D.Some((Lce(name, End), Overt, OnLeft, rest, feature[0]))
        Temporary(name, _, rest) =>
            return D.Some((Lce(name, End), Overt, OnLeft, rest, feature[0]))
        Cat(name, _) if rules.rightward =>
            return D.Some((Extrapose(name), Overt, OnRight, stack, P.Bare))
        _ =>
            return D.None

define consume(tail : Tail) : Tail !{} =
    case tail
        Lce(_, rest) =>
            return rest
        _ =>
            return End

```

## Case valuation

Two movers that expose the same wh licensee may have checked case in different
positions, and across-the-board movement should not identify a nominative gap
with an accusative one. Following
[Torr & Stabler (2016, Figure 10)](https://aclanthology.org/W16-3301/), the
licensor `Valued("case", "nom", rest)` checks a `case` licensee as an ordinary
licensor does and in addition leaves the pair $(\mathit{case}, \mathit{nom})$
on the chain, to the left of its remaining licensees. That record restricts
the matching that `Shared` extraction and
[coordination](coordination.qvr.md) perform, though it is invisible to the SMC.
Since an ordinary `Lic` erases the feature it checks, `Valued` is needed at
each position whose history is to be compared. A chain that checks its last
licensee at a `Valued` licensor is pronounced and keeps no record.

In the alternative that the same authors consider in their footnote 33, the
value persists only until the next Move of the phrase.
`Temporary("case", "nom", rest)` records the value in the same way, and the next
step of movement replaces it with `D.None` while retaining the fact that case
has been checked. A chain with a checked but unvalued feature is compatible with
either value of that feature. Being selected by a higher head is not a step of
movement, and so it leaves the value available for comparison, as the [temporary
valuation tests](examples/agreement.qvr.md#temporary-case-valuation) check for
one configuration of each kind.

The licensor written ${+}\mathit{wh}?$ in the same footnote, here
`Cycle("wh", rest)`, is *nondeleting* in that it attracts a pending mover to
an intermediate position and leaves the mover's wh licensee unchecked. In this
implementation the step moves the chain to the front of the store without
changing the string, and it counts as a Move for the erasure of temporary
values. If the store has no match, the licensor is itself removed, together with any
selectional marks on it; if several chains match, the usual locality condition
applies. A marked `Cycle` licensor tests its requirements against the chain it
attracts and percolates to later positions, as any other licensor does. The deleting variant of
this optional licensor falls outside the implementation.

The definitions below are the private function `retain`, which computes the
record that a chain keeps after a step, and the exported `move_at` and `move`.
`move_at(rules, tree, which, spell)` returns `D.None` if `tree` is `D.None` or
lexical, if its first feature attracts nothing, if `which` is negative or not
smaller than the number of matching chains, if the locality setting does not
permit the number of matching chains, if the licensor's requirements do not
hold of the chain's properties, or if the strength of the licensor and the
pronunciation choices disagree as described above. The one exception is a
`Cycle` licensor with no matching chain, which `move_at` removes when `which`
is 0. A `Cycle` licensor otherwise requires a pending chain and the choice
`Pending`, and a chain that stands for a
[hypothesis](hypotheses.qvr.md) is subject to the further conditions of that
module. `move(rules, tree)` is `move_at(rules, tree, 0, Pending)`.

```qvr
define retain(previous : Tail, stack : Stack, remaining : Tail) : Tail !{} =
    case (previous, stack, remaining)
        (_, _, End) =>
            return End
        (Hypothesis(_, _, _), _, _) =>
            return remaining
        (Dotted(f, value, more), _, _) =>
            let updated <- retain(more, stack, remaining)
            return Dotted(f, value, updated)
        (Checked(f, _, more), _, _) =>
            let updated <- retain(more, stack, remaining)
            return Checked(f, D.None, updated)
        (_, Cycle(_, _), _) =>
            return previous
        (_, Annotated(_, more), _) =>
            retain(previous, more, remaining)
        (_, Temporary(f, value, _), _) =>
            return Checked(f, D.Some(value), remaining)
        (_, Valued(f, value, _), _) =>
            return Dotted(f, value, remaining)
        _ =>
            return remaining

#! A choice among matching chains arises only under Unrestricted or Capacity(k)
#! with k > 1. Fixed pronounces the mover at an intermediate landing site.
export define move_at(rules : Rules, tree : D.Option[Expression], which : Int, spell : Pronunciation) : D.Option[Expression] !{} =
    case tree
        D.Some(Expr(false, parts, stack, movers)) if which >= 0 =>
            let licensor <- unmark(stack)
            case licensor[1]
                Cycle(name, rest) =>
                    cyclic(rules, parts, licensor[0], name, rest, movers, which, spell)
                _ =>
                    attract(rules, parts, stack, movers, which, spell)
        _ =>
            return D.None
where
    define permitted(limit : Locality, count : Int) : Bool !{} =
        case limit
            UniqueAtMove =>
                return count == 1
            Capacity(n) =>
                return count > 0 && count <= n
            Unrestricted =>
                return count > 0

    # The nondeleting licensor tests and percolates its marks as any licensor
    # does, and it is removed with its marks when nothing matches.
    define cyclic(rules : Rules, parts : Yield, marks : P.Marks, name : String, rest : Stack, movers : D.List[Mover], which : Int, spell : Pronunciation) : D.Option[Expression] !{} =
        let target = Lce(name, End)
        let count <- occurrences(target, movers)
        let allowed <- permitted(rules.locality, count)
        let found <- extract(target, which, false, movers)
        case (found, spell)
            (D.None, Pending) =>
                if count == 0 && which == 0 then
                    derived(rules, parts, rest, movers)
                else
                    return D.None
            (D.Some((Waiting(Pending, text, features), others)), Pending) if allowed =>
                let negative <- expose(features)
                let ok <- P.allows(marks, negative[0])
                if ok then
                    let residual <- carry(marks, negative[0], rest)
                    let lifted <- retain(features, Cycle(name, rest), features)
                    let mover = Waiting(Pending, text, lifted)
                    derived(rules, parts, residual, D.Cons(mover, others))
                else
                    return D.None
            _ =>
                return D.None

    define attract(rules : Rules, parts : Yield, stack : Stack, movers : D.List[Mover], which : Int, spell : Pronunciation) : D.Option[Expression] !{} =
        let active <- trigger(rules, stack)
        case active
            D.None =>
                return D.None
            D.Some(info) =>
                let count <- occurrences(info[0], movers)
                let allowed <- permitted(rules.locality, count)
                let found <- extract(info[0], which, false, movers)
                case found
                    D.Some((Waiting(pronounced, text, features), others)) if allowed =>
                        let negative <- expose(features)
                        let ok <- P.allows(info[4], negative[0])
                        let residual <- carry(info[4], negative[0], info[3])
                        let unchecked <- consume(negative[1])
                        let tail <- retain(features, stack, unchecked)
                        case (features, info[1], pronounced, spell, ok)
                            (Hypothesis(category, original, _), Overt, Pending, Pending, true) =>
                                case tail
                                    End =>
                                        return D.None
                                    _ =>
                                        let gap = Waiting(Pending, "", Hypothesis(category, original, tail))
                                        derived(rules, parts, residual, D.Cons(gap, others))
                            (Hypothesis(_, _, _), _, _, _, _) =>
                                return D.None
                            (_, Overt, Pending, _, true) =>
                                link(rules, info[2], spell, parts, residual, text, tail, others)
                            (_, Covert, Fixed, Pending, true) if rules.covert =>
                                case tail
                                    End =>
                                        derived(rules, parts, residual, others)
                                    _ =>
                                        derived(rules, parts, residual, D.Cons(Waiting(Fixed, "", tail), others))
                            _ =>
                                return D.None
                    _ =>
                        return D.None

export define move(rules : Rules, tree : D.Option[Expression]) : D.Option[Expression] !{} =
    move_at(rules, tree, 0, Pending)
```

The expectations below check one step of each kind on a two-word input: a
Merge that attaches a complement, a Merge that stores a mover, and the Move
that lands it. They also check three refusals, namely a mover stored as
`Fixed` when the rules exclude covert movement, Move on a lexical expression,
and a marked `Cycle` licensor whose requirement fails of the attracted chain,
beside the same licensor with a requirement that holds. The remaining
conditions on `merge` and `move_at` are tested in the
[conformance tests](examples/conformance.qvr.md), which set a convergent
derivation beside one that differs in a single condition.

```qvr
define plain() : Rules !{} =
    return {order = Structural, locality = Capacity(1), specifiers = Transparent, heads = false, covert = false, rightward = false}

define complement_step() : D.Option[Expression] !{} =
    let v <- lexical("v", Sel(ByStatus, Separate, "d", Cat("v", End)))
    let o <- lexical("o", Cat("d", End))
    merge(plain(), Pending, v, o)

define stored_step(spell : Pronunciation) : D.Option[Expression] !{} =
    let c <- lexical("c", Sel(ByStatus, Separate, "d", Lic(Overt, "wh", Cat("c", End))))
    let w <- lexical("w", Cat("d", Lce("wh", End)))
    merge(plain(), spell, c, w)

define landed_step() : D.Option[Expression] !{} =
    let stored <- stored_step(Pending)
    move(plain(), stored)

define lexical_move() : D.Option[Expression] !{} =
    let c <- lexical("c", Lic(Overt, "wh", Cat("c", End)))
    move(plain(), c)

define cyclic_step(required : String) : D.Option[Expression] !{} =
    let marks = P.Mark(P.Require(P.Present(required)), P.Bare)
    let c <- lexical("c", Sel(ByStatus, Separate, "d", Annotated(marks, Cycle("wh", Cat("c", End)))))
    let w <- lexical("w", Cat("d", Specified(P.Mark(P.Property("wh"), P.Bare), Lce("wh", End))))
    let stored <- merge(plain(), Pending, c, w)
    move(plain(), stored)
```

```qvr example
expect complement_step() == D.Some(Expr(false, Parts("", "v", "o"), Cat("v", End), D.Nil))
expect stored_step(spell=Pending) == D.Some(Expr(false, Parts("", "c", ""), Lic(Overt, "wh", Cat("c", End)), D.Cons(Waiting(Pending, "w", Lce("wh", End)), D.Nil)))
expect landed_step() == D.Some(Expr(false, Parts("w", "c", ""), Cat("c", End), D.Nil))
expect stored_step(spell=Fixed) == D.None
expect lexical_move() == D.None
expect cyclic_step(required="wh") == D.Some(Expr(false, Parts("", "c", ""), Cat("c", End), D.Cons(Waiting(Pending, "w", Specified(P.Mark(P.Property("wh"), P.Bare), Lce("wh", End))), D.Nil)))
expect cyclic_step(required="acc") == D.None
```

The modules built on these operations each add one construction:
[adjunction](adjunction.qvr.md) and [coordination](coordination.qvr.md) add
operations that are not driven by a selector, [hypotheses](hypotheses.qvr.md)
add assumptions that a filler later discharges, and
[Third Merge](third.qvr.md) adds a second root. [The chart](chart.qvr.md)
states the same rules over input positions.

## References

- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
- Stabler, E. P., & Keenan, E. L. (2003). Structural similarity within and among languages. *Theoretical Computer Science*, 293(2), 345–363. [doi:10.1016/S0304-3975(01)00351-6](https://doi.org/10.1016/S0304-3975(01)00351-6)
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

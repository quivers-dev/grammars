---
title: "Missing expressions"
description: "Assumes a hypothesis in place of a selected expression and later discharges it, so one filler can satisfy several gaps."
---

One wh phrase can correspond to a gap in each conjunct of a coordination, as in (1).

1. *Who did Jo praise and Bo criticize?*

If each gap were a separate mover, the two would compete for the single wh
licensor of the clause, in violation of the Shortest Move Constraint, and each
would have to be pronounced. [Kobele (2008, §2 and Figures 2–3)](https://aclanthology.org/W08-2315/)
proposes that a gap is an *assumption*: the derivation proceeds as though an
expression of the required type were present, and the assumption is discharged
later by an expression that is. Two assumptions of the same type can then be
identified, so that a single phrase fills both gaps.

This module provides the two operations on such assumptions for the
[chain operations](operations.qvr.md): `assume` introduces a hypothesis and
`discharge` replaces it with a filler. A *hypothesis* is a chain with an empty
string whose `Tail` is built with `Hypothesis` from three components: the
category $d$ that was selected, the licensees $\upsilon$ that the missing
expression had when it was assumed, and the suffix $\delta$ of $\upsilon$ that
remains unchecked. A silent lexical item contributes the same empty string,
but only a hypothesis can be identified with another gap.

## Introducing a hypothesis

With $[d, \upsilon]\,\delta$ for the tail of a hypothesis, the rule that
`assume` implements checks a selector against a category with no overt
expression:

$$
\frac{\langle s \cdot {=}d\,\gamma,\ \mu \rangle}
     {\langle s : \gamma,\ (\epsilon : [d, \upsilon]\,\upsilon),\ \mu \rangle}
\quad (\upsilon \neq \epsilon)
$$

The rule is ordinary [Merge](operations.qvr.md#merge) with a silent expression of
category $d$, and so it is subject to the direction of selection and to the
extraction policy of the selector. Since the selected phrase is missing, it
has no head to incorporate, and a selector marked for incorporation is
rejected.

The operation is defined only under `Capacity(1)`. Under that setting a
hypothesis and an overt mover compete for the same slot whenever their exposed
licensees match, and so a derivation that contains both is excluded. The
analysis requires this behavior, since a gap can be identified only with
another gap.

`assume` takes the rules, the selecting expression, the category $d$, and the
licensees $\upsilon$. It returns `D.None` unless (i) the locality setting is
`Capacity(1)`; (ii) the first feature of the selecting expression, once any selectional
marks on it are set aside, is a `Sel` without incorporation; and (iii)
$\upsilon$ begins with an ordinary licensee `Lce`, which may itself bear
marks. Merge then tests and percolates the marks as it does for a pronounced
argument. It also returns `D.None` whenever
Merge with the silent expression does.

```qvr
import mg.chains as M
import mg.locality as L
import mg.operations as O
import std.data as D
open M
open O
open L

# Marks on the selector and on the first licensee are set aside for the
# pattern only, and Merge then tests and percolates them as for any argument.
export define assume(rules : Rules, selector : D.Option[Expression], category : String, initial : Tail) : D.Option[Expression] !{} =
    case (rules.locality, selector)
        (Capacity(1), D.Some(Expr(_, _, stack, _))) =>
            let feature <- unmark(stack)
            let first <- unspecified(initial)
            case (feature[1], first)
                (Sel(_, Separate, _, _), Lce(_, _)) =>
                    let gap <- lexical("", Cat(category, Hypothesis(category, initial, initial)))
                    merge(rules, Pending, selector, gap)
                _ =>
                    return D.None
        _ =>
            return D.None

define unspecified(tail : Tail) : Tail !{} =
    case tail
        Specified(_, rest) =>
            return rest
        _ =>
            return tail
```

## Discharging a hypothesis

An intermediate Move shortens $\delta$ and leaves the type $[d, \upsilon]$
intact. When the hypothesis exposes its last licensee, `discharge` inserts
the filler, by the following rule:

$$
\frac{\langle s : {+}f\,\gamma,\ \mu,\ (\epsilon : [d, \upsilon]\,{-}f),\ \mu' \rangle \qquad \langle t \cdot d\,\upsilon \rangle}
     {\langle t\,s : \gamma,\ \mu,\ \mu' \rangle}
$$

The filler must have an empty store, the category $d$, and exactly the
licensees $\upsilon$, including any that the hypothesis has already checked by
intermediate movement, since the hypothesis and not the filler has moved
through those positions. `discharge` replaces the hypothesis with an overt
chain bearing the last licensee and applies
[`move`](operations.qvr.md#move), and so the filler lands where any mover
would.

`discharge` returns `D.None` unless the locality setting is `Capacity(1)`, the first argument is a derived expression whose first feature, once any
selectional marks are set aside, is an overt licensor `Lic(Overt, f, rest)`,
and the first feature of the filler, likewise unmarked, is its category. The
chain that replaces the hypothesis keeps the filler's last licensee with its
own marks, and so Move tests the licensor's requirements against the filler.
[Kobele (2008)](https://aclanthology.org/W08-2315/) gives its instances of Merge without marks; the treatment
here follows Merge and Move. It also returns `D.None`
when the store contains no pending hypothesis of type $[d, \upsilon]$ whose
remaining licensees are exactly ${-}f$, and when `move` fails on the result.

Two hypotheses are identified when stores are combined, under the
`Transparent` policy of
[`inherit_movers`](locality.qvr.md#extraction-across-a-boundary) and in
[coordination](coordination.qvr.md), and only if they are equal in type and in
remaining licensees. The [chain
tests](examples/conformance_extensions.qvr.md#identifying-two-missing-expressions) hold the
final licensee fixed while varying the earlier history of each gap. In the
[tests of the analysis of
control](examples/conformance_extensions.qvr.md#identifying-hypotheses-at-ordinary-merge),
a gap and an actual mover with the same exposed licensee do not unify.

```qvr
export define discharge(rules : Rules, tree : D.Option[Expression], filler : D.Option[Expression]) : D.Option[Expression] !{} =
    case (rules.locality, tree, filler)
        (Capacity(1), D.Some(Expr(false, parts, stack, xs)), D.Some(Expr(_, material, features, D.Nil))) =>
            let licensor <- unmark(stack)
            let filled <- unmark(features)
            case (licensor[1], filled[1])
                (Lic(Overt, f, _), Cat(category, original)) =>
                    let final <- last_licensee(original)
                    let exposed <- expose(final)
                    case exposed[1]
                        Lce(g, End) if g == f =>
                            let target = Hypothesis(category, original, final)
                            let found <- extract(target, 0, true, xs)
                            case found
                                D.Some((Waiting(Pending, "", _), others)) =>
                                    let text <- surface(material)
                                    let overt = Waiting(Pending, text, final)
                                    let ready <- derived(rules, parts, stack, D.Cons(overt, others))
                                    move(rules, ready)
                                _ =>
                                    return D.None
                        _ =>
                            return D.None
                _ =>
                    return D.None
        _ =>
            return D.None

# The suffix of a tail from its last licensee, with the marks of that licensee.
define last_licensee(tail : Tail) : Tail !{} =
    case tail
        Lce(_, End) =>
            return tail
        Specified(_, Lce(_, End)) =>
            return tail
        Lce(_, rest) =>
            last_licensee(rest)
        Specified(_, rest) =>
            last_licensee(rest)
        _ =>
            return tail
```

For the same analysis stated over input positions, see
[slash features in the chart](chart/attachment.qvr.md#slash-features). Since
`assume` introduces a hypothesis and no lexical entry does, hypotheses fall
outside the [`Tree`](derivations.qvr.md) type of explicit proofs.

## References

- Kobele, G. M. (2008). Across-the-board extraction in minimalist grammars. *Proceedings of the Ninth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+9)*, 113–120. [aclanthology.org/W08-2315](https://aclanthology.org/W08-2315/)

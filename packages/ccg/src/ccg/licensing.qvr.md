---
title: "Licensing a binary step"
description: "States the four conditions under which the proof checker combines two premises by a named binary rule, and the order in which it passes them."
---

A checker must decide when a named binary rule combines two derived items. The [proof checker](proof.qvr.md) replays a derivation one node at a time. At a binary node it holds two items, each of which pairs a category and an interpretation with the history of the rule that derived it, and it must decide whether the rule given at the node combines them. This module states that decision. The decision is local, since it consults the two premises and the grammar's settings and nothing else about the proof, and so it is stated apart from the replay.

## The four conditions

Write $\mathsf{Join}(\rho, \delta_1, \delta_2)$ for a binary node whose rule is the history $\rho$ and whose subproofs are $\delta_1$ and $\delta_2$. The step succeeds if four conditions hold:

1. the permission function accepts $\rho$ for the categories of the two premises, returning the kinds of crossing it admits;
2. the normal-form policy [allows](normal_form.qvr.md#local-restrictions) $\rho$ given the histories of the two premises;
3. the [category operation](rules.qvr.md) for $\rho$ is defined on the two categories under the grammar's spine and the admitted crossing; and
4. the [operation on terms](semantics.qvr.md#applying-a-rule-directly-to-terms) for $\rho$ is defined at the degree that $\rho$ specifies.

The conclusion then pairs the category from (3) with the term from (4) and records $\rho$ as its history. Condition (4) can fail only for composition and D, since the term operation for substitution is total.

In a backward combination, the primary functor occurs to the right of its argument. So that a restriction on the primary functor can be stated independently of where it occurs, `combine_in_order` passes the primary's category first to the permission function and its history first to the policy. In the [local grammar](examples/derivations.qvr.md#the-local-grammar), for instance, the permission function allows backward crossed composition if the targets of the two premises agree. The permission function can inspect only the rule and the categories, while the policy can further distinguish two premises of the same category by how they were derived.

With punctuation, the permission function receives the category of the expression to which the mark attaches, followed by the category of the mark itself. The direction of the rule specifies which side of the expression the mark occurs on, and the conclusion keeps the category and the interpretation of the expression. No category or term operation applies to a punctuation step, so conditions (1) and (2) alone decide it. A grammar whose permission function accepts every punctuation step thus lets any constituent stand in for a mark.

The fence below defines the `Item` family and `combine_in_order`, which takes the grammar's spine, its policy, its permission function, the rule and the two premises in surface order. It returns the conclusion, or `None` when one of the four conditions fails or when the rule is not composition, substitution, D or punctuation. The module contains no tests of its own. The [derivation tests](examples/derivations.qvr.md) exercise it through the proof checker, pairing accepted proofs with minimally different rejected ones.

```qvr
import categorial as C
import ccg.rules as R
import ccg.semantics as S
import ccg.normal_form as N
import std.data as D
import std.syntax.lambda as L

#! A premise or conclusion of a step: its category, its interpretation and
#! the history of the rule that derived it.
export family Item : Type
    constructor ItemAt : C.Category * L.Lambda.Term * N.History -> Item

# The direction of a binary rule tells us which premise to pass first.
define forwards(step : N.History) : D.Option[C.Direction] !{} =
    case step
        N.B(d, _) =>
            return D.Some(d)
        N.Substituted(d) =>
            return D.Some(d)
        N.Distributed(d, _) =>
            return D.Some(d)
        N.Punctuated(d) =>
            return D.Some(d)
        _ =>
            return D.None

define combine(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, step : N.History, primary : Item, secondary : Item) : D.Option[Item] !{} =
    let ItemAt(a, f, h) = primary
    let ItemAt(b, g, k) = secondary
    let admitted <- permit(step, a, b)
    let ok <- N.allows(policy, step, h, k)
    case admitted
        D.Some(choice) if ok =>
            case step
                N.B(d, n) =>
                    let result <- R.compose(d, n, spine, choice, a, b)
                    case result
                        D.Some(x) =>
                            let meaning <- S.compose_term(n, f, g)
                            case meaning
                                D.Some(t) =>
                                    return D.Some(ItemAt(x, t, step))
                                D.None =>
                                    return D.None
                        D.None =>
                            return D.None
                N.Substituted(d) =>
                    let result <- R.substitute(d, choice, a, b)
                    case result
                        D.Some(x) =>
                            let meaning <- S.substitute_term(f, g)
                            return D.Some(ItemAt(x, meaning, step))
                        D.None =>
                            return D.None
                N.Distributed(d, n) =>
                    let result <- R.lifted(d, n, a, b)
                    case result
                        D.Some(x) =>
                            let meaning <- S.lifted_term(n, f, g)
                            case meaning
                                D.Some(t) =>
                                    return D.Some(ItemAt(x, t, step))
                                D.None =>
                                    return D.None
                        D.None =>
                            return D.None
                N.Punctuated(_) =>
                    return D.Some(ItemAt(a, f, step))
                _ =>
                    return D.None
        _ =>
            return D.None

export define combine_in_order(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, step : N.History, left : Item, right : Item) : D.Option[Item] !{} =
    let side <- forwards(step)
    case side
        D.Some(C.Right) =>
            combine(spine, policy, permit, step, left, right)
        D.Some(C.Left) =>
            combine(spine, policy, permit, step, right, left)
        D.None =>
            return D.None
```

The [proof checker](proof.qvr.md#consuming-the-lexical-assignment) calls `combine_in_order` at each `Join`, and reports a step that it rejects as a `RuleFailed` over the span of the two premises.

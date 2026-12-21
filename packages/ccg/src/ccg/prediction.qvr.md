---
title: "Predictive composition"
description: "States Wittenburg's predictive combinators, their generalization to both directions and longer argument sequences, and subject prediction."
---

A grammar may want the constituents that composition derives without also deriving each of them twice. Composition adds derivations that have the same interpretation as one using application alone. [Wittenburg (1987)](https://doi.org/10.3115/981175.981186) proposes to avoid these semantically equivalent derivations by replacing composition with specialized *predictive* combinators, which apply only where the result of a composition is sought.

This module states those combinators as deduction signatures over the slashes of the [root module](../ccg.qvr.md). It first gives Wittenburg's two binary rules and his rule predicting a verb phrase from a subject. It then generalizes the binary rules to both directions and to secondary functors with up to three arguments, and it ends with the lambda terms that interpret the rules.

## Two predictive combinators

Suppose $Y/W$ and $W/Z$ occur next to one another, and a third expression seeks the category $Y/Z$ that ordinary composition would derive from the pair. Wittenburg's (9) and (11) let that expression combine with one member of the pair directly:

$$\frac{X/(Y/Z) \qquad Y/W}{X/(W/Z)} \qquad\qquad \frac{W/Z \qquad X\backslash(Y/Z)}{X\backslash(Y/W)}$$

The first is the all-forward instance of the [D combinator](../ccg.qvr.md#two-ways-of-transmitting-an-argument). The second is not its mirror image, since reversing every slash would change the category sought by the last word. In (11) the functor combines with the second member of the pair and is left seeking the first.

Wittenburg's rule (13) applies to a functor seeking a sentence that lacks an argument $Z$. Combining the functor with a subject $NP$ leaves it seeking a finite verb phrase $S\backslash NP$ that lacks the same $Z$:

$$\frac{X/(S/Z) \qquad NP}{X/((S\backslash NP)/Z)}$$

The fence below defines three signatures. `PredictionSchema` extends `ccg.DistributionSchema` with two rule schemata, `predict_backward` and `predict_forward`, each indexed by the number $n$ of arguments that the two premises share and by the direction $i$ of the slashes on those arguments. It selects no instance of either schema, so a grammar that extends it alone gains only application. `PredictiveComposition` selects rules (9) and (11): the instance of `forward_distribution` with $n = 1$ and both slashes forward, and the instance of `predict_backward` with $n = 1$ and a forward slash.

`SubjectPrediction` extends `categorial.Categorial` with rule (13). It declares neither $S$ nor $NP$. Its rule `predict_subject` takes the sentence and subject categories from a premise `subject_categories(Sentence, Subject)`, which has no span, and so the rule derives nothing until the grammar or the query supplies that fact. The [chart tests](examples/prediction.qvr.md#predicting-a-subject) compare two grammars with a common lexicon, only one of which extends `SubjectPrediction` and supplies `subject_categories(S, NP)`.

```qvr
# Prediction reuses the forward D schema of the root module for rule (9).
import categorial as C
import ccg as G
import ccg.readings as R
import std.syntax.lambda as L

export deduction signature PredictionSchema
    extends G.DistributionSchema
    rule predict_backward[n : Nat, i : C.Dir] : span(I, K, W |i Z ... n), span(K, J, Bwd(X, Y |i Z ... n)) |- span(I, J, Bwd(X, Fwd(Y, W)))
    rule predict_forward[n : Nat, i : C.Dir] : span(I, K, Fwd(X, Y |i Z ... n)), span(K, J, W |i Z ... n) |- span(I, J, Fwd(X, Bwd(Y, W)))

export deduction signature PredictiveComposition
    extends PredictionSchema
    rules forward_distribution[n == 1, i in {Fwd}, e in {Fwd}], predict_backward[n == 1, i in {Fwd}]

export deduction signature SubjectPrediction
    extends C.Categorial
    atoms subject_categories
    rule predict_subject : subject_categories(Sentence, Subject), span(I, K, Fwd(X, Fwd(Sentence, Z))), span(K, J, Subject) |- span(I, J, Fwd(X, Fwd(Bwd(Sentence, Subject), Z)))
```

## Predicting generalized composition

Wittenburg (1987, p. 78) considers prediction for forward composition of degree one. We generalize the analysis to both directions of composition and to a secondary functor that takes a nonempty sequence $\Gamma$ of arguments whose slashes all point the same way, writing $W\Gamma$ for the category $W$ followed by those arguments.

The table below lists the four predictions. Each row specifies a pair that would compose to yield $Y\Gamma$, and the two columns give the prediction made by a functor that seeks $Y\Gamma$ from the left of the pair and from its right, respectively.

| Missing constituent | Prefix predicts | Suffix predicts |
| --- | --- | --- |
| $Y/W \quad W\Gamma$ | $X/(Y\Gamma) \quad Y/W \Rightarrow X/(W\Gamma)$ | $W\Gamma \quad X\backslash(Y\Gamma) \Rightarrow X\backslash(Y/W)$ |
| $W\Gamma \quad Y\backslash W$ | $X/(Y\Gamma) \quad W\Gamma \Rightarrow X/(Y\backslash W)$ | $Y\backslash W \quad X\backslash(Y\Gamma) \Rightarrow X\backslash(W\Gamma)$ |

In each row, one prediction consumes the primary functor of the composition and leaves the predicting functor seeking $W\Gamma$, and the other consumes $W\Gamma$ and leaves it seeking the primary functor. The first kind is an instance of `forward_distribution` or `backward_distribution`, and the second is an instance of `predict_backward` or `predict_forward`.

Each prediction rebrackets a particular instance of composition followed by application. A grammar admitting both the prediction and ordinary $\mathbf{B}$ can thus assign two analyses to the same sequence, and the [proof counts](examples/prediction.qvr.md#reintroducing-ordinary-composition) find exactly two for a pair of strings at degree two. Whether a grammar selects a single analysis depends on its restrictions on other rules as well.

`GeneralizedPrediction`, defined in the fence below, selects the four rows for $\Gamma$ of one to three arguments and for either direction of the slashes in $\Gamma$. To change this bound or restrict the direction of the slashes, extend `PredictionSchema` and instantiate the relevant rows directly.

```qvr
export deduction signature GeneralizedPrediction
    extends PredictionSchema
    rules forward_distribution[n <= 3, e in {Fwd}] where n > 0, predict_backward[n <= 3] where n > 0
    rules backward_distribution[n <= 3, e in {Bwd}] where n > 0, predict_forward[n <= 3] where n > 0
```

## Readings of the predictive rules

The meanings of these rules follow from the same Curry-Howard reading as composition. A predictive rule combines a functor seeking $Y\Gamma$, with meaning $f$, and one member of the pair that would compose to $Y\Gamma$, and it leaves the functor seeking the other member $h$. For `predict_forward` and `predict_backward`, the member found is $W\Gamma$ with meaning $g$, and the reading applies $f$ to the composition of $h$ with $g$:

$$\lambda h.\ f\ (\lambda z_n \ldots z_1.\ h\ (g\ z_n \ldots z_1)).$$

For Wittenburg's subject rule, the member found is the subject $a$, and the verb phrase $h$ receives it after its own argument $z$, giving $\lambda h.\ f\ (\lambda z.\ h\ z\ a)$. The two distribution rows of the table have the reading of D, which [`ccg.readings`](readings.qvr.md#substitution-and-d) defines.

The fence below defines one operation for each number of shared arguments from one to three. `predict_1`, `predict_2` and `predict_3` take the readings in the order of the premises of `predict_forward`, with the functor first, and the `_left` variants take them in the order of `predict_backward`. `predict_subject` reads rule (13). Each operation is total and has no effects, and each builds its term with `predicted` or `subject_predicted` from `ccg.readings`.

The type checker establishes that each operation maps readings of the semantic types of its premises to a reading of the semantic type of its conclusion: for `predict_1`, from $(z \to y) \to r$ and $z \to w$ to $(w \to y) \to r$.

```qvr
export define predict_1[z : R.Ty, w : R.Ty, y : R.Ty, r : R.Ty](f : R.Reading(R.Arrow(R.Arrow(z, y), r)), g : R.Reading(R.Arrow(z, w))) : R.Reading(R.Arrow(R.Arrow(w, y), r)) !{} =
    let R.Read(t_f) = f
    let R.Read(t_g) = g
    let t <- R.predicted(R.One, t_f, t_g)
    return R.Read(t)

export define predict_1_left[z : R.Ty, w : R.Ty, y : R.Ty, r : R.Ty](g : R.Reading(R.Arrow(z, w)), f : R.Reading(R.Arrow(R.Arrow(z, y), r))) : R.Reading(R.Arrow(R.Arrow(w, y), r)) !{} =
    predict_1[z, w, y, r](f, g)

export define predict_2[z1 : R.Ty, z2 : R.Ty, w : R.Ty, y : R.Ty, r : R.Ty](f : R.Reading(R.Arrow(R.Arrow(z2, R.Arrow(z1, y)), r)), g : R.Reading(R.Arrow(z2, R.Arrow(z1, w)))) : R.Reading(R.Arrow(R.Arrow(w, y), r)) !{} =
    let R.Read(t_f) = f
    let R.Read(t_g) = g
    let t <- R.predicted(R.Two, t_f, t_g)
    return R.Read(t)

export define predict_2_left[z1 : R.Ty, z2 : R.Ty, w : R.Ty, y : R.Ty, r : R.Ty](g : R.Reading(R.Arrow(z2, R.Arrow(z1, w))), f : R.Reading(R.Arrow(R.Arrow(z2, R.Arrow(z1, y)), r))) : R.Reading(R.Arrow(R.Arrow(w, y), r)) !{} =
    predict_2[z1, z2, w, y, r](f, g)

export define predict_3[z1 : R.Ty, z2 : R.Ty, z3 : R.Ty, w : R.Ty, y : R.Ty, r : R.Ty](f : R.Reading(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), r)), g : R.Reading(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))))) : R.Reading(R.Arrow(R.Arrow(w, y), r)) !{} =
    let R.Read(t_f) = f
    let R.Read(t_g) = g
    let t <- R.predicted(R.Three, t_f, t_g)
    return R.Read(t)

export define predict_3_left[z1 : R.Ty, z2 : R.Ty, z3 : R.Ty, w : R.Ty, y : R.Ty, r : R.Ty](g : R.Reading(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w)))), f : R.Reading(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), r))) : R.Reading(R.Arrow(R.Arrow(w, y), r)) !{} =
    predict_3[z1, z2, z3, w, y, r](f, g)

export define predict_subject[z : R.Ty, s : R.Ty, n : R.Ty, r : R.Ty](f : R.Reading(R.Arrow(R.Arrow(z, s), r)), a : R.Reading(n)) : R.Reading(R.Arrow(R.Arrow(z, R.Arrow(n, s)), r)) !{} =
    let R.Read(t_f) = f
    let R.Read(t_a) = a
    let t <- R.subject_predicted(t_f, t_a)
    return R.Read(t)
```

The example below checks `predict_1`, `predict_1_left`, `predict_2`, `predict_3_left` and `predict_subject` against the displayed terms on the constants `f`, `g` and `a`. It also applies `predict_1` and `predict_subject` to the free variable with index zero, which remains free beneath each binder that the operation introduces.

```qvr example
let f = L.Const("f", L.Unknown("f"))
let g = L.Const("g", L.Unknown("g"))
let a = L.Const("a", L.Unknown("a"))
let v0 = L.Lambda.Term.var(0)
let v1 = L.Lambda.Term.var(1)
let v2 = L.Lambda.Term.var(2)
let v3 = L.Lambda.Term.var(3)
let one = predict_1[R.Entity, R.Entity, R.Truth, R.Truth](R.Read(f), R.Read(g))
expect R.term[R.Arrow(R.Arrow(R.Entity, R.Truth), R.Truth)](one) == L.Lam(L.App(f, L.Lam(L.App(v1, L.App(g, v0)))))
let one_left = predict_1_left[R.Entity, R.Entity, R.Truth, R.Truth](R.Read(g), R.Read(f))
expect R.term[R.Arrow(R.Arrow(R.Entity, R.Truth), R.Truth)](one_left) == L.Lam(L.App(f, L.Lam(L.App(v1, L.App(g, v0)))))
let free = predict_1[R.Entity, R.Entity, R.Truth, R.Truth](R.Read(v0), R.Read(v0))
expect R.term[R.Arrow(R.Arrow(R.Entity, R.Truth), R.Truth)](free) == L.Lam(L.App(v1, L.Lam(L.App(v1, L.App(v2, v0)))))
let two = predict_2[R.Entity, R.Entity, R.Entity, R.Truth, R.Truth](R.Read(f), R.Read(g))
expect R.term[R.Arrow(R.Arrow(R.Entity, R.Truth), R.Truth)](two) == L.Lam(L.App(f, L.Lam(L.Lam(L.App(v2, L.App(L.App(g, v1), v0))))))
let three = predict_3_left[R.Entity, R.Entity, R.Entity, R.Entity, R.Truth, R.Truth](R.Read(g), R.Read(f))
expect R.term[R.Arrow(R.Arrow(R.Entity, R.Truth), R.Truth)](three) == L.Lam(L.App(f, L.Lam(L.Lam(L.Lam(L.App(v3, L.App(L.App(L.App(g, v2), v1), v0)))))))
let subject = predict_subject[R.Entity, R.Truth, R.Entity, R.Truth](R.Read(f), R.Read(a))
expect R.term[R.Arrow(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth)), R.Truth)](subject) == L.Lam(L.App(f, L.Lam(L.App(L.App(v1, v0), a))))
let free_subject = predict_subject[R.Entity, R.Truth, R.Entity, R.Truth](R.Read(v0), R.Read(v0))
expect R.term[R.Arrow(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth)), R.Truth)](free_subject) == L.Lam(L.App(v1, L.Lam(L.App(L.App(v1, v0), v2))))
```

The subject rule has a premise that is not a span, the fact `subject_categories(S, NP)`. A proof query does not interpret a rule with such a premise, so `predict_subject` applies to proofs that a grammar builds without that fact, and the [chart tests](examples/prediction.qvr.md) count the derivations without reading them.

## References

- Wittenburg, K. (1987). Predictive combinators: A method for efficient processing of combinatory categorial grammars. *25th Annual Meeting of the Association for Computational Linguistics*, 73–80. [doi:10.3115/981175.981186](https://doi.org/10.3115/981175.981186)

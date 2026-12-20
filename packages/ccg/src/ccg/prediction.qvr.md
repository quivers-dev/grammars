---
title: "Predictive composition"
description: "States Wittenburg's predictive combinators, their generalization to both directions and longer argument sequences, and subject prediction."
---

Composition makes derivations plentiful, and many of the derivations it adds
have the same interpretation as one that uses application alone.
[Wittenburg (1987)](https://doi.org/10.3115/981175.981186) proposes to
avoid these semantically equivalent derivations by replacing composition with
specialized *predictive* combinators, which apply only where the result of a
composition is sought. This module states those combinators as chart
signatures over the slashes of the [root module](../ccg.qvr.md). We give
Wittenburg's two binary rules, generalize them to both directions and to
secondary functors with up to three arguments, and end with the rule that
predicts a verb phrase from a subject.

## Two predictive combinators

Suppose $Y/W$ and $W/Z$ occur next to one another, and a third expression
seeks the category $Y/Z$ that ordinary composition would derive from the
pair. Wittenburg's (9) and (11) let that expression combine with one member
of the pair directly:

$$\frac{X/(Y/Z) \qquad Y/W}{X/(W/Z)} \qquad\qquad \frac{W/Z \qquad X\backslash(Y/Z)}{X\backslash(Y/W)}$$

The first is the all-forward instance of the
[D combinator](../ccg.qvr.md#two-ways-of-transmitting-an-argument). The
second is not the mirror image of the first, since simply reversing the
slashes would change the category sought by the last word. It instead
combines the functor with the second member of the pair and leaves it
seeking the first.

Wittenburg's rule (13) applies to a functor seeking a sentence that lacks an
argument $Z$. Combining the functor with a subject $NP$ leaves it seeking a
finite verb phrase $S\backslash NP$ that lacks the same $Z$:

$$\frac{X/(S/Z) \qquad NP}{X/((S\backslash NP)/Z)}$$

The [chart tests](examples/prediction.qvr.md) compare two grammars with a
common lexicon. Only the grammar that extends `SubjectPrediction` allows
this inference, and it identifies $S$ and $NP$ as its sentence and subject
categories with the fact `subject_categories(S, NP)`.

```qvr
# Prediction reuses the forward D schema of the root module for rule (9).
import categorial as C
import ccg as G
import ccg.readings as R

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

Wittenburg (1987, p. 78) considers prediction for forward composition of
degree one. We generalize the analysis to both directions of composition,
allowing the secondary functor to take a nonempty sequence Γ of arguments
whose slashes all point the same way.

Each row of the table specifies a pair that would compose to yield `YΓ`. The
two columns give the predictions made by a functor that seeks `YΓ` from the
left and from the right, respectively.

| Missing constituent | Prefix predicts | Suffix predicts |
| --- | --- | --- |
| `Y/W WΓ` | `X/(YΓ) Y/W ⇒ X/(WΓ)` | `WΓ X\(YΓ) ⇒ X\(Y/W)` |
| `WΓ Y\W` | `X/(YΓ) WΓ ⇒ X/(Y\W)` | `Y\W X\(YΓ) ⇒ X\(WΓ)` |

Each prediction rebrackets a particular instance of composition followed by
application. A grammar admitting both the prediction and ordinary
$\mathbf{B}$ can thus assign two analyses to the same sequence, as the
[proof counts](examples/prediction.qvr.md#reintroducing-ordinary-composition)
show. Whether a grammar selects a single analysis depends on its
restrictions on other rules as well.

`GeneralizedPrediction` allows Γ to contain one to three arguments. To change
this bound or restrict the direction of the slashes, extend
`PredictionSchema` and instantiate the relevant rows directly.

```qvr
export deduction signature GeneralizedPrediction
    extends PredictionSchema
    rules forward_distribution[n <= 3, e in {Fwd}] where n > 0, predict_backward[n <= 3] where n > 0
    rules backward_distribution[n <= 3, e in {Bwd}] where n > 0, predict_forward[n <= 3] where n > 0
```

The meanings of these rules follow from the same Curry-Howard reading as
composition, as the next section shows.

## Readings of the predictive rules

A predictive rule combines a functor seeking $Y\Gamma$
with one member of the pair that would compose to $Y\Gamma$, and it leaves
the functor seeking the other member $h$. The reading applies $f$ to the
composition of $h$ with the member $g$ already found. For Wittenburg's
subject rule, the member found is the subject $a$, and the verb phrase $h$
receives it after its own argument $z$.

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

The subject rule has a premise that is not a span, the fact
`subject_categories(S, NP)`. A proof query cannot yet interpret a rule with
such a premise, so `predict_subject` applies to proofs that a grammar
builds without that fact, and the [chart tests](examples/prediction.qvr.md)
count the derivations without reading them.

## References

- Wittenburg, K. (1987). Predictive combinators: A method for efficient processing of combinatory categorial grammars. *25th Annual Meeting of the Association for Computational Linguistics*, 73–80. [doi:10.3115/981175.981186](https://doi.org/10.3115/981175.981186)

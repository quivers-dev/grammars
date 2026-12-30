---
title: "Adding a lexicon and a local rule"
description: "Builds a bare-noun grammar with a local rule and raising markers, then varies its semiring, its raising rule and its normal form."
---

A grammar can add its own rule and lexicon to the signatures of this package and change the way derivations are weighted. A grammar makes three choices that the [rule signatures](../../ccg.qvr.md) leave open: which rules it admits, what its lexicon assigns, and how it weights derivations.

To compare the predictions of two grammars for the same words, declare a signature for the categories they share and write a `lexicon` for that signature. Each grammar then extends the signature with the rules it licenses and selects a [semiring](https://quivers.dev/reference/qvr/semirings/) in which to weight derivations. We first build a grammar for bare nouns and vary its semiring. We then restrict type raising to the lexicon and compare two normal forms on a fixed lexicon.

To let a bare noun occur where a noun phrase is expected, as *dogs* does in *dogs bark*, the signature `Nominals` adds a rule `bare_noun` taking $N$ to $NP$. The lexicon `Names` specifies which entries can undergo forward or backward [type raising](../raising.qvr.md#type-raising). The entry for `a` bears the marker `RaiseRight(NP, S)`, which licenses $S/(S\backslash NP)$, and the entry for `b` bears `RaiseLeft(NP, S)`, which licenses $S\backslash(S/NP)$. The verbs `v` and `t` have the categories $S\backslash NP$ and $S/NP$, so each combines with one of the raised categories by application.

`Nominals` extends `RaisingMarkers`, which declares the two markers without a raising rule, so that the deductions below can vary the rule while holding the lexicon fixed. It also inherits ternary coordination, punctuation and harmonic composition of degree one.

```qvr
import ccg as C
import ccg.raising as R
import categorial as K
import ccg.bounded_normal_form as B
import ccg.normal_form as N
import std.semiring

object Token : FinSet 24
object Count : Real 1

# The local type change applies to nouns. The lexical entries for a and b
# specify the two directions of raising.
deduction signature Nominals
    extends R.RaisingMarkers, C.Coordination, R.Punctuation, K.HarmonicComposition[n <= 1]
    atoms NP, N
    rule bare_noun : span(I, J, N) |- span(I, J, NP)

lexicon Names for Nominals
    atoms a, b, c, d, f, g, h
    "a" : RaiseRight(NP, S) = a
    "b" : RaiseLeft(NP, S) = b
    "noun" : N = a
    "v" : Bwd(S, NP) = f
    "t" : Fwd(S, NP) = g
    "and" : Conj = c
    "start" : Initial = d
    "end" : Final = h
```

## Changing the semiring

A deduction assigns each derivation the product of the weights of its inferences and assigns the goal the sum over derivations, with the product and the sum taken in a [semiring](https://quivers.dev/reference/qvr/semirings/) that the grammar selects ([Goodman, 1999](https://aclanthology.org/J99-4004/)). With unit weights in the counting semiring $(\mathbb{N}, +, \times, 0, 1)$, the goal weight is the number of derivations. In the Viterbi semiring over log weights, $(\mathbb{R} \cup \lbrace -\infty \rbrace, \max, +, -\infty, 0)$, it is the log weight of the best derivation, which is zero if the grammar derives the sentence and every inference has unit weight.

The two deductions below extend `Nominals` with the lexicon `Names` and differ only in their semiring. The program `count` returns the goal weight of the first and `best` that of the second.

```qvr
deduction Sentences[W = std.semiring.Counting] : Token -> Token [start=S, depth=8]
    extends Nominals, R.TypeRaising
    lexicon Names

deduction Best[W = std.semiring.Viterbi] : Token -> Token [start=S, depth=8]
    extends Nominals, R.TypeRaising
    lexicon Names

program count : Token -> Count
    let chart = parse(Sentences, sentence)
    score total = chart.goal_weight()
    return total

program best : Token -> Count
    let chart = parse(Best, sentence)
    score maximum = chart.goal_weight()
    return maximum
```

The test that follows states the expected goal weight for eight inputs. The string *noun v* requires the local rule, while *a v* and *t b* require raising in opposite directions, and each has one proof. When the two conjuncts bear the same marker, coordination can precede or follow raising, which yields two proofs of *a and a v*. Conjuncts with different markers do not coordinate, and so *a and b v* has none.

The three proofs of *start a v* differ in what the initial punctuation mark attaches to: the expression bearing the raising marker, the result of raising, or the entire sentence. A final mark in *a v end* can attach to the verb or to the sentence, giving two proofs. The last expectation checks that the Viterbi weight of *a v* is zero.

```qvr
test "a downstream grammar chooses its raising targets and semiring" [numbers=float64] =
    expect count(sentence=["noun", "v"]) == 1 within 1e-9
    expect count(sentence=["a", "v"]) == 1 within 1e-9
    expect count(sentence=["t", "b"]) == 1 within 1e-9
    expect count(sentence=["a", "and", "a", "v"]) == 2 within 1e-9
    expect count(sentence=["a", "and", "b", "v"]) == 0 within 1e-9
    expect count(sentence=["start", "a", "v"]) == 3 within 1e-9
    expect count(sentence=["a", "v", "end"]) == 2 within 1e-9
    expect best(sentence=["a", "v"]) == 0 within 1e-9
```

## Restricting raising to the lexicon

The deduction `Lexical` below extends `R.LexicalRaising` in place of `R.TypeRaising`. The entries *a* and *b* still raise, but the coordination *a and a* does not raise as a unit, and so only one of the two derivations of *a and a v* remains. Similarly, an initial punctuation mark can attach to the raised subject or to the sentence, but a mark attached to *a* before raising yields an expression that is not a lexical entry, to which the rule does not apply. The test thus expects two proofs of *start a v*, where `Sentences` has three.

```qvr
deduction Lexical[W = std.semiring.Counting] : Token -> Token [start=S, depth=8]
    extends Nominals, R.LexicalRaising
    lexicon Names

program lexical_count : Token -> Count
    let chart = parse(Lexical, sentence)
    score total = chart.goal_weight()
    return total

test "only lexical entries raise" [numbers=float64] =
    expect lexical_count(sentence=["a", "v"]) == 1 within 1e-9
    expect lexical_count(sentence=["t", "b"]) == 1 within 1e-9
    expect lexical_count(sentence=["a", "and", "a", "v"]) == 1 within 1e-9
    expect lexical_count(sentence=["start", "a", "v"]) == 2 within 1e-9
```

## Changing the normal form at a fixed degree bound

Consider the sequence $A/B$, $(B/H)/D$, $(D/E)/F$. Combining the first two expressions by $\mathbf{B}^2$ gives $(A/H)/D$, which combines with the third by another forward composition of degree two to give $((A/H)/E)/F$. Combining the last two expressions first gives $((B/H)/E)/F$, and the final composition with $A/B$ would then have degree three.

When the degree is bounded at two, the only available analysis thus uses the result of a forward composition as the primary premise of another forward composition, which the directional restriction of [Eisner (1996)](https://doi.org/10.3115/981863.981874) excludes. The [degree-sensitive normal form](../bounded_normal_form.qvr.md#comparing-charts) retains that derivation because both compositions have degree two.

To isolate the effect of this restriction, which [Hockenmaier and Bisk (2010, §4.1)](https://aclanthology.org/C10-1053/) discuss, the two charts below receive the same lexical entries, including a final word `s` that takes the expected category $((A/H)/E)/F$ as its argument. Each entry has the mark `ot`, which the [normal-form signatures](../normal_form.qvr.md#the-directional-restriction) assign to a constituent that is not the result of a composition. The test checks that the chart `Strict`, which applies the directional restriction at bound two, finds no derivation of the four words and that the chart `Bounded` finds exactly one.

```qvr
deduction signature Inventory
    extends B.DegreeTwo
    atoms A, B, D, E, F, H

lexicon Chain for Inventory
    "a" : Fwd(A, B) = ot
    "b" : Fwd(Fwd(B, H), D) = ot
    "d" : Fwd(Fwd(D, E), F) = ot
    "s" : Bwd(S, Fwd(Fwd(Fwd(A, H), E), F)) = ot

deduction Strict[W = std.semiring.Counting] : Token -> Token [start=S, depth=10]
    extends Inventory, B.GeneralizedNormalForm[n <= 2]
    lexicon Chain

deduction Bounded[W = std.semiring.Counting] : Token -> Token [start=S, depth=10]
    extends Inventory, B.BoundedTwo
    lexicon Chain

program strict : Token -> Count
    let chart = parse(Strict, sentence)
    score total = chart.goal_weight()
    return total

program bounded : Token -> Count
    let chart = parse(Bounded, sentence)
    score total = chart.goal_weight()
    return total

test "at bound two the direction-only filter loses the sole B2 B2 proof" [numbers=float64] =
    expect strict(sentence=["a", "b", "d", "s"]) == 0 within 1e-9
    expect bounded(sentence=["a", "b", "d", "s"]) == 1 within 1e-9

deduction StrictThree[W = std.semiring.Counting] : Token -> Token [start=S, depth=10]
    extends Inventory, B.GeneralizedNormalForm[n <= 3]
    lexicon Chain

deduction BoundedThree[W = std.semiring.Counting] : Token -> Token [start=S, depth=10]
    extends Inventory, B.BoundedThree
    lexicon Chain

deduction FreeThree[W = std.semiring.Counting] : Token -> Token [start=S, depth=10]
    extends K.HarmonicComposition[n <= 3]
    atoms A, B, D, E, F, H, a, b, d, s
    lexicon
        "a" : Fwd(A, B) = a
        "b" : Fwd(Fwd(B, H), D) = b
        "d" : Fwd(Fwd(D, E), F) = d
        "s" : Bwd(S, Fwd(Fwd(Fwd(A, H), E), F)) = s

program strict_three : Token -> Count
    let chart = parse(StrictThree, sentence)
    score total = chart.goal_weight()
    return total

program bounded_three : Token -> Count
    let chart = parse(BoundedThree, sentence)
    score total = chart.goal_weight()
    return total

program free_three : Token -> Count
    let chart = parse(FreeThree, sentence)
    score total = chart.goal_weight()
    return total

test "at bound three the charts StrictThree and BoundedThree each keep one of the two derivations" [numbers=float64] =
    expect free_three(sentence=["a", "b", "d", "s"]) == 2 within 1e-9
    expect strict_three(sentence=["a", "b", "d", "s"]) == 1 within 1e-9
    expect bounded_three(sentence=["a", "b", "d", "s"]) == 1 within 1e-9
```

## The directional restriction at degree one

The sequence $S/B$, $B/D$, $D$ has two derivations in a chart with application and harmonic composition of degree one: $S/B$ applies to the result of applying $B/D$ to $D$, or composes with $B/D$ to give $S/D$, which then applies to $D$. [Eisner (1996, §4)](https://doi.org/10.3115/981863.981874) excludes the second, since the result of a forward composition serves there as the primary premise of forward application. The chart `Eisner` extends [`NormalForm`](../normal_form.qvr.md#the-directional-restriction) and the chart `Free` extends the same rules without marks, and both receive the same three words. The test checks that `Free` counts two derivations and `Eisner` one, and that a lexical functor applies to a lexical argument in `Eisner`, which needs the rule `fwd_app_ot` with both premises marked `ot`. In *yz xy zw w*, backward crossed composition of $Y/Z$ and $S\backslash Y$ gives $S/Z$ marked `bc`, which may apply to the $Z$ of *zw w* but whose forward composition with $Z/W$ is marked `fc` and cannot then apply to $W$, so `Eisner` counts one derivation, as a separate count of the twelve rules confirms.

```qvr
deduction signature Marked
    extends N.NormalForm
    atoms B, D, Y, Z, W

lexicon Pair for Marked
    "sb" : Fwd(S, B) = ot
    "bd" : Fwd(B, D) = ot
    "d" : D = ot
    "b" : B = ot
    "yz" : Fwd(Y, Z) = ot
    "xy" : Bwd(S, Y) = ot
    "zw" : Fwd(Z, W) = ot
    "w" : W = ot

deduction Eisner[W = std.semiring.Counting] : Token -> Token [start=S, depth=8]
    extends Marked
    lexicon Pair

deduction Free[W = std.semiring.Counting] : Token -> Token [start=S, depth=8]
    extends K.HarmonicComposition[n <= 1]
    atoms B, D, sb, bd, d
    lexicon
        "sb" : Fwd(S, B) = sb
        "bd" : Fwd(B, D) = bd
        "d" : D = d

program eisner : Token -> Count
    let chart = parse(Eisner, sentence)
    score total = chart.goal_weight()
    return total

program free : Token -> Count
    let chart = parse(Free, sentence)
    score total = chart.goal_weight()
    return total

test "the directional restriction keeps one of the two derivations of S/B B/D D" [numbers=float64] =
    expect free(sentence=["sb", "bd", "d"]) == 2 within 1e-9
    expect eisner(sentence=["sb", "bd", "d"]) == 1 within 1e-9
    expect eisner(sentence=["sb", "b"]) == 1 within 1e-9
    expect eisner(sentence=["b", "sb"]) == 0 within 1e-9
    expect eisner(sentence=["yz", "xy", "zw", "w"]) == 1 within 1e-9
    expect eisner(sentence=["yz", "xy", "w", "zw"]) == 0 within 1e-9

deduction signature InertMarked
    extends N.InertForm
    atoms B, D, Y, Z, W

lexicon InertPair for InertMarked
    "sb" : Fwd(S, B) = active
    "bd" : Fwd(B, D) = active
    "d" : D = active
    "yz" : Fwd(Y, Z) = active
    "xy" : Bwd(S, Y) = active
    "zw" : Fwd(Z, W) = active
    "w" : W = active

deduction InertChart[W = std.semiring.Counting] : Token -> Token [start=S, depth=8]
    extends InertMarked
    lexicon InertPair

program inert : Token -> Count
    let chart = parse(InertChart, sentence)
    score total = chart.goal_weight()
    return total

test "the chart InertForm keeps the derivation by two applications" [numbers=float64] =
    expect inert(sentence=["sb", "bd", "d"]) == 1 within 1e-9
    expect inert(sentence=["yz", "xy", "zw", "w"]) == 0 within 1e-9

deduction signature RaisingMarked
    extends N.RaisingForm
    atoms NP

lexicon RaisingNames for RaisingMarked
    "a" : RaiseRight(NP, S) = plain
    "b" : RaiseLeft(NP, S) = plain
    "n" : NP = plain
    "v" : Bwd(S, NP) = plain
    "t" : Fwd(S, NP) = plain
    "and" : Conj = plain
    "start" : Initial = plain
    "end" : Final = plain

deduction RaisingChart[W = std.semiring.Counting] : Token -> Token [start=S, depth=8]
    extends RaisingMarked
    lexicon RaisingNames

program raising : Token -> Count
    let chart = parse(RaisingChart, sentence)
    score total = chart.goal_weight()
    return total

test "the chart RaisingForm refuses raising a raised or coordinated subject and fixes the order of punctuation" [numbers=float64] =
    expect count(sentence=["a", "v"]) == 1 within 1e-9
    expect raising(sentence=["a", "v"]) == 0 within 1e-9
    expect raising(sentence=["t", "b"]) == 0 within 1e-9
    expect count(sentence=["a", "and", "a", "v"]) == 2 within 1e-9
    expect raising(sentence=["a", "and", "a", "v"]) == 1 within 1e-9
    expect raising(sentence=["start", "n", "v", "end"]) == 4 within 1e-9
```

For restrictions stated on the modes of slashes, as opposed to rule histories, see the [combinator tests](combinators.qvr.md). The [derivation tests](derivations.qvr.md) check certificates against charts of this kind.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Goodman, J. (1999). Semiring parsing. *Computational Linguistics*, 25(4), 573–606. [aclanthology.org/J99-4004](https://aclanthology.org/J99-4004/)
- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)

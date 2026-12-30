---
title: "The category that each combinator derives"
description: "Adds a selecting third word to check the exact category that each combinator yields in the unmarked and four-mode charts."
---

A chart reports a weight for its goal, and it does not report the categories that its combinators derive along the way. To check the category that a combinator yields, each test sentence thus adds a third word that selects a functor of exactly that category. Changing the order of the functor's arguments, or the direction or mode of one of its slashes, then prevents the grammar from deriving $S$. Counting derivations also distinguishes one use of a rule from two identical instances licensed by different schemata.

The two grammars below inherit rules from the [unmarked chart](../../ccg.qvr.md) and the [four-mode chart](../modal.qvr.md), respectively. In `Mixed`, for instance, the words `ab` and `buv` have the categories $A/B$ and $(B/U)\backslash V$, and `auv` has the category $S\backslash((A/U)\backslash V)$, so the three words derive $S$ just in case composing the first two at degree two yields $(A/U)\backslash V$. Every expectation below is a count of derivations for one sentence over these lexicons in the counting semiring. The expectations are that each combinator yields its category once and that a minimally different category yields none.

```qvr
# The last word selects the category that the first two words should derive.
import ccg as C
import ccg.raising as R
import ccg.modal as M
import categorial as K
import std.data as D
import std.semiring

object Word : FinSet 48
object Count : Real 1

deduction Mixed[W = std.semiring.Counting] : Word -> Word [start=S, depth=10]
    extends C.GeneralizedComposition, C.Substitution, C.CrossedSubstitution, C.Distribution
    atoms A, B, U, V, W, a, b, c, d
    lexicon
        "ab" : Fwd(A, B) = a
        "ba" : Bwd(A, B) = a
        "buv" : Bwd(Fwd(B, U), V) = b
        "buvw" : Fwd(Bwd(Fwd(B, U), V), W) = b
        "buu" : Fwd(Fwd(B, U), U) = b
        "auv" : Bwd(S, Bwd(Fwd(A, U), V)) = c
        "auvw" : Fwd(S, Fwd(Bwd(Fwd(A, U), V), W)) = c
        "auu" : Bwd(S, Fwd(Fwd(A, U), U)) = c
        "z" : Bwd(Fwd(A, B), U) = d
        "bu" : Bwd(B, U) = b
        "bv" : Bwd(B, V) = b
        "au" : Bwd(S, Bwd(A, U)) = c
        "dy" : Fwd(A, Bwd(B, U)) = a
        "dv" : Fwd(B, V) = b
        "duv" : Bwd(S, Fwd(A, Bwd(V, U))) = c
        "abu" : Bwd(Bwd(A, B), U) = d
        "buvw-f" : Bwd(Fwd(Fwd(B, U), V), W) = b
        "auvw-f" : Bwd(S, Bwd(Fwd(Fwd(A, U), V), W)) = c
```

## Testing permissions on the two premises

The categories in `Mixed` have unmarked slashes. `Modes` holds the arguments fixed and varies the permission on one slash at a time. The final words `au-h` and `au-x` differ in the mode they require on the result, $A/_{\diamond} U$ and $A/_{\times} U$, respectively, and so a sentence ending in one of them tests both whether the premises combine and which mode the combination yields.

The programs `count_mixed` and `count_modal` return the number of derivations of a sentence in `Mixed` and in `Modes`, respectively.

```qvr
deduction Modes[W = std.semiring.Counting] : Word -> Word [start=S, depth=10]
    extends M.ModalGeneralized, M.ModalDistribution, M.ModalRaising, M.ModalSubstitution
    atoms A, B, U, V, a, b, c
    atoms Unknown : Mode
    lexicon
        "ab" : ModeFwd(Free, A, B) = a
        "ba" : ModeBwd(Free, A, B) = a
        "ab-star" : ModeFwd(Star, A, B) = a
        "bu" : ModeFwd(Free, B, U) = b
        "bu-star" : ModeFwd(Star, B, U) = b
        "bu-h" : ModeFwd(Harmonic, B, U) = b
        "bu-x" : ModeFwd(Crossed, B, U) = b
        "au-h" : ModeBwd(Star, S, ModeFwd(Harmonic, A, U)) = c
        "au-x" : ModeBwd(Star, S, ModeFwd(Crossed, A, U)) = c
        "share" : ModeFwd(Free, ModeFwd(Harmonic, A, B), U) = a
        "share-outer" : ModeFwd(Star, ModeFwd(Harmonic, A, B), U) = a
        "share-inner" : ModeFwd(Free, ModeFwd(Star, A, B), U) = a
        "share-x" : ModeFwd(Free, ModeBwd(Crossed, A, B), U) = a
        "au-free" : ModeBwd(Star, S, ModeFwd(Free, A, U)) = c
        "unknown" : ModeFwd(Unknown, S, U) = a
        "star" : ModeFwd(Star, S, U) = a
        "u" : U = b
        "lift" : LiftRight(Star, U, S) = a
        "predicate" : ModeBwd(Star, S, U) = b
        "raised-star" : ModeBwd(Star, S, ModeFwd(Star, S, ModeBwd(Star, S, U))) = c
        "raised-free" : ModeBwd(Star, S, ModeFwd(Free, S, ModeBwd(Star, S, U))) = c
        "dy" : ModeFwd(Harmonic, A, ModeBwd(Crossed, B, V)) = a
        "d-check" : ModeBwd(Star, S, ModeFwd(Harmonic, A, ModeBwd(Crossed, U, V))) = c
        "buv" : ModeBwd(Star, ModeFwd(Free, B, U), V) = b
        "auv" : ModeBwd(Star, S, ModeBwd(Star, ModeFwd(Harmonic, A, U), V)) = c

program count_mixed : Word -> Count
    let chart = parse(Mixed, sentence)
    score count = chart.goal_weight()
    return count

program count_modal : Word -> Count
    let chart = parse(Modes, sentence)
    score count = chart.goal_weight()
    return count
```

## Independent slash directions

The mixed instances of [Eisner (1996, §2, (4))](https://doi.org/10.3115/981863.981874) transfer two arguments in the forward composition tested here and three in the backward one. Adding these instances to the grammar should leave the number of proofs for the wholly forward case at one, since the [mixed rules](../../ccg.qvr.md#mixed-directions) exclude the homogeneous assignments of directions. The fourth expectation pairs the mixed composition with a final word that selects two forward slashes, and finds no derivation.

In substitution, both premises require the same argument. In D, combining with the secondary functor changes the result of the argument sought by the primary, while leaving that argument's own requirements in place. The second test varies the categories to check both inferences: replacing the secondary $B\backslash U$ with $B\backslash V$ leaves substitution without a shared argument, and replacing $B/V$ with $B\backslash V$ reverses the outer slash of the result of D, which the final word does not select.

```qvr
test "mixed slashes preserve direction, and homogeneous spines occur once" [numbers=float64] =
    expect count_mixed(sentence=["ab", "buv", "auv"]) == 1 within 1e-9
    expect count_mixed(sentence=["auvw", "buvw", "ba"]) == 1 within 1e-9
    expect count_mixed(sentence=["ab", "buu", "auu"]) == 1 within 1e-9
    expect count_mixed(sentence=["ab", "buv", "auu"]) == 0 within 1e-9

test "S shares an argument while D embeds one" [numbers=float64] =
    expect count_mixed(sentence=["z", "bu", "au"]) == 1 within 1e-9
    expect count_mixed(sentence=["z", "bv", "au"]) == 0 within 1e-9
    expect count_mixed(sentence=["dy", "dv", "duv"]) == 1 within 1e-9
    expect count_mixed(sentence=["dy", "bv", "duv"]) == 0 within 1e-9
```

## Crossed composition, backward substitution and a degree-three spine

The tests above leave three rules of the unmarked chart without a sentence that needs them. In forward crossed composition, $A/B$ combines with $B\backslash U$ to give $A\backslash U$ ([Steedman & Baldridge, 2011](https://doi.org/10.1002/9781444395037.ch5)), which `au` selects. In backward substitution, $B\backslash U$ and $(A\backslash B)\backslash U$ share the argument $U$ and give $A\backslash U$ ([Steedman, 1987](https://doi.org/10.1007/BF00134555)). In the forward mixed composition of degree three, the two inner transferred slashes agree and the outer one differs, so $A/B$ and $((B/U)/V)\backslash W$ give $((A/U)/V)\backslash W$ ([Eisner, 1996, §2, (4)](https://doi.org/10.3115/981863.981874)), which `auvw-f` selects. Each sentence has exactly one derivation, and no other rule of `Mixed` combines its words.

```qvr
test "forward crossed composition, backward substitution and forward mixed degree three" [numbers=float64] =
    expect count_mixed(sentence=["ab", "bu", "au"]) == 1 within 1e-9
    expect count_mixed(sentence=["bu", "abu", "au"]) == 1 within 1e-9
    expect count_mixed(sentence=["abu", "bu", "au"]) == 0 within 1e-9
    expect count_mixed(sentence=["ab", "buvw-f", "auvw-f"]) == 1 within 1e-9
    expect count_mixed(sentence=["ba", "buvw-f", "auvw-f"]) == 0 within 1e-9
```

## Application, composition, raising and D

If one of the participating slashes bears a star, the functors cannot compose, even if the other slash is free. In the D example, the secondary slash has to be free, since the step requires both harmonic and crossed combination ([Hoyt & Baldridge, 2008, (26)](https://aclanthology.org/P08-1038/)). A slash whose mode is not one of the [four](../modal.qvr.md#the-four-modes), as in the entry `unknown`, does not license even application.

For raising, the sentence `lift predicate` checks that the slash embedded in the raised category bears the mode of the marker, since the predicate must match it exactly. The entries `raised-star` and `raised-free` select the raised category itself, with a star and a free outer slash, respectively. Only the first combines with it, and so the outer slash also bears the mode of the marker. The [conformance tests](conformance.qvr.md#the-modes-of-a-raised-category) check both slashes on the category that `raise_to` returns.

```qvr
test "both slashes must admit composition" [numbers=float64] =
    expect count_modal(sentence=["star", "u"]) == 1 within 1e-9
    expect count_modal(sentence=["lift", "predicate"]) == 1 within 1e-9
    expect count_modal(sentence=["lift", "raised-star"]) == 1 within 1e-9
    expect count_modal(sentence=["lift", "raised-free"]) == 0 within 1e-9
    expect count_modal(sentence=["ab", "buv", "auv"]) == 1 within 1e-9
    expect count_modal(sentence=["dy", "bu", "d-check"]) == 1 within 1e-9
    expect count_modal(sentence=["dy", "bu-h", "d-check"]) == 0 within 1e-9
    expect count_modal(sentence=["dy", "bu-x", "d-check"]) == 0 within 1e-9
    expect count_modal(sentence=["unknown", "u"]) == 0 within 1e-9
    expect count_modal(sentence=["ab", "bu", "au-h"]) == 1 within 1e-9
    expect count_modal(sentence=["ab", "bu-h", "au-h"]) == 1 within 1e-9
    expect count_modal(sentence=["ab-star", "bu", "au-h"]) == 0 within 1e-9
    expect count_modal(sentence=["ab", "bu-star", "au-h"]) == 0 within 1e-9
    expect count_modal(sentence=["ab", "bu-x", "au-h"]) == 0 within 1e-9
    expect count_modal(sentence=["bu-x", "ba", "au-x"]) == 1 within 1e-9
    expect count_modal(sentence=["bu-h", "ba", "au-x"]) == 0 within 1e-9
```

A free slash can participate in either kind of composition, and the slash
that a composition derives bears the mode of the rule that derived it. The
grammar `Quoted` below composes $S/S$ with itself, with both slashes free,
and its last word selects a result with a harmonic slash. The count of one
thus checks which marked slash the chart derives. `Quoted` also extends
`ModalReified`, and the last two expectations check that the quotation reads
the mode as the restriction `Restricted("Harmonic")` and the slash as a
forward category that bears it.

```qvr
deduction Quoted[W = std.semiring.Counting] : Word -> Word [start=S, depth=4]
    extends M.ModalReified, M.ModalComposition
    lexicon
        "f" : ModeFwd(Free, S, S) = S
        "g" : ModeBwd(Star, S, ModeFwd(Harmonic, S, S)) = S

program quoted_count : Word -> Count
    let chart = parse(Quoted, sentence)
    score total = chart.goal_weight()
    return total

test "harmonic composition of free slashes leaves a harmonic slash" [numbers=float64] =
    expect quoted_count(sentence=["f", "f", "g"]) == 1 within 1e-9
    let slash = Quoted.ModeFwd(Quoted.Harmonic, Quoted.S, Quoted.S)
    expect Quoted.Mode.quote(Quoted.Harmonic) == K.Restricted("Harmonic")
    expect Quoted.Item.quote(slash) == K.Forward(K.Restricted("Harmonic"), K.Atom("S"), K.Atom("S"))
```

## Checking the three slashes in S

Changing the mode on any one of three slashes can rule out [substitution](../modal.qvr.md#modal-substitution). When substitution succeeds, both the forward harmonic instance and the backward crossed instance retain the primary's free outer slash. Thus even the harmonic instance fails to combine with `au-h`, which requires the result to bear a harmonic slash.

```qvr
test "modal S checks both copies and retains the primary's outer mode" [numbers=float64] =
    expect count_modal(sentence=["share", "bu-h", "au-free"]) == 1 within 1e-9
    expect count_modal(sentence=["share", "bu-h", "au-h"]) == 0 within 1e-9
    expect count_modal(sentence=["share", "bu-star", "au-free"]) == 0 within 1e-9
    expect count_modal(sentence=["share-outer", "bu", "au-free"]) == 0 within 1e-9
    expect count_modal(sentence=["share-inner", "bu", "au-free"]) == 0 within 1e-9
    expect count_modal(sentence=["bu-x", "share-x", "au-free"]) == 1 within 1e-9
    expect count_modal(sentence=["bu-h", "share-x", "au-free"]) == 0 within 1e-9
```

## Binary coordination

In the binary analysis of [Hockenmaier and Bisk (2010, §2)](https://aclanthology.org/C10-1053/), the coordinator combines with the right conjunct before the resulting constituent combines with the left conjunct. Removing the coordinator prevents the first combination, while changing the category of one conjunct leaves the second without a match. The grammar `Two` below extends only [`BinaryCoordination`](../raising.qvr.md#binary-coordination), so its three counts depend on those two rules alone.

```qvr
deduction Two[W = std.semiring.Counting] : Word -> Word [start=S, depth=6]
    extends R.BinaryCoordination
    atoms X, a, b, c
    lexicon
        "s" : S = a
        "x" : X = b
        "and" : Conj = c

program count_two : Word -> Count
    let chart = parse(Two, sentence)
    score count = chart.goal_weight()
    return count

test "binary coordination requires matching conjuncts and a coordinator" [numbers=float64] =
    expect count_two(sentence=["s", "and", "s"]) == 1 within 1e-9
    expect count_two(sentence=["s", "and", "x"]) == 0 within 1e-9
    expect count_two(sentence=["s", "s"]) == 0 within 1e-9
```

A polymorphic coordinator gives the same three counts with application alone. `Poly` assigns *and* the category $(X \backslash X)/X$ for each $X$ in `Conjoinable`, so the coordinator takes the right conjunct by forward application and the result takes the left conjunct by backward application.

```qvr
deduction Poly[W = std.semiring.Counting] : Word -> Word [start=S, depth=6]
    extends K.Application
    atoms X, a, b, c
    categories Conjoinable = S, X
    lexicon
        "s" : S = a
        "x" : X = b
        "and" : ∀ Y in Conjoinable. Fwd(Bwd(Y, Y), Y) = c

program count_poly : Word -> Count
    let chart = parse(Poly, sentence)
    score count = chart.goal_weight()
    return count

test "a polymorphic coordinator needs only application" [numbers=float64] =
    expect count_poly(sentence=["s", "and", "s"]) == 1 within 1e-9
    expect count_poly(sentence=["x", "and", "x"]) == 0 within 1e-9
    expect count_poly(sentence=["s", "and", "x"]) == 0 within 1e-9
    expect count_poly(sentence=["s", "s"]) == 0 within 1e-9
```

## Three readings of a spine

The [spine signatures](../../ccg.qvr.md#mixed-directions) classify a forward composition of degree two as harmonic or crossed under three readings. In the lexicon below, `p` has the category $S/Y$, each of `ff`, `bf`, `fb` and `bb` has $Y$ under two transferred slashes whose directions its name spells, innermost first, and `u` and `v` provide the two arguments. Each chart extends one reading with its harmonic or its crossed instances, and the test counts the derivations of $S$ in each chart for the four secondaries.

```qvr
deduction signature SpineWords
    extends C.SpineSchema
    atoms Y, U, V, w

lexicon SpineLexicon for SpineWords
    "p" : Fwd(S, Y) = w
    "ff" : Fwd(Fwd(Y, U), V) = w
    "bf" : Fwd(Bwd(Y, U), V) = w
    "fb" : Bwd(Fwd(Y, U), V) = w
    "bb" : Bwd(Bwd(Y, U), V) = w
    "u" : U = w
    "v" : V = w

deduction InnermostHarmonicChart[W = std.semiring.Counting] : Word -> Word [start=S, depth=8]
    extends SpineWords, C.InnermostHarmonic
    lexicon SpineLexicon

deduction InnermostCrossedChart[W = std.semiring.Counting] : Word -> Word [start=S, depth=8]
    extends SpineWords, C.InnermostCrossed
    lexicon SpineLexicon

deduction UniformHarmonicChart[W = std.semiring.Counting] : Word -> Word [start=S, depth=8]
    extends SpineWords, C.UniformHarmonic
    lexicon SpineLexicon

deduction UniformCrossedChart[W = std.semiring.Counting] : Word -> Word [start=S, depth=8]
    extends SpineWords, C.UniformCrossed
    lexicon SpineLexicon

deduction AnyOppositeHarmonicChart[W = std.semiring.Counting] : Word -> Word [start=S, depth=8]
    extends SpineWords, C.AnyOppositeHarmonic
    lexicon SpineLexicon

deduction AnyOppositeCrossedChart[W = std.semiring.Counting] : Word -> Word [start=S, depth=8]
    extends SpineWords, C.AnyOppositeCrossed
    lexicon SpineLexicon

program innermost_harmonic : Word -> Count
    let chart = parse(InnermostHarmonicChart, sentence)
    score count = chart.goal_weight()
    return count

program innermost_crossed : Word -> Count
    let chart = parse(InnermostCrossedChart, sentence)
    score count = chart.goal_weight()
    return count

program uniform_harmonic : Word -> Count
    let chart = parse(UniformHarmonicChart, sentence)
    score count = chart.goal_weight()
    return count

program uniform_crossed : Word -> Count
    let chart = parse(UniformCrossedChart, sentence)
    score count = chart.goal_weight()
    return count

program any_opposite_harmonic : Word -> Count
    let chart = parse(AnyOppositeHarmonicChart, sentence)
    score count = chart.goal_weight()
    return count

program any_opposite_crossed : Word -> Count
    let chart = parse(AnyOppositeCrossedChart, sentence)
    score count = chart.goal_weight()
    return count

test "each reading of a spine admits its own harmonic and crossed compositions" [numbers=float64] =
    expect innermost_harmonic(sentence=["p", "ff", "v", "u"]) == 2 within 1e-9
    expect innermost_harmonic(sentence=["u", "p", "bf", "v"]) == 0 within 1e-9
    expect innermost_harmonic(sentence=["v", "p", "fb", "u"]) == 1 within 1e-9
    expect innermost_harmonic(sentence=["u", "v", "p", "bb"]) == 0 within 1e-9
    expect innermost_crossed(sentence=["p", "ff", "v", "u"]) == 1 within 1e-9
    expect innermost_crossed(sentence=["u", "p", "bf", "v"]) == 1 within 1e-9
    expect innermost_crossed(sentence=["v", "p", "fb", "u"]) == 0 within 1e-9
    expect innermost_crossed(sentence=["u", "v", "p", "bb"]) == 1 within 1e-9
    expect uniform_harmonic(sentence=["p", "ff", "v", "u"]) == 2 within 1e-9
    expect uniform_harmonic(sentence=["u", "p", "bf", "v"]) == 0 within 1e-9
    expect uniform_harmonic(sentence=["v", "p", "fb", "u"]) == 0 within 1e-9
    expect uniform_harmonic(sentence=["u", "v", "p", "bb"]) == 0 within 1e-9
    expect uniform_crossed(sentence=["p", "ff", "v", "u"]) == 1 within 1e-9
    expect uniform_crossed(sentence=["u", "p", "bf", "v"]) == 0 within 1e-9
    expect uniform_crossed(sentence=["v", "p", "fb", "u"]) == 0 within 1e-9
    expect uniform_crossed(sentence=["u", "v", "p", "bb"]) == 1 within 1e-9
    expect any_opposite_harmonic(sentence=["p", "ff", "v", "u"]) == 2 within 1e-9
    expect any_opposite_harmonic(sentence=["u", "p", "bf", "v"]) == 0 within 1e-9
    expect any_opposite_harmonic(sentence=["v", "p", "fb", "u"]) == 0 within 1e-9
    expect any_opposite_harmonic(sentence=["u", "v", "p", "bb"]) == 0 within 1e-9
    expect any_opposite_crossed(sentence=["p", "ff", "v", "u"]) == 1 within 1e-9
    expect any_opposite_crossed(sentence=["u", "p", "bf", "v"]) == 1 within 1e-9
    expect any_opposite_crossed(sentence=["v", "p", "fb", "u"]) == 1 within 1e-9
    expect any_opposite_crossed(sentence=["u", "v", "p", "bb"]) == 1 within 1e-9
```

The [conformance tests](conformance.qvr.md) compare the categories these rules derive directly, without a selecting word, and the [deeper examples](deeper.qvr.md) repeat the comparison at degrees beyond the finite schemata.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
- Steedman, M. (1987). Combinatory grammars and parasitic gaps. *Natural Language and Linguistic Theory*, 5(3), 403–439. [doi:10.1007/BF00134555](https://doi.org/10.1007/BF00134555)
- Steedman, M., & Baldridge, J. (2011). Combinatory categorial grammar. In R. D. Borsley & K. Börjars (Eds.), *Non-transformational syntax: Formal and explicit models of grammar* (pp. 181–224). Wiley-Blackwell. [doi:10.1002/9781444395037.ch5](https://doi.org/10.1002/9781444395037.ch5)

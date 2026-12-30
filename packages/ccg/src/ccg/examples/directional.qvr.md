---
title: "Inert slashes under crossed composition"
description: "Tests when crossed composition in O-CCG makes transferred slashes inert, starting from a published example and varying the degree bound."
---

In [O-CCG](../openccg.qvr.md#composition), a crossed composition makes all of its transferred slashes inert if any slash involved conflicts with the direction its type prefers. The condition is thus not local to a slash. In the example of [Kuhlmann, Koller, and Satta (2015, Example 11, (12)–(13))](https://doi.org/10.1162/COLI_a_00219), the secondary functor `long`, of category $(B\backslash V)\backslash U$, takes both arguments to its left, though the outer slash has a rightward type. This mismatch makes the inner slash inert even though its own direction agrees with its type. Removing the outer slash, as in `short`, should thus restore the activity of the inner slash in the result.

As in the [combinator tests](combinators.qvr.md), a final word selects the expected category. The words `plus` and `minus` seek $A\backslash V$ with an active and an inert slash, respectively, and `both` and `partial` differ in whether the inner of two transferred slashes is inert. The grammar `Two` extends `Schema` with composition up to degree two and counts proofs.

The first test expects one proof of *p long both* and none of *p long partial*, so both transferred slashes are inert after the mismatched composition. It expects one proof of *p short plus* and none of *p short minus*, so the slash of `short` stays active when no slash conflicts with its type.

```qvr
import ccg.openccg as O
import std.semiring

object Word : FinSet 24
object Count : Real 1

deduction Two[W = std.semiring.Counting] : Word -> Word [start=S, depth=16, tolerance=0.0]
    extends O.Schema
    atoms A, B, U, V, a, b, c
    rules transfer[n <= 2] where n > 0
    lexicon
        "p" : ModeFwd(Mark(Active, CrossRight), A, B) = a
        "wrong" : ModeFwd(Mark(Active, FreeLeft), A, B) = a
        "short" : ModeBwd(Mark(Active, CrossLeft), B, V) = b
        "long" : ModeBwd(Mark(Active, CrossRight), ModeBwd(Mark(Active, CrossLeft), B, V), U) = b
        "plus" : ModeBwd(Mark(Active, Star), S, ModeBwd(Mark(Active, CrossLeft), A, V)) = c
        "minus" : ModeBwd(Mark(Active, Star), S, ModeBwd(Mark(Inert, CrossLeft), A, V)) = c
        "both" : ModeBwd(Mark(Active, Star), S, ModeBwd(Mark(Inert, CrossRight), ModeBwd(Mark(Inert, CrossLeft), A, V), U)) = c
        "partial" : ModeBwd(Mark(Active, Star), S, ModeBwd(Mark(Inert, CrossRight), ModeBwd(Mark(Active, CrossLeft), A, V), U)) = c
        "app" : ModeFwd(Mark(Active, FreeLeft), S, U) = a
        "blocked" : ModeFwd(Mark(Inert, FreeLeft), S, U) = a
        "u" : U = b

program count : Word -> Count
    let chart = parse(Two, sentence)
    score total = chart.goal_weight()
    return total

test "a contrary outer slash changes the status of both transferred slashes" [numbers=float64, fuel=4000000] =
    expect count(sentence=["p", "long", "both"]) == 1 within 1e-9
    expect count(sentence=["p", "long", "partial"]) == 0 within 1e-9
    expect count(sentence=["p", "short", "plus"]) == 1 within 1e-9
    expect count(sentence=["p", "short", "minus"]) == 0 within 1e-9
```

## Activity on the primary

With `wrong` as the primary, the mismatch comes from the primary slash itself, a forward slash whose type prefers the left. Even the shorter secondary premise then yields an inert slash in the result. The constituent with that slash can serve as the argument of `minus`, though it cannot itself apply. Compare `app` and `blocked`, which differ only in the activity of the slash and of which only the first applies to its argument.

```qvr
test "preference affects crossed B and activity affects application" [numbers=float64, fuel=4000000] =
    expect count(sentence=["wrong", "short", "minus"]) == 1 within 1e-9
    expect count(sentence=["wrong", "short", "plus"]) == 0 within 1e-9
    expect count(sentence=["app", "u"]) == 1 within 1e-9
    expect count(sentence=["blocked", "u"]) == 0 within 1e-9
```

## Changing the degree bound

The [independent tests](../../../checks/test_ccg_formalisms.py) compare grammars allowing composition up to degree one, two, or three, and at any degree. The four grammars share a primary functor with a free forward slash, and the secondary category varies over every sequence of one to four free slashes. In the grammar without a bound on degree, composition still requires those slashes to point in a uniform direction. A two-word input makes the categories that the rules derive directly comparable with the expected ones.

Each expectation in this example concerns one string or one pair of categories. For substitution over the same slash types, see the [substitution examples](opensubstitution.qvr.md).

## References

- Kuhlmann, M., Koller, A., & Satta, G. (2015). Lexicalization and generative power in CCG. *Computational Linguistics*, 41(2), 187–219. [doi:10.1162/COLI_a_00219](https://doi.org/10.1162/COLI_a_00219)

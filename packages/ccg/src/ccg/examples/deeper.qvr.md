---
title: "Composing across four mixed slashes"
description: "Derives a degree-four composition with the recursive chart, lifts D twice, and checks which slash modes license each step."
---

Some derivations need composition at a degree beyond the [finite schemata](../../ccg.qvr.md#mixed-directions), which stop at degree three. The last word of the first test, `check`, requires a functor with four arguments whose slashes alternate in direction, $(((A/U)\backslash V)/U)\backslash V$. Deriving this category from `p`, of category $A/B$, and `g`, of category $(((B/U)\backslash V)/U)\backslash V$, takes a composition of degree four, and so the grammar `Deep` extends the [recursive chart](../spines.qvr.md). The sections that follow [lift D twice](#lifting-d-twice) and test [which slash licenses each step](#the-slash-that-licenses-each-step) under the four modes.

The chart checker treats the unary rules as potential cycles. Each application of these rules, though, consumes either a slash on the secondary functor or a stack entry, so `Deep` sets the tolerance to zero and allows enough iterations to remove and restore the four arguments.

The test below counts the proofs of four strings. It expects one proof of *p g check*, none when `wrong` replaces `check` and thereby reverses one slash of the category sought, one proof when `g` composes backward with `left`, and one proof of the degree-one composition *p fun zero*.

```qvr
import ccg.spines as R
import std.semiring

object Word : FinSet 16
object Count : Real 1

deduction signature Inventory
    extends R.PlainStack
    atoms A, B, U, V, T, a, b, c

lexicon Shared for Inventory
    "p" : Fwd(A, B) = a
    "left" : Bwd(A, B) = a
    "inner" : Fwd(A, Bwd(Fwd(B, U), V)) = a
    "rev" : Bwd(A, Bwd(Fwd(B, U), V)) = a
    "fun" : Fwd(B, T) = b
    "d" : Bwd(S, Fwd(A, Bwd(Fwd(T, U), V))) = c
    "zero" : Bwd(S, Fwd(A, T)) = c
    "g" : Bwd(Fwd(Bwd(Fwd(B, U), V), U), V) = b
    "check" : Bwd(S, Bwd(Fwd(Bwd(Fwd(A, U), V), U), V)) = c
    "wrong" : Bwd(S, Bwd(Bwd(Bwd(Fwd(A, U), V), U), V)) = c

deduction Deep[W = std.semiring.Counting] : Word -> Word [start=S, depth=16, tolerance=0.0]
    extends Inventory, R.RecursiveComposition
    lexicon Shared

program count : Word -> Count
    let chart = parse(Deep, sentence)
    score total = chart.goal_weight()
    return total

test "a four-argument mixed composition has a single proof" [numbers=float64, fuel=4000000] =
    expect count(sentence=["p", "g", "check"]) == 1 within 1e-9
    expect count(sentence=["p", "g", "wrong"]) == 0 within 1e-9
    expect count(sentence=["g", "left", "check"]) == 1 within 1e-9
    expect count(sentence=["p", "fun", "zero"]) == 1 within 1e-9
```

## Lifting D twice

The functor `inner` requires an argument of category $(B/U)\backslash V$. Lifting twice changes the result of this embedded functor from $B$ to $T$, yielding $(T/U)\backslash V$ with both arguments in their original positions, as the [iterated rule](../spines.qvr.md#iterating-the-lift-inside-d) specifies. The grammar `Lift` uses the same lexicon with only the D rules and application.

The test expects one proof with `inner` as a forward primary and one with `rev` as a backward primary. It expects none of *inner fun zero*, since D yields $A/((T/U)\backslash V)$ and `zero` seeks $A/T$. And it expects none of *p fun zero*, so the degree-one composition of the first test is not available as a D step of degree zero.

```qvr
deduction Lift[W = std.semiring.Counting] : Word -> Word [start=S, depth=16, tolerance=0.0]
    extends Inventory, R.LiftedDistribution
    lexicon Shared

program lift : Word -> Count
    let chart = parse(Lift, sentence)
    score total = chart.goal_weight()
    return total

test "a primary argument with two slashes is lifted in either direction" [numbers=float64, fuel=4000000] =
    expect lift(sentence=["inner", "fun", "d"]) == 1 within 1e-9
    expect lift(sentence=["fun", "rev", "d"]) == 1 within 1e-9
    expect lift(sentence=["inner", "fun", "zero"]) == 0 within 1e-9
    expect lift(sentence=["p", "fun", "zero"]) == 0 within 1e-9
```

## The slash that licenses each step

The grammar `Marked` gives the same words slash modes. When `p` and `g` compose at degree three, the innermost slash changes from free to harmonic, while the two outer slashes retain their stars. Replacing the free innermost slash with a star, as in `g*`, blocks the composition.

In the D derivation, the two embedded slashes of `inner` require different permissions, since the forward slash of the secondary agrees in direction with one and disagrees with the other. Thus `fun` combines with `inner` because its free slash licenses both lifts, as required by the [modal rules for D](../modal.qvr.md#d-and-type-raising), and the harmonic and crossed variants `h` and `x` each fail at least one of them.

```qvr
deduction Marked[W = std.semiring.Counting] : Word -> Word [start=S, depth=16, tolerance=0.0]
    extends R.RecursiveModalComposition, R.LiftedModalDistribution
    atoms A, B, U, V, T, a, b, c
    lexicon
        "p" : ModeFwd(Free, A, B) = a
        "g" : ModeFwd(Star, ModeBwd(Star, ModeFwd(Free, B, U), V), U) = b
        "g*" : ModeFwd(Star, ModeBwd(Star, ModeFwd(Star, B, U), V), U) = b
        "screen" : ModeBwd(Star, S, ModeFwd(Star, ModeBwd(Star, ModeFwd(Harmonic, A, U), V), U)) = c
        "inner" : ModeFwd(Harmonic, A, ModeBwd(Crossed, ModeFwd(Harmonic, B, U), V)) = a
        "fun" : ModeFwd(Free, B, T) = b
        "h" : ModeFwd(Harmonic, B, T) = b
        "x" : ModeFwd(Crossed, B, T) = b
        "d" : ModeBwd(Star, S, ModeFwd(Harmonic, A, ModeBwd(Crossed, ModeFwd(Harmonic, T, U), V))) = c

program marked : Word -> Count
    let chart = parse(Marked, sentence)
    score total = chart.goal_weight()
    return total

test "only B ignores the two outer markings" [numbers=float64, fuel=4000000] =
    expect marked(sentence=["p", "g", "screen"]) == 1 within 1e-9
    expect marked(sentence=["p", "g*", "screen"]) == 0 within 1e-9
    expect marked(sentence=["inner", "fun", "d"]) == 1 within 1e-9
    expect marked(sentence=["inner", "h", "d"]) == 0 within 1e-9
    expect marked(sentence=["inner", "x", "d"]) == 0 within 1e-9
```

Each expectation in this example is a proof count for one string in one small lexicon. The [conformance tests](conformance.qvr.md#degree-and-arity) obtain the degree-four category from the category operation directly.

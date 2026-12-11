# Testing Lambek–Grishin interaction

Does deriving a sentence with two quantified noun phrases require interaction
between the residuated and coresiduated connectives? For the lexical assignments
below, the residuated connectives alone suffice. To isolate the contribution of
the interaction rules, we thus turn to sequents involving a coproduct.

## Two quantified arguments

Following [Kokke (2017, §5)](https://arxiv.org/abs/1709.00728), we assign
*someone* and *everyone* the product of a determiner and a noun, and *loves* a
category that takes its object on the right and its subject on the left. This
assignment predicts that we can derive *someone loves everyone* but leaves open
which quantifier takes wider scope.

```qvr
import tlg.grishin as G
import std.semiring

object Word : FinSet 16

deduction Scope[W = std.semiring.Boolean] : Word -> Word [start=S, depth=18]
    extends G.LG
    atoms N, NP, someone, loves, everyone
    lexicon
        "someone" : Lex(Times(Fwd(NP, N), N)) = someone
        "loves" : Lex(Fwd(Bwd(S, NP), NP)) = loves
        "everyone" : Lex(Times(Fwd(NP, N), N)) = everyone

define sentence(words : String[Fin 3]) : Bool !{} =
    let goals <- Scope.goals(words, Scope.weighted_nil)
    case goals
        Scope.weighted_cons(_, yes, _) =>
            return yes
        Scope.weighted_nil =>
            return false

test "two quantified arguments combine with the transitive verb" =
    expect sentence(words=["someone", "loves", "everyone"])
    expect not sentence(words=["someone", "everyone", "loves"])
```

## Asking about two formulas

To check the algebraic rules independently of how the sentence chart forms a
product of adjacent words, we extend `G.Coresiduation` with a rule that treats
the two input tokens as names for an antecedent and a succedent. Completing the
span then requires a proof of the sequent they name.

```qvr
deduction signature Query
    extends G.Coresiduation
    atoms P, Q, R, Given, Target, query
    rule combine : span(I, K, Given(A)), span(K, J, Target(B)) |- query(I, J, A, B)
    rule seek : query(I, J, A, B) |- need(A, B)
    rule accept : query(I, J, A, B), done(A, B) |- span(I, J, S)
```

## A common premise

Let A be P, B be Q, C be `MinusRight(Times(P,Q),R)`, and D be R. By
coresiduation, proving `Times(A,B) ⇒ Plus(C,D)` reduces to proving `C ⇒ C`.
Pairing `left1`, `left2`, `right1`, and `right2` with `a`, `b`, `c`, and `d`,
respectively, gives us the conclusions of the four interaction rules applied to
this common premise.

```qvr
lexicon Sequents for Query
    atoms label
    "pq" : Given(Times(P, Q)) = label
    "dual" : Target(Plus(MinusRight(Times(P, Q), R), R)) = label
    "left1" : Given(MinusLeft(P, MinusRight(Times(P, Q), R))) = label
    "left2" : Given(MinusLeft(Q, MinusRight(Times(P, Q), R))) = label
    "right1" : Given(MinusRight(Q, R)) = label
    "right2" : Given(MinusRight(P, R)) = label
    "a" : Target(Fwd(R, Q)) = label
    "b" : Target(Bwd(R, P)) = label
    "c" : Target(Bwd(MinusRight(Times(P, Q), R), P)) = label
    "d" : Target(Fwd(MinusRight(Times(P, Q), R), Q)) = label
    "flipped" : Target(Plus(R, MinusRight(Times(P, Q), R))) = label
    "other" : Given(P) = label
    "left" : Target(Plus(Q, MinusLeft(P, Q))) = label
    "swap" : Target(Times(Q, P)) = label
```

## Holding the lexicon fixed

The two grammars differ only in whether they import the interaction rules, with
`Full` importing all four. Since each deduction generates its own type for
complete goals, we need a separate function to extract the Boolean answer for
each grammar.

```qvr
deduction Independent[W = std.semiring.Boolean] : Word -> Word [start=S, depth=18]
    extends Query
    lexicon Sequents

deduction Full[W = std.semiring.Boolean] : Word -> Word [start=S, depth=18]
    extends Query, G.Interaction
    lexicon Sequents

define independent(x : String, y : String) : Bool !{} =
    let goals <- Independent.goals([x, y], Independent.weighted_nil)
    case goals
        Independent.weighted_cons(_, yes, _) =>
            return yes
        Independent.weighted_nil =>
            return false

define full(x : String, y : String) : Bool !{} =
    let goals <- Full.goals([x, y], Full.weighted_nil)
    case goals
        Full.weighted_cons(_, yes, _) =>
            return yes
        Full.weighted_nil =>
            return false
```

## Direction and order

In changing from a right to a left difference, we also change which side of the
coproduct contains the subtrahend. Reversing the coproduct alone should thus
fail. We can also ask whether adding interaction in `Full` licenses free exchange
of the factors of a product.

```qvr
test "coapplication has a direction even without interaction" =
    expect independent("pq", "dual")
    expect independent("other", "left")
    expect not independent("pq", "flipped")
    expect not full("pq", "swap")
```

## Four contrasts

Each pair must yield a proof in `Full` and fail to yield one in `Independent`. If
a pair succeeded in both grammars, we could establish its conclusion by
coresiduation alone and would thus learn little about the corresponding
interaction rule.

```qvr
test "all four Grishin distributives have the same product to coproduct premise" =
    expect full("left1", "a")
    expect full("left2", "b")
    expect full("right1", "c")
    expect full("right2", "d")
    expect not independent("left1", "a")
    expect not independent("left2", "b")
    expect not independent("right1", "c")
    expect not independent("right2", "d")
```

# Selection and successive movement

Extending `M.Move` gives this grammar both the movement rules and the selection
and completion rules inherited from `M.Merge`. The two generated slots
illustrate how a grammar can distinguish the features of different movers,
though the chart here provides an interval for only one mover at a time.

```qvr
import mg as M
import std.semiring

$M.declare(SeqCons("Wh", SeqCons("Case", SeqNil)))

define displaced() : Movers !{} =
    return Slots(CarryWh(0, 1), EmptyCase)
```

## The lexicon

The entries for `see` and `saw` differ in which side of the verb the argument
occupies. The contrast between `ask` and `ask_twice` concerns how many licensees
the argument must check. While `ask` checks wh directly, `ask_twice` first
checks case, exposing wh on the same chain.

Since the compiler conservatively treats the movement rule as potentially
recursive even though it consumes a feature, we set the tolerance to zero to
obtain exact counts.

```qvr
object Word : FinSet 16
object Count : Real 1

deduction Grammar[W = std.semiring.Counting] : Word -> Word [start=S, depth=10, tolerance=0.0]
    extends M.Move
    atoms D, Wh, Case, see, saw, ask, ask_twice, kim, who, whom
    lexicon
        "see" : next(Sel(D), next(Cat(S), end)) = see
        "saw" : next(LeftSel(D), next(Cat(S), end)) = saw
        "ask" : next(Sel(D), next(Lic(Wh), next(Cat(S), end))) = ask
        "ask_twice" : next(Sel(D), next(Lic(Case), next(Lic(Wh), next(Cat(S), end)))) = ask_twice
        "Kim" : next(Cat(D), end) = kim
        "who" : next(Cat(D), next(Lce(Wh), end)) = who
        "whom" : next(Cat(D), next(Lce(Case), next(Lce(Wh), end))) = whom

program derivations : Word -> Count
    let chart = parse(Grammar, sentence)
    score count = chart.goal_weight()
    return count
```

## Order and the last licensee

Reversing the order of the verb and its argument changes which of the two
directional entries can combine with that argument. For a wh word that must also
check case, both steps of Move are necessary, since an outstanding requirement
prevents the chart from deriving a complete goal.

```qvr
test "selection respects direction" [numbers=float64] =
    expect derivations(sentence=["see", "Kim"]) == 1 within 1e-9
    expect derivations(sentence=["Kim", "saw"]) == 1 within 1e-9
    expect derivations(sentence=["Kim", "see"]) == 0 within 1e-9

test "the licensee stack must match every licensor" [numbers=float64] =
    expect derivations(sentence=["who", "ask"]) == 1 within 1e-9
    expect derivations(sentence=["whom", "ask_twice"]) == 1 within 1e-9
    expect derivations(sentence=["whom", "ask"]) == 0 within 1e-9
    expect derivations(sentence=["ask", "who"]) == 0 within 1e-9
```

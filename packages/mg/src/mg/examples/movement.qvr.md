---
title: "Selection and successive movement"
description: "Builds a small chart grammar in which selector direction fixes word order and a phrase with two licensees moves twice."
---

The direction of a selector and the licensees of a phrase determine where the phrase is pronounced. A small grammar with movement has a verb, an
argument, and a licensor that fronts the argument. This example builds such a
grammar on the [chart signatures](../chart.qvr.md) and uses it to check, on
eight strings, (i) that the direction of a selector determines word order;
(ii) that a phrase with two licensees must be attracted twice, once for
each; and (iii) that a store holds at most one mover per licensee. The tests
count derivations, and so each expectation of one also checks that the grammar
is unambiguous on the string in question.

## Declaring the movers

The grammar extends four chart signatures: `C.Flexible` lets each selector
state its own direction, `C.Transparent` lets movers leave a specifier,
`C.Shortest` imposes the Shortest Move Constraint, and `C.Movement` adds the
rules of Move. The call to
[`M.declare`](../../mg.qvr.md#a-typed-inventory-of-movers) generates a typed
slot for each of the two licensees, `Wh` and `Case`. Under the Shortest Move
Constraint, a store holds at most one mover per licensee, and so the slots
describe any store of this grammar: the value
`Slots(CarryWh(0, 1), EmptyCase)` describes a store whose wh mover is the
constituent from position 0 to position 1 and which has no case mover.

The rules of the chart use their own recursive store and do not read the
slots. The definition `displaced` thus only illustrates
the generated type, and the checker establishes that it is a well-typed
`Movers` value.

```qvr
import mg as M
import mg.chart as C
import mg.chart.spellout as Spellout
import std.semiring

$M.declare(SeqCons("Wh", SeqCons("Case", SeqNil)))

define displaced() : Movers !{} =
    return Slots(CarryWh(0, 1), EmptyCase)
```

## The lexicon

The lexicon contrasts entries along two dimensions. The verbs *see* and *saw*
differ only in the side on which they take their argument, *see* by the
status of its head and *saw* on its left,

$$
\textit{see} :: {=}d\ s
\qquad
\textit{saw} :: {\Leftarrow}d\ s ,
$$

and the nominals differ in how many licensees they have: *Kim* has none, *who*
has ${-}\mathit{wh}$, and *whom* has ${-}\mathit{case}\ {-}\mathit{wh}$. The
verbs *ask* and *ask_twice* have the matching licensors, ${+}\mathit{wh}$ and
${+}\mathit{case}\ {+}\mathit{wh}$. Checking case on *whom* is an instance of
`move_again`: the phrase returns to the store and exposes ${-}\mathit{wh}$.
The verb *ask_both* selects two arguments and has two wh licensors,
${=}d\ {=}d\ {+}\mathit{wh}\ {+}\mathit{wh}\ s$, so that it would front two wh
phrases if a store could hold both.

The deduction is evaluated under the counting
[semiring](https://quivers.dev/reference/qvr/semirings/), in which the weight
of the goal is the number of derivations, and the tolerance is zero so that
the counts are exact. The rule `requested_goal` declares $S$ as the goal
category. `derivations` returns the count for a sentence.

```qvr
object Word : FinSet 16
object Count : Real 1

deduction Grammar[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends C.Flexible, C.Transparent, C.Shortest, C.Movement, Spellout.Cycles
    rule requested_goal : |- goal_category(S)
    atoms D, Wh, Case, see, saw, ask, ask_twice, ask_both, ask_cycle, see_cycle, kim, who, whom, whose
    lexicon
        "see" : next(Sel(D), next(Cat(S), end)) = see
        "saw" : next(LeftSel(D), next(Cat(S), end)) = saw
        "ask" : next(Sel(D), next(Lic(Wh), next(Cat(S), end))) = ask
        "ask_twice" : next(Sel(D), next(Lic(Case), next(Lic(Wh), next(Cat(S), end)))) = ask_twice
        "ask_both" : next(Sel(D), next(Sel(D), next(Lic(Wh), next(Lic(Wh), next(Cat(S), end))))) = ask_both
        "ask_cycle" : next(Sel(D), next(Cycle(Wh), next(Lic(Wh), next(Cat(S), end)))) = ask_cycle
        "see_cycle" : next(Sel(D), next(Cycle(Wh), next(Cat(S), end))) = see_cycle
        "Kim" : next(Cat(D), end) = kim
        "who" : next(Cat(D), next(Lce(Wh), end)) = who
        "whom" : next(Cat(D), next(Lce(Case), next(Lce(Wh), end))) = whom
        "whose" : next(Cat(D), next(Lce(Wh), next(Lce(Case), end))) = whose

program derivations : Word -> Count
    let chart = parse(Grammar, sentence)
    score count = chart.goal_weight()
    return count
```

## Order and the last licensee

The first test fixes the argument and varies the verb. *see Kim* and *Kim saw*
each have one derivation, and *Kim see* has none, since `merge_right` requires
the argument of a rightward selector to follow it.

The second test varies the licensees. A wh word fronts across a verb with one
licensor, and *whom* fronts across *ask_twice* after checking case. The two
controls fail for different reasons. In *whom ask*, the licensor
${+}\mathit{wh}$ finds a mover whose exposed licensee is ${-}\mathit{case}$,
and so nothing can check it. In *ask who*, every feature could be checked, but
`move_final` requires the mover to end where the head begins, and *who* is on
the wrong side.

```qvr
test "selection respects direction" [numbers=float64] =
    expect derivations(sentence=["see", "Kim"]) == 1 within 1e-9
    expect derivations(sentence=["Kim", "saw"]) == 1 within 1e-9
    expect derivations(sentence=["Kim", "see"]) == 0 within 1e-9

test "the licensee stack must match every licensor" [numbers=float64, fuel=12000000] =
    expect derivations(sentence=["who", "ask"]) == 1 within 1e-9
    expect derivations(sentence=["whom", "ask_twice"]) == 1 within 1e-9
    expect derivations(sentence=["whom", "ask"]) == 0 within 1e-9
    expect derivations(sentence=["ask", "who"]) == 0 within 1e-9
    expect derivations(sentence=["whose", "ask"]) == 0 within 1e-9
```

For grammars in which two or three phrases wait to move at once, see the
[chart examples](charts.qvr.md).

## One mover per licensee

The Shortest Move Constraint of `C.Shortest` gives the store a capacity of one
mover per licensee. In *who who ask_both*, both arguments of *ask_both* are wh
phrases, and the second cannot enter a store that already holds the first, so
the string has no derivation. A store that admitted both would let each
${+}\mathit{wh}$ front one of them, and the string would have two derivations,
one for each assignment of the two phrases to the two arguments.

```qvr
test "a store holds at most one mover per licensee" [numbers=float64, fuel=12000000] =
    expect derivations(sentence=["who", "who", "ask_both"]) == 0 within 1e-9
```

## An intermediate landing site

The signature `Spellout.Cycles` adds the
[optional licensor](../chart/spellout.qvr.md#movement-through-an-intermediate-position)
${+}f?$, which either raises a pending mover that exposes ${-}f$ or, when no
entry of the store exposes ${-}f$, is deleted. The verb *ask_cycle* has
${=}d\ {+}\mathit{wh}?\ {+}\mathit{wh}\ s$ and *see_cycle* has
${=}d\ {+}\mathit{wh}?\ s$. In *who ask_cycle*, the optional licensor must
raise *who*, since the rule that deletes it requires a store without a wh
mover, and so the string has exactly one derivation. In *see_cycle Kim* the
store is empty and the licensor is deleted. The optional licensor checks no
feature, and so *who see_cycle* leaves *who* unchecked, and in
*ask_cycle Kim* it gives ${+}\mathit{wh}$ no target.

```qvr
test "an optional licensor raises a matching mover and is otherwise deleted" [numbers=float64, fuel=12000000] =
    expect derivations(sentence=["who", "ask_cycle"]) == 1 within 1e-9
    expect derivations(sentence=["see_cycle", "Kim"]) == 1 within 1e-9
    expect derivations(sentence=["who", "see_cycle"]) == 0 within 1e-9
    expect derivations(sentence=["ask_cycle", "Kim"]) == 0 within 1e-9
```

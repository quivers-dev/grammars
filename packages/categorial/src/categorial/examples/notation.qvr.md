---
title: "Result first on a leftward slash"
description: "Parses five formulas in the CCG notation to fix operator precedence, the slash a mode marks, and the backward slash's result."
---

A written formula does not show by itself how it groups or which operand of a backward slash is its result. Once a transitive verb combines with its object, the resulting verb
phrase still requires a subject. With the result written first, the verb is
thus $(S \backslash NP) / NP$ and the verb phrase is $S \backslash NP$.

The test below reads five formulas with the `CCG` notation of
[`categorial.notation`](../notation.qvr.md#writing-a-slash). The first two
check how a slash groups with a product and with a conjunction: a product
binds more tightly than a slash, and a slash more tightly than a conjunction.
The remaining three check which slash bears a given mode and which operand
of the backward slash is the result. The notation module also defines the
[argument-first convention](lambek.qvr.md), under which the same verb is
written differently and denotes the same category.

```qvr
import categorial.notation as N
import categorial as C
open notation N.Connectives
open notation N.CCG

test "a transitive verb selects an object and then a subject" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    expect N.category(t=[| "S" / "NP" ⊗ "NP" |]) == C.Over(s, C.Times(np, np))
    expect N.category(t=[| "NP" ∧ "S" / "NP" |]) == C.Meet(np, C.Over(s, np))
    expect N.category(t=[| "S" /{"c"} "NP" |]) == C.Forward(C.Restricted("c"), s, np)
    expect N.category(t=[| ("S" \ "NP") / "NP" |]) == C.Over(C.Under(s, np), np)
    expect N.category(t=[| "S" \{"*"} "NP" |]) == C.Backward(C.Restricted("*"), s, np)
```

---
title: "Argument first on a leftward slash"
description: "Reads a transitive verb in the Lambek notation and confirms that its backward slash yields S from NP."
---

In the convention of [Lambek
(1958)](https://doi.org/10.1080/00029890.1958.11989160), $NP \backslash S$ takes
a noun phrase to its left to form a sentence. We should thus obtain the same
category for a transitive verb here as we do in the [result-first
convention](notation.qvr.md), where we write $S \backslash NP$ for the category
of the verb phrase.

The test below reads $(NP \backslash S) / NP$ with the `Lambek` notation of
[`categorial.notation`](../notation.qvr.md#writing-a-slash) and checks that the
slash under the verb phrase has `S` as its result and `NP` as its argument. We
also check that marking the slash with a mode leaves the interpretation of its
two operands intact.

```qvr
import categorial.notation as N
import categorial as C
open notation N.Connectives
open notation N.Lambek

test "a transitive verb selects an object and then a subject" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    expect N.category(t=[| ("NP" \ "S") / "NP" |]) == C.Over(C.Under(s, np), np)
    expect N.category(t=[| "NP" \{"*"} "S" |]) == C.Backward(C.Restricted("*"), s, np)
```

## References

- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154–170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)

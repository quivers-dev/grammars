---
title: "Argument first on a leftward slash"
description: "Reads a transitive verb in the Lambek notation and confirms that its backward slash yields S from NP."
---

A transitive verb written in the convention of [Lambek (1958)](https://doi.org/10.1080/00029890.1958.11989160) should denote the same category as one written in the [result-first convention](notation.qvr.md). In Lambek's convention, $NP \backslash S$ takes a noun phrase to its left to form
a sentence, where the result-first convention writes $S \backslash NP$ for the
same verb phrase. The two written forms should thus yield one category.

The test below reads $(NP \backslash S) / NP$ with the `Lambek` notation of
[`categorial.notation`](../notation.qvr.md#writing-a-slash) and checks that the
slash under the verb phrase has `S` as its result and `NP` as its argument. It
also checks that marking the slash with a mode leaves the interpretation of its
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

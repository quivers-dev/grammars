---
title: "Interpreting categorial signs"
description: "Turns a CCG or type-logical interpreter of signs into one returning a meaning computed from category and term."
---

The interpreters of `ccg.proof` and `tlg.semantics` return a
[sign](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar/sign.qvr.md):
the category that a proof derives, paired with the lambda term that the proof
determines. A consumer that needs another meaning representation, for instance
a typed term whose type is computed from the category, needs both fields.
`map_sign` turns such an interpreter into one that applies a function of the
category and the term to each successful result, while the evidence and the
diagnostic remain those of the grammar that produced the sign.

```qvr
import categorial as C
import grammar.interpretation as I
import grammar.sign as G
import std.syntax.lambda as L

#! Transform a categorial sign using its category and its term.
export define map_sign[Evidence : Type, Problem : Type, Meaning : Type](
    read : I.Interpreter[Evidence, Problem, G.Sign[C.Category]],
    translate : C.Category * L.Lambda.Term -> Meaning !{},
) : I.Interpreter[Evidence, Problem, Meaning] !{} =
    I.map_meaning[Evidence, Problem, G.Sign[C.Category], Meaning](read, interpret_sign)
where
    define interpret_sign(sign : G.Sign[C.Category]) : Meaning !{} =
        let G.Paired(category, term) = sign
        translate((category, term))
```

The function that constructs each interpreter, `ccg.proof.interpretation` or
`tlg.semantics.interpretation`, determines how the grammar checks its proof
and assigns meanings to its hypotheses.

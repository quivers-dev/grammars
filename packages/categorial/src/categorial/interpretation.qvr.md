---
title: "Interpreting categorial signs"
description: "Turns a CCG or type-logical interpreter of signs into one returning a meaning computed from category and term."
---

A client may want a meaning representation other than the lambda term that a categorial proof determines, for instance a typed term whose type is computed from the category. The interpreters of `ccg.proof` and `tlg.semantics`
return a
[sign](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar/sign.qvr.md),
that is, the category that a proof derives paired with the lambda term that the
proof determines, and such a client needs both fields.

`map_sign` takes an
[interpreter](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar/interpretation.qvr.md)
that returns a sign over `Category` and a function `translate` of the category
and the term. It returns an interpreter over the same evidence that applies
`translate` to each successful result and returns each diagnostic unchanged.
Since `translate` is pure and total, `map_sign` adds no failure of its own: the
resulting interpreter fails exactly where `read` does. The type checker establishes these types, and the [example at the end of this module](#an-example) checks one success and one failure.

```qvr
import std.data as D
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

## An example

The fence below defines an interpreter `read_sign` that returns the category `NP` with an unreduced term for the evidence zero and fails otherwise, and it maps over it a function that normalizes the term. The example checks that the mapped interpreter returns the category with the reduced term on success and returns the diagnostic of `read_sign` unchanged on failure.

```qvr
define read_sign(evidence : Int) : D.Result[String, G.Sign[C.Category]] !{} =
    if evidence == 0 then
        return D.Ok(G.Paired(C.Atom("NP"), L.App(L.Lam(L.Lambda.Term.var(0)), L.Const("kim", L.Base("e")))))
    else
        return D.Err("no proof")

define reduce(pair : C.Category * L.Lambda.Term) : C.Category * L.Lambda.Term !{} =
    let (category, term) = pair
    let normal <- L.Lambda.Term.normalize(term)
    return (category, normal)

define interpreted(evidence : Int) : D.Result[String, C.Category * L.Lambda.Term] !{} =
    let read <- map_sign[Int, String, C.Category * L.Lambda.Term](read_sign, reduce)
    read(evidence)
```

```qvr example
expect interpreted(0) == D.Ok((C.Atom("NP"), L.Const("kim", L.Base("e"))))
expect interpreted(1) == D.Err("no proof")
```

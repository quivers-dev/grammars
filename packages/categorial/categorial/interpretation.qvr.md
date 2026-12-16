# Interpreting categorial signs

A categorial interpretation can return a category and a meaning together
in a [sign](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/grammar/sign.qvr.md).
A consumer can compile the meaning using both fields, for instance to
choose the type of a resulting term from the category. The input evidence
and diagnostic still belong to the grammar that produced the sign.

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

CCG and type-logical grammars both produce signs through this interface.
The constructor of the interpreter determines how each grammar licenses
its proof and assigns meanings to its hypotheses.

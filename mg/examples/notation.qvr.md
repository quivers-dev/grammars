# Reading a small lexicon

After opening the notation, we can compare the result of interpreting a
quotation with the stack obtained by applying the constructors directly. The
placement of parentheses matters, since moving a minus feature outside a
selector would license the projection at the wrong point in the derivation.

```qvr
import mg.notation as N
import mg.chains as M
import std.data as D
open notation N.Features

define same(term : N.Sequence.Term, expected : M.Stack) : Bool !{} =
    let actual <- N.stack(term)
    D.Option.eq[M.Stack](M.Stack.eq, actual, D.Some(expected))

test "the notation preserves feature order and polarity" =
    expect same(term=[| ="d" +"wh" "c" |], expected=M.Sel(M.ByStatus, M.Separate, "d", M.Lic(M.Overt, "wh", M.Cat("c", M.End))))
    expect same(term=[| "d" -"k" -"wh" |], expected=M.Cat("d", M.Lce("k", M.Lce("wh", M.End))))
    expect not same(term=[| "d" -"wh" |], expected=M.Lic(M.Overt, "wh", M.Cat("d", M.End)))
    expect same(term=[| ="d" +"wh"? +"wh" "c" |], expected=M.Sel(M.ByStatus, M.Separate, "d", M.Cycle("wh", M.Lic(M.Overt, "wh", M.Cat("c", M.End)))))
    expect not same(term=[| +"wh"? "c" |], expected=M.Lic(M.Overt, "wh", M.Cat("c", M.End)))
    expect N.stack(term=[| (="d" "v") -"f" |]) == D.None
```

## Running a rule

Reversing the arrow reverses the order of a head and its saturated argument,
while changing the polarity of the feature prevents convergence. In the wh
derivation, a successful Move depends on the quoted licensee being available for
attraction.

```qvr
define clause(head : N.Sequence.Term, arg : N.Sequence.Term) : D.Option[String] !{} =
    let rules <- M.directional()
    let v <- N.lexical("v", head)
    let d <- N.lexical("d", arg)
    let phrase <- M.merge(rules, M.Pending, v, d)
    M.complete("s", phrase)

define moved() : D.Option[String] !{} =
    let rules <- M.standard()
    let h <- N.lexical("v", [| ="d" +"wh" "c" |])
    let d <- N.lexical("w", [| "d" -"wh" |])
    let phrase <- M.merge(rules, M.Pending, h, d)
    let raised <- M.move(rules, phrase)
    M.complete("c", raised)

test "a quotation feeds Merge and Move without a second feature calculus" =
    expect clause(head=[| ←"d" "s" |], arg=[| "d" |]) == D.Some("dv")
    expect clause(head=[| →"d" "s" |], arg=[| "d" |]) == D.Some("vd")
    expect clause(head=[| +"d" "s" |], arg=[| "d" |]) == D.None
    expect moved() == D.Some("wv")
```

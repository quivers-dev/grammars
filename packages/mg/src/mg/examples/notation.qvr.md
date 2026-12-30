---
title: "Reading a small lexicon"
description: "Confirms that quoted feature sequences equal stacks built from constructors, then runs Merge and Move on quoted items."
---

A quoted feature sequence should denote the same value as the stack that the constructors build. The [feature notation](../notation.qvr.md) is a second way
of writing the stacks of [`mg.chains`](../chains.qvr.md), and it is useful only
if the two agree. This example checks the agreement on six quotations and then
gives quoted lexical items to Merge and Move, which derive *dv*, *vd*, and
*wv*. The tests establish the
correspondence for these quotations only.

## Quotations and constructors

The helper `same` translates a quotation with `N.stack` and compares the
result with an expected stack. The test below covers a head with a selector
and a licensor, an argument with two licensees, and a head with an
intermediate landing site, written `+"wh"?`. Two of the assertions are
negative: a licensee is not a licensor of the same name, and an intermediate
landing site is not an ordinary licensor.

The last assertion concerns the shape of a feature sequence. In
`(="d" "v") -"f"`, the parentheses attach the licensee to a sequence that
begins with a selector. The licensee would then have to cross the selector to
reach its category, and so
[checking](../notation.qvr.md#checking-a-quotation) rejects the quotation and
`N.stack` returns `D.None`.

```qvr
import mg.notation as N
import mg.chains as M
import mg.operations as O
import mg.examples.rule_profiles as Profiles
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

A quoted item can be used wherever a stack can. The two definitions below
each build one derivation from quoted items, and the test compares the derived
strings. Under the [`directional()`](rule_profiles.qvr.md) rules, the arrow on
a selector determines the order of a head and its argument, so `←"d" "s"`
yields *d v* and `→"d" "s"` yields *v d*. Replacing the selector with a
licensor of the same name leaves nothing to check the argument's category, and
so Merge does not apply and `clause` returns `D.None`.

In the wh derivation under the `standard()` rules, the quoted licensor
attracts the chain that bears the quoted licensee ${-}\mathit{wh}$, and the
argument is pronounced before the head, as *w v*.

```qvr
define clause(head : N.Sequence.Term, arg : N.Sequence.Term) : D.Option[String] !{} =
    let rules <- Profiles.directional()
    let v <- N.lexical("v", head)
    let d <- N.lexical("d", arg)
    let phrase <- O.merge(rules, M.Pending, v, d)
    M.complete("s", phrase)

define moved() : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let h <- N.lexical("v", [| ="d" +"wh" "c" |])
    let d <- N.lexical("w", [| "d" -"wh" |])
    let phrase <- O.merge(rules, M.Pending, h, d)
    let raised <- O.move(rules, phrase)
    M.complete("c", raised)

test "a quotation feeds Merge and Move without a second feature calculus" =
    expect clause(head=[| ←"d" "s" |], arg=[| "d" |]) == D.Some("dv")
    expect clause(head=[| →"d" "s" |], arg=[| "d" |]) == D.Some("vd")
    expect clause(head=[| +"d" "s" |], arg=[| "d" |]) == D.None
    expect moved() == D.Some("wv")
```

The constructors that the notation does not cover, such as those for
incorporation and case valuation, appear in the
[conformance tests](conformance.qvr.md) and the
[agreement examples](agreement.qvr.md).

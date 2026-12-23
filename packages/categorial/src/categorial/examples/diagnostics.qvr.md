---
title: "Diagnostics for failed unification"
description: "Checks that the unifier reports each feature, direction, mode, atom, or connective conflict at the path where it arises."
---

When a functor does not combine with the expression next to it, a grammar writer needs to know where their categories differ. The cause may lie anywhere in the two categories: in a
feature of an atom, in the direction or mode of a slash, or in the choice of
connective. The [unifier](../compatibility.qvr.md#explaining-a-mismatch)
reports the first position at which two categories are incompatible along with
the reason. The tests here check that one instance of each kind of
incompatibility is reported at the position where it arises.

## A conflict below a unary operator

Suppose that two functors take the same argument and return noun phrases with
different number requirements, as in (1).

$$
\Box (NP[\mathrm{number} : \mathit{sg}] / N) \qquad \Box (NP[\mathrm{number} : \mathit{pl}] / N) \tag{1}
$$

The two categories have the same connectives throughout, and so the failure
lies in the result of the slash below the unary operator. The unifier should
return that path, which passes through `UnaryChild` and then `FirstChild`,
along with a feature conflict. The test matches the path and the kind of
reason but not the two bundles that the reason contains.

```qvr
import categorial as C
import std.data as D

define nested_agreement_failure() : Bool !{} =
    let singular = C.Feature("number", "sg", C.Empty)
    let plural = C.Feature("number", "pl", C.Empty)
    let left = C.Boxed(C.Plain, C.Forward(C.Plain, C.Featured("NP", singular), C.Atom("N")))
    let right = C.Boxed(C.Plain, C.Forward(C.Plain, C.Featured("NP", plural), C.Atom("N")))
    let diagnostic <- C.explain_unification(left, right)
    case diagnostic
        D.Err(C.At(D.Cons(C.UnaryChild, D.Cons(C.FirstChild, D.Nil)), C.FeatureConflict(_, _))) =>
            return true
        _ =>
            return false

test "feature conflict is located under the box and in the result" =
    expect nested_agreement_failure()
```

## Connectives, directions, modes, and atoms

Direction and mode failures are visible at the connective itself, and so they
are reported with the empty path. Two distinct atomic categories can also fail
to unify inside a pair of otherwise compatible functors. The first test below
compares $S / N$ with three categories: (i) $S \backslash N$, which differs in
direction; (ii) $S /_m N$, which differs in mode; and (iii) $S / NP$, which
differs in the name of its argument, under `SecondChild`. It also compares
$S \wedge N$ with $S \vee N$, which share their operands but not their
connective.

The last test checks, for one pair, that the diagnostic agrees with [ordinary
unification](../compatibility.qvr.md#unification) where unification succeeds: a
plain slash written with a mode unifies with one written without.

```qvr
define category_failures() : Bool !{} =
    let sentence = C.Atom("S")
    let noun = C.Atom("N")
    let phrase = C.Atom("NP")
    let forward = C.Forward(C.Plain, sentence, noun)
    let backward = C.Backward(C.Plain, sentence, noun)
    let modal = C.Forward(C.Restricted("application"), sentence, noun)
    let other_argument = C.Forward(C.Plain, sentence, phrase)
    let direction <- C.explain_unification(forward, backward)
    let mode <- C.explain_unification(forward, modal)
    let argument <- C.explain_unification(forward, other_argument)
    let incompatible <- C.explain_unification(C.Meet(sentence, noun), C.Join(sentence, noun))
    case (direction, mode, argument, incompatible)
        (D.Err(C.At(D.Nil, C.DirectionMismatch(C.Right, C.Left))), D.Err(C.At(D.Nil, C.ModeMismatch(C.Plain, _))), D.Err(C.At(D.Cons(C.SecondChild, D.Nil), C.AtomMismatch("N", "NP"))), D.Err(C.At(D.Nil, C.ConnectiveMismatch(_, _)))) =>
            return true
        _ =>
            return false

test "connectives, directions, modes, and atomic arguments have distinct diagnostics" =
    expect category_failures()

test "ordinary unification still elaborates a plain category" =
    expect C.unify(C.Forward(C.Plain, C.Atom("S"), C.Atom("N")), C.Forward(C.Plain, C.Atom("S"), C.Atom("N"))) == D.Some(C.Forward(C.Plain, C.Atom("S"), C.Atom("N")))
```

Since each diagnostic identifies a single position, it cannot express agreement
that must hold between the argument and the result of one functor. For that,
see the [agreement example](conformance.qvr.md).

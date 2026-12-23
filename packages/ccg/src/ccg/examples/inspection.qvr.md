---
title: "Inspecting explicit CCG proofs"
description: "Walks through the proof inspector's tree, reading intermediate judgments, coordinators, and type changes and locating the first failure."
---

A grammar writer often needs to see what a proof derives at each step and where a rejected proof goes wrong. An explicit proof fixes the rules that are to combine a sequence of lexical signs, and [`check`](../proof.qvr.md#reading-the-result) reports only the sign it derives for the whole sequence. The [proof inspector](../inspection.qvr.md#inspecting-a-proof) returns the judgment $\delta \rhd [i, j) : X : m$ at every node of an accepted proof and the first problem in a rejected one. Each test below compares its result with a tree or a problem written out by hand, under a permission function that admits every step.

In the first test, a subject of category $NP$ precedes a verb of category $S\backslash NP$. Backward application places the functor second in the input, so the tree lists the argument before the functor even though the interpretation $f\ a$ applies the functor to the argument. The test also checks that `check` returns the sign at the root of the tree. If this derivation begins at the third token of a longer input, shifting the locations by two moves the leaves to positions two and three and preserves the addresses of both premises in the tree, which the last expectation checks.

```qvr
import grammar.derivation as V
import grammar.sign as G
import categorial as C
import ccg.normal_form as N
import ccg.proof as P
import ccg.inspection as J
import ccg.rules as R
import std.data as D
import std.syntax.lambda as L

define permit(step : N.History, primary : C.Category, secondary : C.Category) : D.Option[R.Crossing] !{} =
    return D.Some(R.Both)

define sign(c : C.Category, m : L.Lambda.Term) : G.Sign[C.Category] !{} =
    return G.Paired(c, m)

define signs(words : D.List[G.Sign[C.Category]]) : D.List[G.Sign[C.Category]] !{} =
    return words

define word_at(label : J.Judgment, position : Int) : V.Tree[J.Judgment] !{} =
    return V.Tip(label, V.AtToken(position))

define branch(label : J.Judgment, children : D.List[V.Tree[J.Judgment]]) : V.Tree[J.Judgment] !{} =
    return V.DerivationBranch(label, children)

define occurrence_at(label : J.Judgment, position : Int, address : D.List[Int]) : V.Occurrence[J.Judgment] !{} =
    return V.Occurs(label, V.AtToken(position), address)

define shifted(occurrence : V.Occurrence[J.Judgment]) : V.Location !{} =
    let V.Occurs(_, place, _) = occurrence
    case place
        V.AtToken(position) =>
            return V.AtToken(position + 2)
        _ =>
            return place

define relocated(result : J.Inspection) : D.List[V.Occurrence[J.Judgment]] !{} =
    case result
        J.Accepted(_, tree) =>
            let moved <- V.map_locations[J.Judgment](tree, shifted)
            V.leaves[J.Judgment](moved)
        J.Rejected(_) =>
            return D.Nil

test "backward application reports the sign and lists its premises in surface order" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    let a = L.Const("a", L.Base("e"))
    let f = L.Const("f", L.Unknown("p"))
    let subject = sign(np, a)
    let verb = sign(C.Backward(C.Plain, s, np), f)
    let words = signs(D.Cons(subject, D.Cons(verb, D.Nil)))
    let step = N.B(C.Left, 0)
    let proof = P.Join(step, P.Word, P.Word)
    let conclusion = sign(s, L.App(f, a))
    let left_label = J.Judged(N.Lexical, subject)
    let right_label = J.Judged(N.Lexical, verb)
    let left = word_at(left_label, 0)
    let right = word_at(right_label, 1)
    let tree = branch(J.Judged(step, conclusion), D.Cons(left, D.Cons(right, D.Nil)))
    let actual = J.inspect(R.Innermost, N.All, permit, proof, words)
    let shifted_left = occurrence_at(left_label, 2, D.Cons(0, D.Nil))
    let shifted_right = occurrence_at(right_label, 3, D.Cons(1, D.Nil))
    expect actual == J.Accepted(conclusion, tree)
    expect P.check(R.Innermost, N.All, permit, proof, words) == D.Some(conclusion)
    expect relocated(actual) == D.Cons(shifted_left, D.Cons(shifted_right, D.Nil))
```

## Recording the coordinator

The two conjuncts below have the same lexical sign. Their token positions still differ, since the words occur on opposite sides of the coordinator. The tree contains a leaf for the coordinator at position one, and the meaning of the coordinator applies first to the left conjunct and then to the right. When the assignment contains the first conjunct alone, no sign follows it, and inspection reports that the coordinator is missing at position one.

```qvr
test "coordination distinguishes two occurrences of the same lexical sign" =
    let np = C.Atom("NP")
    let a = L.Const("a", L.Base("e"))
    let op = L.Const("and", L.Unknown("conj"))
    let conjunct = sign(np, a)
    let coordinator = sign(C.Atom("conj"), op)
    let words = signs(D.Cons(conjunct, D.Cons(coordinator, D.Cons(conjunct, D.Nil))))
    let label = J.Judged(N.Lexical, conjunct)
    let left = word_at(label, 0)
    let middle = word_at(J.Judged(N.Lexical, coordinator), 1)
    let right = word_at(label, 2)
    let conclusion = sign(np, L.App(L.App(op, a), a))
    let tree = branch(J.Judged(N.Coordinated, conclusion), D.Cons(left, D.Cons(middle, D.Cons(right, D.Nil))))
    let proof = P.Conjoin(P.Word, P.Word)
    expect J.inspect(R.Innermost, N.All, permit, proof, words) == J.Accepted(conclusion, tree)
    expect J.inspect(R.Innermost, N.All, permit, proof, D.Cons(conjunct, D.Nil)) == J.Rejected(P.MissingCoordinator(1))
```

## Locating the first failure

In the proof below, an initial mark could attach to a sentence, but the specified forward application fails to derive that sentence from $NP$ and $S\backslash NP$. The span of the failed step begins at position one, after the mark, and ends at position three, just after the verb, so the report is `RuleFailed(B(Right, 0), 1, 3)`. The failure of the inner step is reported, and the enclosing punctuation step is never tried.

The other expectations change one thing each. Without the verb, inspection reaches the missing word at position two before it can try the application. A proof that consists of one `Word` stops after the mark and leaves the sign at position one unread. And `check` returns `None` for the first proof, without the report.

```qvr
test "inspection locates a failing child before the enclosing rule" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    let mark = sign(C.Atom(","), L.Const(",", L.Unknown("punct")))
    let subject = sign(np, L.Const("a", L.Base("e")))
    let verb = sign(C.Backward(C.Plain, s, np), L.Const("f", L.Unknown("p")))
    let words = signs(D.Cons(mark, D.Cons(subject, D.Cons(verb, D.Nil))))
    let shorter = signs(D.Cons(mark, D.Cons(subject, D.Nil)))
    let wrong = N.B(C.Right, 0)
    let bad_child = P.Join(wrong, P.Word, P.Word)
    let proof = P.Join(N.Punctuated(C.Left), P.Word, bad_child)
    expect J.inspect(R.Innermost, N.All, permit, proof, words) == J.Rejected(P.RuleFailed(wrong, 1, 3))
    expect J.inspect(R.Innermost, N.All, permit, proof, shorter) == J.Rejected(P.MissingWord(2))
    expect J.inspect(R.Innermost, N.All, permit, P.Word, words) == J.Rejected(P.UnusedWord(1))
    expect P.check(R.Innermost, N.All, permit, proof, words) == D.None
```

## Type changes

A conversion from $N$ to $NP$ yields a branch with one child and a `Changed` judgment, whose interpretation applies the conversion's operator to that of the noun. Changing the index to one that is absent from the list of conversions fails at the current position, zero, before the proof consumes the noun.

```qvr
test "a conversion contributes a unary judgment and must be in the inventory" =
    let n = C.Atom("N")
    let np = C.Atom("NP")
    let a = L.Const("a", L.Base("e"))
    let op = L.Const("nom", L.Unknown("nom"))
    let noun = sign(n, a)
    let words = signs(D.Cons(noun, D.Nil))
    let change = P.Convert(n, np, op)
    let child = word_at(J.Judged(N.Lexical, noun), 0)
    let conclusion = sign(np, L.App(op, a))
    let tree = branch(J.Judged(N.Changed, conclusion), D.Cons(child, D.Nil))
    let proof = P.Change(0, P.Word)
    expect J.inspect_with_changes(D.Cons(change, D.Nil), R.Innermost, N.All, permit, proof, words) == J.Accepted(conclusion, tree)
    expect J.inspect_with_changes(D.Cons(change, D.Nil), R.Innermost, N.All, permit, P.Change(1, P.Word), words) == J.Rejected(P.MissingConversion(1, 0))
```

The tree that inspection returns has the type shared by every grammar formalism in [`grammar.derivation`](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar/derivation.qvr.md), so its leaves can be listed, folded over, and aligned with an input by the operations defined there. The [proof analysis](../analysis.qvr.md#analyzing-a-proof) uses the same tree to locate the coordinators of a proof.

---
title: "Screening sequents by count"
description: "Compares screened and exhaustive search, separating count failures, order failures, and sequents to which counting does not apply."
---

Some underivable sequents can be recognized as such before any search. A relative pronoun of category $(n \backslash n)/(s/np)$ selects a clause that
lacks a noun phrase. In *book that Kim read*, the transitive verb leaves its
object position open, and the sequent for the noun phrase is derivable in the
associative [Lambek calculus](https://en.wikipedia.org/wiki/Lambek_calculus)
$\mathbf{L}$. In *book that Kim slept*, no position remains for the pronoun to
bind. Proof search establishes this failure only by exhausting its
alternatives, whereas the atom counts of the two sides already disagree.

This example uses the count invariance of
[van Benthem (1991)](https://doi.org/10.1016/S0049-237X%2809%29X7024-2), as
implemented in [`tlg.count`](../count.qvr.md), to separate three kinds of
sequent: (i) those that the count refutes without search; (ii) those that pass
the count but fail for reasons of order or bracketing; and (iii) those for which
the calculus or the formula language makes the count inapplicable. In each case
it compares the screened search with the
[exhaustive search](../proof.qvr.md#search).

## A fixed lexicon

The helper `agree` runs the screened and the unscreened search on the same
query and compares the results. The screened search either answers `Refuted` at
once or delegates to the unscreened one. A call to `agree` can thus fail only
on a sequent that the count finds unbalanced, where it checks that exhaustive
search also refutes the sequent. On a balanced sequent, or one to which the
count does not apply, the two results are equal by construction, and the call
records only that the screen did not intervene. The helper `derivable` requires
a certificate that passes `check`, and `words` builds a right-branching
antecedent from a list of categories.

```qvr
import std.data as D
import categorial as C
import tlg.structure as T
import tlg.proof as P
import tlg.count as K
open T

define agree(calc : Calculus, s : Sequent) : Bool !{} =
    let screened <- K.search(calc, s, 0)
    let direct <- P.search(calc, s, 0)
    let same <- P.Result.eq(screened, direct)
    return same

define derivable(calc : Calculus, s : Sequent) : Bool !{} =
    let result <- P.prove(calc, s)
    case result
        P.Proved(p) =>
            let ok <- P.check(calc, s, p)
            return ok
        _ =>
            return false

define words(xs : D.List[C.Category], goal : C.Category) : Sequent !{} =
    let x <- sequence(xs)
    return Entails(x, goal)
```

## Polarity and count

In the transitive verb category $(np \backslash s)/np$, both occurrences of $np$
are negative and the occurrence of $s$ is positive, so that
$\sharp_{np} = -2$ and $\sharp_{s} = 1$. The argument of the relative pronoun is itself
a functor, and its own argument thus counts positively: the pronoun has
$\sharp_{np} = 1$, which is the formal reflex of its filling the noun-phrase
gap.

```qvr
test "an argument of an argument occurs positively" =
    let np = C.Atom("np")
    let s = C.Atom("s")
    let n = C.Atom("n")
    let tv = C.Forward(C.Plain, C.Backward(C.Plain, s, np), np)
    let rel = C.Forward(C.Plain, C.Backward(C.Plain, n, n), C.Forward(C.Plain, s, np))
    expect K.occurrences(p=np, a=tv) == (0, 2)
    expect K.occurrences(p=s, a=tv) == (1, 0)
    expect K.occurrences(p=np, a=rel) == (1, 0)
    expect K.occurrences(p=n, a=rel) == (1, 1)
    expect K.count(p=np, a=tv) == D.Some(-2)
    expect K.count(p=n, a=rel) == D.Some(0)
    expect K.count(p=np, a=C.Tensor(C.Plain, np, C.Forward(C.Plain, s, np))) == D.Some(0)
```

The order of a category records how deeply its arguments are themselves
functors. A lexical noun phrase has order zero, a verb has order one, and both
the relative pronoun and the lifted subject $s/(np \backslash s)$ have order two.

```qvr
test "order counts the nesting of arguments" =
    let np = C.Atom("np")
    let s = C.Atom("s")
    let n = C.Atom("n")
    let m = C.Restricted("island")
    let tv = C.Forward(C.Plain, C.Backward(C.Plain, s, np), np)
    let rel = C.Forward(C.Plain, C.Backward(C.Plain, n, n), C.Forward(C.Plain, s, np))
    expect K.order(a=np) == 0
    expect K.order(a=tv) == 1
    expect K.order(a=rel) == 2
    expect K.order(a=C.Forward(C.Plain, s, C.Backward(C.Plain, s, np))) == 2
    expect K.order(a=C.Tensor(C.Plain, np, tv)) == 1
    expect K.order(a=C.Diamond(m, C.Boxed(m, rel))) == 2
    expect K.order(a=C.Forward(C.Plain, s, C.Forward(C.Plain, s, C.Forward(C.Plain, s, np)))) == 3
```

## Sequents refuted without search

Consider (1), where each sequent takes the words in order as its antecedent.

- (1a) *Kim admires Sandy*: $np,\ (np \backslash s)/np,\ np \vdash s$
- (1b) *Kim admires*: $np,\ (np \backslash s)/np \vdash s$
- (1c) *book that Kim read*: $n,\ (n \backslash n)/(s/np),\ np,\ (np \backslash s)/np \vdash n$
- (1d) *book that Kim slept*: $n,\ (n \backslash n)/(s/np),\ np,\ np \backslash s \vdash n$

In (1a) and (1c) every atom has the same count on both sides. In (1b) the
antecedent has $\sharp_{np} = 1 - 2 = -1$ against $0$ in the goal, and in (1d) it
has $\sharp_{np} = 1 + 1 - 1 = 1$ against $0$. The verdict names the atom and the
two counts, and the screened search returns `Refuted` for (1b) and (1d), in
agreement with the exhaustive search.

```qvr
test "a missing or surplus argument unbalances the sequent" =
    let np = C.Atom("np")
    let s = C.Atom("s")
    let n = C.Atom("n")
    let tv = C.Forward(C.Plain, C.Backward(C.Plain, s, np), np)
    let iv = C.Backward(C.Plain, s, np)
    let rel = C.Forward(C.Plain, C.Backward(C.Plain, n, n), C.Forward(C.Plain, s, np))
    let l = associative()
    let svo = words(D.Cons(np, D.Cons(tv, D.Cons(np, D.Nil))), s)
    let sv = words(D.Cons(np, D.Cons(tv, D.Nil)), s)
    let gap = words(D.Cons(n, D.Cons(rel, D.Cons(np, D.Cons(tv, D.Nil)))), n)
    let nogap = words(D.Cons(n, D.Cons(rel, D.Cons(np, D.Cons(iv, D.Nil)))), n)
    expect K.balance(calc=l, s=svo) == K.Balanced
    expect K.balance(calc=l, s=sv) == K.Unbalanced(np, -1, 0)
    expect K.balance(calc=l, s=gap) == K.Balanced
    expect K.balance(calc=l, s=nogap) == K.Unbalanced(np, 1, 0)
    expect derivable(l, svo)
    expect derivable(l, gap)
    expect K.prove(calc=l, s=sv) == P.Refuted
    expect K.prove(calc=l, s=nogap) == P.Refuted
    expect agree(l, svo)
    expect agree(l, sv)
    expect agree(l, gap)
    expect agree(l, nogap)
```

## Balanced sequents that fail

Balance is a necessary condition for derivability, and (2) shows that it is not
a sufficient one. Both sequents permute the words of (1a), and so both are
balanced.

- (2a) *admires Kim Sandy*: $(np \backslash s)/np,\ np,\ np \vdash s$
- (2b) *Kim Sandy admires*: $np,\ np,\ (np \backslash s)/np \vdash s$

In $\mathbf{L}$ the verb in (2a) finds its object but no subject on its left,
and (2b) offers no argument on its right. Neither is derivable. Adding exchange
gives $\mathbf{LP}$, where the order of the antecedent has no effect and both
become derivable. The count cannot distinguish (1a) from (2) in any calculus,
since it is invariant under exactly the permutations that $\mathbf{LP}$
licenses.

```qvr
test "the count is blind to word order" =
    let np = C.Atom("np")
    let s = C.Atom("s")
    let tv = C.Forward(C.Plain, C.Backward(C.Plain, s, np), np)
    let l = associative()
    let lp = With(Exchange(C.Plain), l)
    let vso = words(D.Cons(tv, D.Cons(np, D.Cons(np, D.Nil))), s)
    let sov = words(D.Cons(np, D.Cons(np, D.Cons(tv, D.Nil))), s)
    expect K.balance(calc=l, s=vso) == K.Balanced
    expect K.balance(calc=l, s=sov) == K.Balanced
    expect K.prove(calc=l, s=vso) == P.Refuted
    expect K.prove(calc=l, s=sov) == P.Refuted
    expect K.balance(calc=lp, s=sov) == K.Balanced
    expect derivable(lp, vso)
    expect derivable(lp, sov)
    expect agree(lp, vso)
    expect agree(lp, sov)
```

Every lifting of $np$ over $s$ is balanced, though in the nonassociative
calculus $\mathbf{NL}$ the order-preserving lifting $s/(np \backslash s)$ is
derivable and $s/(s/np)$ is not. A lifting whose inner argument is the wrong
category fails the count.

```qvr
test "type lifting preserves the count" =
    let np = C.Atom("np")
    let s = C.Atom("s")
    let lifted = Entails(Hyp(np), C.Forward(C.Plain, s, C.Backward(C.Plain, s, np)))
    let crossed = Entails(Hyp(np), C.Forward(C.Plain, s, C.Forward(C.Plain, s, np)))
    let wrong = Entails(Hyp(np), C.Forward(C.Plain, s, C.Backward(C.Plain, np, np)))
    expect K.balance(calc=NL, s=lifted) == K.Balanced
    expect K.balance(calc=NL, s=crossed) == K.Balanced
    expect K.prove(calc=NL, s=crossed) == P.Refuted
    expect K.balance(calc=NL, s=wrong) == K.Unbalanced(np, 1, 0)
    expect agree(NL, lifted)
    expect agree(NL, wrong)
```

## Modalities, the unit, and features

A unary modality and a structural bracket contribute nothing to the count, so
the counit $\Diamond\Box^{\downarrow} A \vdash A$ is balanced, as is the
[controlled exchange](../structure.qvr.md#presets) of a bracketed constituent.
The unit counts zero for every atom. Since the identity axiom compares
[canonical categories](../structure.qvr.md#checking-a-sequent), a featured atom
and its unmarked counterpart are distinct atoms for the count, just as they are
for the axiom.

```qvr
test "brackets, the unit, and linear postulates leave the count unchanged" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let m = C.Restricted("move")
    let modal = With(UnaryMode(m), NL)
    let mobile = marked_exchange(C.Plain, m, modal)
    let unital = With(WithUnit, NL)
    let f = Hyp(C.Forward(C.Plain, a, b))
    let moved = Entails(Combine(C.Plain, Bracket(m, Hyp(C.Boxed(m, b))), f), a)
    expect K.balance(calc=modal, s=Entails(Hyp(C.Diamond(m, C.Boxed(m, a))), a)) == K.Balanced
    expect K.balance(calc=modal, s=Entails(Hyp(C.Diamond(m, C.Boxed(m, a))), b)) == K.Unbalanced(a, 1, 0)
    expect K.balance(calc=mobile, s=moved) == K.Balanced
    expect agree(mobile, moved)
    expect K.balance(calc=unital, s=Entails(Hyp(a), C.Tensor(C.Plain, a, C.One))) == K.Balanced
    expect K.balance(calc=unital, s=Entails(Hyp(a), C.One)) == K.Unbalanced(a, 1, 0)
    expect agree(unital, Entails(Hyp(a), C.One))

test "a featured atom is counted apart from the bare atom" =
    let n = C.Atom("N")
    let sg = C.Featured("N", C.Last("num", "sg"))
    expect K.balance(calc=NL, s=Entails(Hyp(sg), sg)) == K.Balanced
    expect K.balance(calc=NL, s=Entails(Hyp(sg), n)) == K.Unbalanced(sg, 1, 0)
    expect agree(NL, Entails(Hyp(sg), n))
```

An empty antecedent has count zero. With `AllowEmpty`, the sequent
$\vdash a/a$ is balanced and derivable, while $\vdash a/b$ is refuted by the
count of $a$.

```qvr
test "the empty antecedent counts zero" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let star = With(AllowEmpty, NL)
    expect K.balance(calc=star, s=Entails(Empty, C.Forward(C.Plain, a, a))) == K.Balanced
    expect K.balance(calc=star, s=Entails(Empty, C.Forward(C.Plain, a, b))) == K.Unbalanced(a, 0, 1)
    expect agree(star, Entails(Empty, C.Forward(C.Plain, a, a)))
    expect agree(star, Entails(Empty, C.Forward(C.Plain, a, b)))
```

## Where the count does not apply

Weakening discards a hypothesis, contraction and expansion change how many
copies of one a proof may use, and an additive connective lets a single formula
stand for either of two with different counts. Each of the sequents in (3) is
derivable in the calculus named, and each would be unbalanced if it were
counted.

- (3a) $a,\ b \vdash a$ with weakening on the right
- (3b) $a \vdash a \bullet a$ with contraction
- (3c) $a,\ a \vdash a$ with expansion
- (3d) $a \vdash a \vee b$ with the additives

The verdict for (3) is thus `Inapplicable`, with the law or the formula that
blocks the argument, and the screened search delegates to the exhaustive one.
An additive-free sequent remains subject to the count in a calculus that admits
the additives, since a cut-free proof of it contains only its own subformulas.

```qvr
test "resource-changing laws and additives suspend the screen" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let pair = Combine(C.Plain, Hyp(a), Hyp(b))
    let weak = With(Weaken(C.Right, C.Plain), NL)
    let contracting = With(Contract(C.Plain), NL)
    let expanding = With(Expand(C.Plain), NL)
    let additives = With(Additives, NL)
    let copy = Entails(Hyp(a), C.Tensor(C.Plain, a, a))
    let merge = Entails(Combine(C.Plain, Hyp(a), Hyp(a)), a)
    let inject = Entails(Hyp(a), C.Join(a, b))
    expect K.balance(calc=weak, s=Entails(pair, a)) == K.Inapplicable(K.ResourceLaw(Weaken(C.Right, C.Plain)))
    expect K.balance(calc=contracting, s=copy) == K.Inapplicable(K.ResourceLaw(Contract(C.Plain)))
    expect K.balance(calc=expanding, s=merge) == K.Inapplicable(K.ResourceLaw(Expand(C.Plain)))
    expect K.balance(calc=additives, s=inject) == K.Inapplicable(K.AdditiveFormula(C.Join(a, b)))
    expect K.balance(calc=additives, s=Entails(pair, a)) == K.Unbalanced(b, 1, 0)
    expect K.count(p=a, a=C.Join(a, b)) == D.None
    expect agree(weak, Entails(pair, a))
    expect agree(expanding, merge)
    expect agree(additives, inject)
    expect K.search(calc=contracting, s=copy, contractions=1) == P.search(calc=contracting, s=copy, contractions=1)
    expect K.prove(calc=contracting, s=copy) == P.Incomplete
```

A sequent outside the signature of the calculus has no verdict about its
counts, and a negative contraction budget is invalid whatever the counts are.

```qvr
test "an ill-formed query is reported before any count" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let m = C.Restricted("i")
    let unbalanced = Entails(Combine(C.Plain, Hyp(a), Hyp(b)), a)
    expect K.balance(calc=NL, s=Entails(Empty, C.Forward(C.Plain, a, b))) == K.IllFormed
    expect K.balance(calc=NL, s=Entails(Hyp(C.Forward(m, a, b)), a)) == K.IllFormed
    expect K.prove(calc=NL, s=Entails(Empty, C.Forward(C.Plain, a, b))) == P.Invalid
    expect K.balance(calc=NL, s=unbalanced) == K.Unbalanced(b, 1, 0)
    expect K.search(calc=NL, s=unbalanced, contractions=-1) == P.Invalid
```

On the sequents in (1) through (3), the count settles a missing or surplus
argument at the cost of one traversal, and it leaves order, bracketing, and
modal control to the [cut-free rules](../rules.qvr.md). The
[conformance tests](conformance.qvr.md) vary those remaining conditions one at a
time.

## Drawn sequents

The property below states (2) of the count module and the agreement of the two
searches over drawn sequents rather than named ones. A drawn sequent has one or
two hypotheses built from $np$ and $s$ by the two divisions, and a goal built
the same way, and it is posed in $\mathbf{NL}$, $\mathbf{L}$ or $\mathbf{LP}$.
`screen_holds` runs the exhaustive search once, and it requires that the
screened search return the same result and that every certificate the search
returns pass `check` and come from a balanced sequent.

```qvr
family Shape : Type
    constructor Np : Shape
    constructor Sent : Shape
    constructor Over : Shape, Shape -> Shape
    constructor Under : Shape, Shape -> Shape

family Words : Type
    constructor One : Shape -> Words
    constructor Two : Shape, Shape -> Words

family Logic : Type
    constructor Nonassociative : Logic
    constructor Associative : Logic
    constructor Permutative : Logic

define category(x : Shape) : C.Category !{} =
    case x
        Np =>
            return C.Atom("np")
        Sent =>
            return C.Atom("s")
        Over(a, b) =>
            let ca <- category(a)
            let cb <- category(b)
            return C.Forward(C.Plain, ca, cb)
        Under(a, b) =>
            let ca <- category(a)
            let cb <- category(b)
            return C.Backward(C.Plain, ca, cb)

define hypotheses(w : Words) : D.List[C.Category] !{} =
    case w
        One(a) =>
            let ca <- category(a)
            return D.Cons(ca, D.Nil)
        Two(a, b) =>
            let ca <- category(a)
            let cb <- category(b)
            return D.Cons(ca, D.Cons(cb, D.Nil))

define calculus(l : Logic) : Calculus !{} =
    case l
        Nonassociative =>
            return NL
        Associative =>
            associative()
        Permutative =>
            let a <- associative()
            return With(Exchange(C.Plain), a)

define screen_holds(l : Logic, w : Words, g : Shape) : Bool !{} =
    let calc <- calculus(l)
    let xs <- hypotheses(w)
    let goal <- category(g)
    let s <- words(xs, goal)
    let direct <- P.search(calc, s, 0)
    let screened <- K.search(calc, s, 0)
    let same <- P.Result.eq(screened, direct)
    case direct
        P.Proved(p) =>
            let ok <- P.check(calc, s, p)
            let verdict <- K.balance(calc, s)
            return same && ok && verdict == K.Balanced
        _ =>
            return same

property "a derivable sequent is balanced and the screen never changes a result" [cases=60, size=2, fuel=30000000] forall (l : Logic, w : Words, g : Shape) =
    expect screen_holds(l, w, g)
```

## References

- van Benthem, J. (1991). *Language in action: Categories, lambdas and dynamic logic* (Studies in Logic and the Foundations of Mathematics, Vol. 130). North-Holland. [doi:10.1016/S0049-237X(09)X7024-2](https://doi.org/10.1016/S0049-237X%2809%29X7024-2)

---
title: "Chart and search on the same sequents"
description: "Requires the sequent charts and backward proof search to return the same verdict on generated three-leaf sequents in NL, L, NLP, and LP."
---

The package states each of the calculi $\mathbf{NL}$, $\mathbf{L}$, $\mathbf{NLP}$, and $\mathbf{LP}$ twice: once as the [chart signatures](../chart.qvr.md), which derive items by saturation, and once as the rule enumeration of [`tlg.rules`](../rules.qvr.md), which [backward search](../proof.qvr.md#search) and the certificate checker consult. An error in either statement could go unnoticed as long as each is tested only on its own inputs. This example poses the same generated sequents to both and requires the two verdicts to coincide on each, for each of the four calculi.

## Posing a sequent to a chart

A chart answers questions about a string, so a sequent must be posed to it through a fact. The signature `Asking` adds two rules to the chart's own: `request` turns a fact `ask(X, A)` into the obligation `need(X, A)`, and `answer` reports a completed obligation `done(X, A)` as the goal over a reserved one-word input `query`. Each of the four charts below extends `Asking` with one of the unchanged chart signatures, and so the rules under test are those that a grammar would use.

```qvr
import std.data as D
import std.semiring
import categorial as C
import tlg.chart as H
import tlg.structure as T
import tlg.proof as P
open T

#! A fact ask(X, A) requests the sequent X |- A, and the reserved word query
#! reports its proof as a complete goal.
deduction signature Asking
    extends H.Sequents, H.Product
    atoms ask, query, a, b, c, d
    rule request : ask(X, A) |- need(X, A)
    rule answer : span(I, J, query), ask(X, A), done(X, A) |- span(I, J, S)

object Token : FinSet 1

deduction NLChart[W = std.semiring.Boolean] : Token -> Token [start=S, depth=16]
    extends Asking, H.NL
    lexicon
        "query" : query = query

deduction LChart[W = std.semiring.Boolean] : Token -> Token [start=S, depth=16]
    extends Asking, H.L
    lexicon
        "query" : query = query

deduction NLPChart[W = std.semiring.Boolean] : Token -> Token [start=S, depth=16]
    extends Asking, H.NLP
    lexicon
        "query" : query = query

deduction LPChart[W = std.semiring.Boolean] : Token -> Token [start=S, depth=16]
    extends Asking, H.LP
    lexicon
        "query" : query = query
```

## Translating a sequent into chart items

The prover takes a sequent as a value, and the charts take items. `formula` maps a category over the atoms `a`, `b`, `c`, and `d` with plain divisions and products to the corresponding item, `antecedent` maps a tree of hypotheses and plain forks, and `question` assembles the fact that requests the sequent. Each returns `None` outside this fragment, which a later definition counts as a disagreement.


```qvr
#! The chart item for a formula over the atoms a, b, c, and d with plain
#! divisions and products. Any other formula has no item in this fragment.
define formula(module G : Deduction extends Asking, x : C.Category) : D.Option[G.Item] !{} =
    case x
        C.Atom(name) =>
            if name == "a" then
                return D.Some(G.a)
            else
                if name == "b" then
                    return D.Some(G.b)
                else
                    if name == "c" then
                        return D.Some(G.c)
                    else
                        if name == "d" then
                            return D.Some(G.d)
                        else
                            return D.None
        _ =>
            let shape <- C.binary(x)
            case shape
                D.Some((C.Divide(C.Right, C.Plain), result, argument)) =>
                    let r <- formula(G, result)
                    let s <- formula(G, argument)
                    case (r, s)
                        (D.Some(i), D.Some(j)) =>
                            return D.Some(G.Fwd(i, j))
                        _ =>
                            return D.None
                D.Some((C.Divide(C.Left, C.Plain), result, argument)) =>
                    let r <- formula(G, result)
                    let s <- formula(G, argument)
                    case (r, s)
                        (D.Some(i), D.Some(j)) =>
                            return D.Some(G.Bwd(i, j))
                        _ =>
                            return D.None
                D.Some((C.Multiply(C.Plain), left, right)) =>
                    let l <- formula(G, left)
                    let r <- formula(G, right)
                    case (l, r)
                        (D.Some(i), D.Some(j)) =>
                            return D.Some(G.Times(i, j))
                        _ =>
                            return D.None
                _ =>
                    return D.None

#! The chart item for an antecedent of hypotheses and plain forks.
define antecedent(module G : Deduction extends Asking, x : Structure) : D.Option[G.Item] !{} =
    case x
        Hyp(f) =>
            let item <- formula(G, f)
            case item
                D.Some(i) =>
                    return D.Some(G.hyp(i))
                D.None =>
                    return D.None
        Combine(C.Plain, l, r) =>
            let left <- antecedent(G, l)
            let right <- antecedent(G, r)
            case (left, right)
                (D.Some(i), D.Some(j)) =>
                    return D.Some(G.fork(G.plain, i, j))
                _ =>
                    return D.None
        _ =>
            return D.None

#! The fact that requests a sequent.
define question(module G : Deduction extends Asking, s : Sequent) : D.Option[G.Item] !{} =
    let Entails(x, goal) = s
    let tree <- antecedent(G, x)
    let target <- formula(G, goal)
    case (tree, target)
        (D.Some(t), D.Some(g)) =>
            return D.Some(G.ask(t, g))
        _ =>
            return D.None
```

## The verdict of each chart

Each definition below runs one chart on the input `query` with the request as its only runtime fact. A sequent is derivable according to the chart just in case the goal has the Boolean weight `true`, and an empty list of goals is a negative verdict.


```qvr
define nl_chart(s : Sequent) : D.Option[Bool] !{} =
    let asked <- question(NLChart, s)
    case asked
        D.Some(q) =>
            let rows <- NLChart.goals(["query"], NLChart.weighted_cons(q, true, NLChart.weighted_nil))
            case rows
                NLChart.weighted_nil =>
                    return D.Some(false)
                NLChart.weighted_cons(_, weight, _) =>
                    return D.Some(weight)
        D.None =>
            return D.None

define l_chart(s : Sequent) : D.Option[Bool] !{} =
    let asked <- question(LChart, s)
    case asked
        D.Some(q) =>
            let rows <- LChart.goals(["query"], LChart.weighted_cons(q, true, LChart.weighted_nil))
            case rows
                LChart.weighted_nil =>
                    return D.Some(false)
                LChart.weighted_cons(_, weight, _) =>
                    return D.Some(weight)
        D.None =>
            return D.None

define nlp_chart(s : Sequent) : D.Option[Bool] !{} =
    let asked <- question(NLPChart, s)
    case asked
        D.Some(q) =>
            let rows <- NLPChart.goals(["query"], NLPChart.weighted_cons(q, true, NLPChart.weighted_nil))
            case rows
                NLPChart.weighted_nil =>
                    return D.Some(false)
                NLPChart.weighted_cons(_, weight, _) =>
                    return D.Some(weight)
        D.None =>
            return D.None

define lp_chart(s : Sequent) : D.Option[Bool] !{} =
    let asked <- question(LPChart, s)
    case asked
        D.Some(q) =>
            let rows <- LPChart.goals(["query"], LPChart.weighted_cons(q, true, LPChart.weighted_nil))
            case rows
                LPChart.weighted_nil =>
                    return D.Some(false)
                LPChart.weighted_cons(_, weight, _) =>
                    return D.Some(weight)
        D.None =>
            return D.None
```

## The verdict of search

`searched` gives the verdict of [`prove`](../proof.qvr.md) with the `Calculus` value that corresponds to each chart. A positive result counts only if its certificate passes `check`, and `Incomplete` and `Invalid` give no verdict. Two verdicts disagree unless both exist and are equal, so a sequent that either side cannot answer is reported as a mismatch.


```qvr
#! A proof counts only if its certificate passes the checker. An incomplete or
#! invalid search has no verdict.
define searched(calc : Calculus, s : Sequent) : D.Option[Bool] !{} =
    let result <- P.prove(calc, s)
    case result
        P.Proved(proof) =>
            let ok <- P.check(calc, s, proof)
            if ok then
                return D.Some(true)
            else
                return D.None
        P.Refuted =>
            return D.Some(false)
        _ =>
            return D.None

#! Two verdicts disagree unless both exist and are equal.
define disagree(chart : D.Option[Bool], search : D.Option[Bool]) : Bool !{} =
    case (chart, search)
        (D.Some(x), D.Some(y)) =>
            return x != y
        _ =>
            return true

define nl_differs(s : Sequent) : Bool !{} =
    let chart <- nl_chart(s)
    let search <- searched(NL, s)
    disagree(chart, search)

define l_differs(s : Sequent) : Bool !{} =
    let chart <- l_chart(s)
    let search <- searched(With(Associate(C.Plain), NL), s)
    disagree(chart, search)

define nlp_differs(s : Sequent) : Bool !{} =
    let chart <- nlp_chart(s)
    let search <- searched(With(Exchange(C.Plain), NL), s)
    disagree(chart, search)

define lp_differs(s : Sequent) : Bool !{} =
    let chart <- lp_chart(s)
    let search <- searched(With(Exchange(C.Plain), With(Associate(C.Plain), NL)), s)
    disagree(chart, search)
```

## Generated sequents

The sequents have three hypotheses each. For a triple of categories, `arrangements` builds both bracketings of all six orders, which gives twelve antecedents, and `sequents` pairs every antecedent with every goal of its family. There are six families: (i) the atoms $a$, $b$, $c$ with the goals $(a \bullet b) \bullet c$ and $a \bullet (b \bullet c)$; (ii) forward application of $a/b$ and $b/c$ to $c$, with the goal $a$; (iii) its backward mirror image; (iv) forward composition of $a/b$, $b/c$, and $c/d$, with the goal $a/d$; (v) its backward mirror image; and (vi) the hypotheses $a \bullet b$, $c$, $d$ with the goals $a \bullet ((b \bullet c) \bullet d)$ and $(a \bullet b) \bullet (c \bullet d)$. The two families with two goals contribute twenty-four sequents each and the other four contribute twelve each, for ninety-six in all.

Since the twelve arrangements of a family differ only in order and bracketing, the four calculi give different verdicts on them: a goal that $\mathbf{NL}$ derives from one arrangement is derived from more of them once association or exchange is available.


```qvr
#! The two bracketings of three hypotheses in the given order.
define trees(x : C.Category, y : C.Category, z : C.Category) : D.List[Structure] !{} =
    let left = Combine(C.Plain, Combine(C.Plain, Hyp(x), Hyp(y)), Hyp(z))
    let right = Combine(C.Plain, Hyp(x), Combine(C.Plain, Hyp(y), Hyp(z)))
    return D.Cons(left, D.Cons(right, D.Nil))

#! Both bracketings of each of the six orders of three hypotheses.
define arrangements(x : C.Category, y : C.Category, z : C.Category) : D.List[Structure] !{} =
    let xyz <- trees(x, y, z)
    let xzy <- trees(x, z, y)
    let yxz <- trees(y, x, z)
    let yzx <- trees(y, z, x)
    let zxy <- trees(z, x, y)
    let zyx <- trees(z, y, x)
    D.concat[Structure](D.Cons(xyz, D.Cons(xzy, D.Cons(yxz, D.Cons(yzx, D.Cons(zxy, D.Cons(zyx, D.Nil)))))))

#! Every antecedent paired with every goal.
define sequents(xs : D.List[Structure], goals : D.List[C.Category]) : D.List[Sequent] !{} =
    case xs
        D.Nil =>
            return D.Nil
        D.Cons(x, rest) =>
            let here <- each(x, goals)
            let others <- sequents(rest, goals)
            D.append[Sequent](here, others)
where
    define each(x : Structure, targets : D.List[C.Category]) : D.List[Sequent] !{} =
        case targets
            D.Nil =>
                return D.Nil
            D.Cons(g, more) =>
                let tail <- each(x, more)
                return D.Cons(Entails(x, g), tail)

#! Both orders of two hypotheses under one plain fork.
define pairs(x : C.Category, y : C.Category) : D.List[Structure] !{} =
    let xy = Combine(C.Plain, Hyp(x), Hyp(y))
    let yx = Combine(C.Plain, Hyp(y), Hyp(x))
    return D.Cons(xy, D.Cons(yx, D.Nil))

#! Five families of sequents in which no sequent of a cut-free proof has more
#! than three hypotheses. They exercise product introduction and elimination,
#! both application rules, both introduction rules, and the structural rules
#! that relate the arrangements of three hypotheses.
define cases() : D.List[Sequent] !{} =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let c = C.Atom("c")
    let leaves <- arrangements(a, b, c)
    let products <- sequents(leaves, D.Cons(C.Times(C.Times(a, b), c), D.Cons(C.Times(a, C.Times(b, c)), D.Nil)))
    let forward <- arrangements(C.Over(a, b), C.Over(b, c), c)
    let applications <- sequents(forward, D.Cons(a, D.Nil))
    let backward <- arrangements(c, C.Under(b, c), C.Under(a, b))
    let coapplications <- sequents(backward, D.Cons(a, D.Nil))
    let divisions = D.Cons(C.Over(a, c), D.Cons(C.Under(a, c), D.Nil))
    let chain <- pairs(C.Over(a, b), C.Over(b, c))
    let compositions <- sequents(chain, divisions)
    let cochain <- pairs(C.Under(b, c), C.Under(a, b))
    let cocompositions <- sequents(cochain, divisions)
    let factors <- pairs(C.Times(a, b), c)
    let unpacked <- sequents(factors, D.Cons(C.Times(a, C.Times(b, c)), D.Cons(C.Times(C.Times(a, b), c), D.Cons(C.Times(c, C.Times(a, b)), D.Nil))))
    D.concat[Sequent](D.Cons(products, D.Cons(applications, D.Cons(coapplications, D.Cons(compositions, D.Cons(cocompositions, D.Cons(unpacked, D.Nil)))))))
```

## Agreement in each calculus

The first test checks the size of the generated list. Each of the other four collects the sequents on which one chart and the search disagree and expects that list to be empty. The tests thus establish agreement on these ninety-six sequents for each calculus, and they say nothing about sequents with more hypotheses, with modes other than the plain one, or with the other connectives of the package.


```qvr
define size() : Int !{} =
    let all <- cases()
    D.length[Sequent](all)

#! The generated sequents on which the NL chart and search disagree.
define nl_mismatches() : D.List[Sequent] !{} =
    let all <- cases()
    D.filter[Sequent](nl_differs, all)

define l_mismatches() : D.List[Sequent] !{} =
    let all <- cases()
    D.filter[Sequent](l_differs, all)

define nlp_mismatches() : D.List[Sequent] !{} =
    let all <- cases()
    D.filter[Sequent](nlp_differs, all)

define lp_mismatches() : D.List[Sequent] !{} =
    let all <- cases()
    D.filter[Sequent](lp_differs, all)

test "the generator yields sixty-two sequents" =
    expect size() == 62

test "chart and search agree on every generated sequent in NL" [fuel=1000000000] =
    expect nl_mismatches() == D.Nil

test "chart and search agree on every generated sequent in L" [fuel=1000000000] =
    expect l_mismatches() == D.Nil

test "chart and search agree on every generated sequent in NLP" [fuel=1000000000] =
    expect nlp_mismatches() == D.Nil

test "chart and search agree on every generated sequent in LP" [fuel=1000000000] =
    expect lp_mismatches() == D.Nil
```

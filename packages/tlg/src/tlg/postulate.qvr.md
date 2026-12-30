---
title: "Instantiating structural postulates"
description: "Matches a structural postulate against an antecedent, returning the rewritten structure and the permutation of lexical meanings."
---

A structural postulate acts on a particular antecedent and on the meanings of the words in it. A postulate is stated once, over variables, and
applied to whatever subtree of an antecedent matches it. Applying it has two
consequences that must stay aligned: the antecedent changes shape, and the
lexical meanings attached to its hypotheses change order. Moving a marked
constituent past its sister, for instance, preserves the order of the words
within the moved constituent while reversing the order of the two constituents.

This module defines the matcher that computes both consequences from one pass
over the pattern. Given the conclusion pattern $P$, the premise pattern $Q$, and
a structure $\Gamma$, `instantiate` returns the structure that $Q$ denotes under
the substitution that matches $P$ to $\Gamma$, together with the permutation of
hypothesis positions that the step induces. The [directional postulate in the worked
proof](examples/conformance.qvr.md#a-local-postulate) tests both the syntactic
change and the resulting order of the terms on one sequent.

## Matching the conclusion

A pattern is a tree over variables $x_i$, forks, and marks (see the
[structural language](structure.qvr.md#structural-permissions), which declares
`Pattern` as a sort of the syntax `Calculi`), and a substitution $\sigma$ assigns a structure to each variable.
Matching finds the $\sigma$ with $P\sigma = \Gamma$, if there is one, by the
three clauses

$$
\mathrm{match}(x_i, \Gamma) = \lbrace x_i \mapsto \Gamma\rbrace , \qquad
\mathrm{match}(\langle P \rangle^m, \langle \Gamma \rangle^m) = \mathrm{match}(P, \Gamma),
$$

$$
\mathrm{match}(P_1 \circ_m P_2,\ \Gamma_1 \circ_m \Gamma_2) = \mathrm{match}(P_1, \Gamma_1) \cup \mathrm{match}(P_2, \Gamma_2),
$$

and matching fails in every other case, in particular when two modes disagree.
Since [validation](structure.qvr.md#checking-a-structural-postulate) requires
each variable to occur once in $P$, the union is always of substitutions with
disjoint domains and $\sigma$ is unique. A `Slot` matches an entire subtree,
while `Fork` and `Mark` constrain its form and mode.

The private function `capture` implements the three clauses as a fold of the
pattern $P$. Each binding it
returns also records the position of the first hypothesis of the matched
subtree, counted from the left edge of $\Gamma$.

```qvr
import std.data as D
import categorial as C
import tlg.structure as T
open T

family Binding : Type
    constructor Bound : Int, Structure, Int -> Binding

define capture(p : Pattern, x : Structure, start : Int) : D.Option[D.List[Binding]] !{} =
    let match <- T.Calculi.Pattern.fold[Structure * Int -> D.Option[D.List[Binding]] !{}](slot, fork, mark, p)
    match((x, start))
where
    define slot(i : Int) : Structure * Int -> D.Option[D.List[Binding]] !{} =
        return place -> bound(i, place)
    define bound(i : Int, place : Structure * Int) : D.Option[D.List[Binding]] !{} =
        let (y, first) = place
        return D.Some(D.Cons(Bound(i, y, first), D.Nil))
    define fork(m : C.Mode, left : Structure * Int -> D.Option[D.List[Binding]] !{}, right : Structure * Int -> D.Option[D.List[Binding]] !{}) : Structure * Int -> D.Option[D.List[Binding]] !{} =
        return place -> forked(m, left, right, place)
    define forked(m : C.Mode, left : Structure * Int -> D.Option[D.List[Binding]] !{}, right : Structure * Int -> D.Option[D.List[Binding]] !{}, place : Structure * Int) : D.Option[D.List[Binding]] !{} =
        let (y, first) = place
        case y
            Combine(n, a, b) if m == n =>
                let length <- width(a)
                let before <- left((a, first))
                let after <- right((b, first + length))
                case (before, after)
                    (D.Some(xs), D.Some(ys)) =>
                        let all <- D.append[Binding](xs, ys)
                        return D.Some(all)
                    _ =>
                        return D.None
            _ =>
                return D.None
    define mark(m : C.Mode, inner : Structure * Int -> D.Option[D.List[Binding]] !{}) : Structure * Int -> D.Option[D.List[Binding]] !{} =
        return place -> marked(m, inner, place)
    define marked(m : C.Mode, inner : Structure * Int -> D.Option[D.List[Binding]] !{}, place : Structure * Int) : D.Option[D.List[Binding]] !{} =
        let (y, first) = place
        case y
            Bracket(n, body) if m == n =>
                inner((body, first))
            _ =>
                return D.None
```

## Instantiating the premise

The premise is $Q\sigma$, which `build` computes by a fold of the pattern $Q$.
For each slot in $Q$, the fold retrieves the subtree bound to it and the
interval of positions that the subtree occupied in $\Gamma$. At a fork it
joins the two subtrees with `combine` and concatenates their intervals, and at
a mark it restores the bracket. The private function `positions` numbers the
hypotheses of a bound subtree from the position of its first one.

The intervals, concatenated in the order in which the slots occur
in $Q$, give a list $\rho = [\rho_0, \dots, \rho_{n-1}]$, where $n$ is the
[width](structure.qvr.md#antecedents) of $\Gamma$ and $\rho_k$ is the position in
the conclusion of the hypothesis at position $k$ in the premise. Because $P$ and
$Q$ contain the same variables once each, $\rho$ is a permutation of
$0, \dots, n-1$. The [semantic interpretation](semantics.qvr.md#structural-steps)
applies $\rho$ to the lexical terms.

```qvr
# The positions of the hypotheses of a structure whose first one is at `start`.
define positions(x : Structure, start : Int) : D.List[Int] !{} =
    let formulas <- hypotheses(x)
    let (_, numbered) <- D.fold_left[C.Category, Int * D.List[Int]](next, (start, (D.Nil : D.List[Int])), formulas)
    return numbered
where
    define next(before : Int * D.List[Int], a : C.Category) : Int * D.List[Int] !{} =
        let (i, earlier) = before
        let numbers <- D.append[Int](earlier, D.Cons(i, D.Nil))
        return (i + 1, numbers)

define lookup(i : Int, env : D.List[Binding]) : D.Option[Structure * D.List[Int]] !{} =
    D.List.fold[Binding, D.Option[Structure * D.List[Int]]](unbound, binding, env)
where
    define unbound(nothing : Unit) : D.Option[Structure * D.List[Int]] !{} =
        return D.None
    define binding(b : Binding, rest : D.Option[Structure * D.List[Int]]) : D.Option[Structure * D.List[Int]] !{} =
        let Bound(j, x, start) = b
        if i == j then
            let order <- positions(x, start)
            return D.Some((x, order))
        else
            return rest

define build(p : Pattern, env : D.List[Binding]) : D.Option[Structure * D.List[Int]] !{} =
    T.Calculi.Pattern.fold[D.Option[Structure * D.List[Int]]](slot, fork, mark, p)
where
    define slot(i : Int) : D.Option[Structure * D.List[Int]] !{} =
        lookup(i, env)
    define fork(m : C.Mode, left : D.Option[Structure * D.List[Int]], right : D.Option[Structure * D.List[Int]]) : D.Option[Structure * D.List[Int]] !{} =
        case (left, right)
            (D.Some((x, xs)), D.Some((y, ys))) =>
                let joined <- combine(m, x, y)
                let order <- D.append[Int](xs, ys)
                return D.Some((joined, order))
            _ =>
                return D.None
    define mark(m : C.Mode, inner : D.Option[Structure * D.List[Int]]) : D.Option[Structure * D.List[Int]] !{} =
        case inner
            D.Some((x, order)) =>
                return D.Some((Bracket(m, x), order))
            D.None =>
                return D.None
```

## Calling the matcher

`instantiate` is pure. It returns `D.None` if the modes disagree, if a required
bracket or fork is missing, or if the premise pattern contains a variable that
the conclusion pattern does not bind, which validation excludes. For the
postulate with conclusion pattern $\langle x_0 \rangle^k \circ x_1$ and premise
pattern $x_1 \circ \langle x_0 \rangle^k$, applied to the conclusion
$\langle A \rangle^k \circ B$, it returns the premise
$B \circ \langle A \rangle^k$ with $\rho = [1, 0]$. The function does not
validate its patterns. To check the calculus and the sequent together, use
[`canonical`](structure.qvr.md#checking-a-structural-postulate).

```qvr
#! For a validated postulate, the list gives the zero-based position in the
#! conclusion of each hypothesis in the premise.
export define instantiate(conclusion : Pattern, premise : Pattern, x : Structure) : D.Option[Structure * D.List[Int]] !{} =
    let ready <- capture(conclusion, x, 0)
    case ready
        D.Some(env) =>
            let result <- build(premise, env)
            return result
        D.None =>
            return D.None
```

The rule `postulate` of the [structural rules](rules.qvr.md#structural-rules)
calls `instantiate` on each subtree of an antecedent, and a calculus built with
[`marked_exchange`](structure.qvr.md#presets) includes the two postulates of
controlled movement.

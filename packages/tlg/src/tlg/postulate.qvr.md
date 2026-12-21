---
title: "Instantiating structural postulates"
description: "Matches a structural postulate against an antecedent, returning the rewritten structure and the permutation of lexical meanings."
---

What does a structural postulate do to a particular antecedent, and to the
meanings of the words in it? A postulate is stated once, over variables, and
applied to whatever subtree of an antecedent matches it. Applying it has two
consequences that must stay aligned: the antecedent changes shape, and the
lexical meanings attached to its hypotheses change order. Moving a marked
constituent past its sister, for instance, preserves the order of the words
within the moved constituent while reversing the order of the two constituents.

This module defines the matcher that computes both consequences from one pass
over the pattern. Given the conclusion pattern $P$, the premise pattern $Q$, and
a structure $\Gamma$, `instantiate` returns the structure that $Q$ denotes under
the substitution that matches $P$ to $\Gamma$, together with the permutation of
hypothesis positions that the step induces. The module contains no test of its
own. The [directional postulate in the worked
proof](examples/conformance.qvr.md#a-local-postulate) tests both the syntactic
change and the resulting order of the terms on one sequent.

## Matching the conclusion

A pattern is a tree over variables $x_i$, forks, and marks (see the
[structural language](structure.qvr.md#structural-permissions), which defines
`Pattern`), and a substitution $\sigma$ assigns a structure to each variable.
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

The private function `capture` implements the three clauses. Each binding it
returns also records the position of the first hypothesis of the matched
subtree, counted from the left edge of $\Gamma$.

```qvr
import std.data as D
import tlg.structure as T
open T

family Binding : Type
    constructor Bound : Int * Structure * Int -> Binding

define capture(p : Pattern, x : Structure, start : Int) : D.Option[D.List[Binding]] !{} =
    case (p, x)
        (Slot(i), _) =>
            return D.Some(D.Cons(Bound(i, x, start), D.Nil))
        (Mark(m, child), Bracket(n, body)) if m == n =>
            let matched <- capture(child, body, start)
            return matched
        (Fork(m, l, r), Combine(n, a, b)) if m == n =>
            let length <- width(a)
            let left <- capture(l, a, start)
            let right <- capture(r, b, start + length)
            case (left, right)
                (D.Some(xs), D.Some(ys)) =>
                    let all <- D.append[Binding](xs, ys)
                    return D.Some(all)
                _ =>
                    return D.None
        _ =>
            return D.None
```

## Instantiating the premise

The premise is $Q\sigma$. For each slot in $Q$, `build` retrieves the subtree
bound to it and the interval of positions that the subtree occupied in
$\Gamma$. Concatenating those intervals in the order in which the slots occur
in $Q$ gives a list $\rho = [\rho_0, \dots, \rho_{n-1}]$, where $n$ is the
[width](structure.qvr.md#antecedents) of $\Gamma$ and $\rho_k$ is the position in
the conclusion of the hypothesis at position $k$ in the premise. Because $P$ and
$Q$ contain the same variables once each, $\rho$ is a permutation of
$0, \dots, n-1$. The [semantic interpretation](semantics.qvr.md#structural-steps)
applies $\rho$ to the lexical terms.

```qvr
define lookup(i : Int, env : D.List[Binding]) : D.Option[Structure * D.List[Int]] !{} =
    case env
        D.Nil =>
            return D.None
        D.Cons(Bound(j, x, start), rest) =>
            if i == j then
                let n <- width(x)
                let order <- D.range(start, start + n)
                return D.Some((x, order))
            else
                let result <- lookup(i, rest)
                return result

define build(p : Pattern, env : D.List[Binding]) : D.Option[Structure * D.List[Int]] !{} =
    case p
        Slot(i) =>
            let result <- lookup(i, env)
            return result
        Mark(m, child) =>
            let body <- build(child, env)
            case body
                D.Some((x, order)) =>
                    return D.Some((Bracket(m, x), order))
                D.None =>
                    return D.None
        Fork(m, l, r) =>
            let left <- build(l, env)
            let right <- build(r, env)
            case (left, right)
                (D.Some((x, xs)), D.Some((y, ys))) =>
                    let result <- combine(m, x, y)
                    let order <- D.append[Int](xs, ys)
                    return D.Some((result, order))
                _ =>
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

The [structural rule](rules.qvr.md#structural-rules) calls `instantiate` at each
subtree of an antecedent, and a calculus built with
[`marked_exchange`](structure.qvr.md#presets) includes the two postulates of
controlled movement.

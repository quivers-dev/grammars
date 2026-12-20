---
title: First-order analyses of Lambek categories
description: Translate Lambek categories into position formulas and check their proofs with the shared linear-logic kernel.
---

A lexical entry assigns a category to an occurrence in a string. The first-order translation records that occurrence's left and right boundaries in the predicate arguments. The [linear-logic kernel](https://github.com/quivers-dev/logics/tree/main/packages/linear_logic) checks the arguments of each inference and accounts for each hypothesis occurrence separately.

`Logic` and `Proof` denote the shared types. The constructors and checking operations are re-exported here so that a TLG analysis can construct a proof and check a sentence through the same import. Grammars that start with first-order predicates can call `check` directly.

```qvr
import std.data as D
import categorial as C
export import linear_logic (Logic, Fun, End, Arg, Pred, Tensor, Implies, All, Exists, constant, span, scoped)
import linear_logic as M
export import linear_logic.first_order (Proof, Hyp, Abstract, Apply, Pair, Unpack, Generalize, Specialize, Pack, Open, infer, check)
```

## From a Lambek category to a formula

A Lambek category that spans the string from position $l$ to position $r$ is
translated into a formula $\lVert A\rVert^{l,r}$ by the sort-zero case of
[Moot (2013, Table 5, equations (1)–(3))](https://doi.org/10.48550/arXiv.1305.6238):

$$
\lVert p\rVert^{l,r} = p(l, r), \qquad
\lVert A \bullet B\rVert^{l,r} = \exists x.\ \lVert A\rVert^{l,x} \otimes \lVert B\rVert^{x,r},
$$

$$
\lVert A / B\rVert^{l,r} = \forall x.\ \lVert B\rVert^{r,x} \multimap \lVert A\rVert^{l,x}, \qquad
\lVert B \backslash A\rVert^{l,r} = \forall x.\ \lVert B\rVert^{x,l} \multimap \lVert A\rVert^{x,r}.
$$

We existentially quantify over the interior boundary of a product and
universally quantify over the far endpoint of the argument to either slash.
Each clause thus introduces one binder, requiring us to shift both existing
endpoints past it.

Given one of the shared
[categories](https://github.com/quivers-dev/grammars/blob/main/packages/categorial/src/categorial.qvr.md),
`translate` returns `None` if a connective falls outside the ordinary Lambek
signature. For instance, to preserve a feature annotation we would need to
specify how the corresponding predicate takes that feature as an argument.

```qvr
define place(a : C.Category, l : Logic.Term, r : Logic.Term) : D.Option[Logic.Formula] !{} =
    case a
        C.Atom(name) =>
            let atom <- span(name, l, r)
            return D.Some(atom)
        _ =>
            let x = Logic.Term.var(0)
            let i <- Logic.Term.shift(l, 0, 1)
            let j <- Logic.Term.shift(r, 0, 1)
            let op <- C.binary(a)
            case op
                D.Some((C.Multiply(C.Plain), left, right)) =>
                    let one <- place(left, i, x)
                    let two <- place(right, x, j)
                    case (one, two)
                        (D.Some(p), D.Some(q)) =>
                            return D.Some(Exists(Tensor(p, q)))
                        _ =>
                            return D.None
                D.Some((C.Divide(dir, C.Plain), result, arg)) =>
                    if dir == C.Right then
                        let right <- division(arg, result, j, x, i, x)
                        return right
                    else
                        let left <- division(arg, result, x, i, x, j)
                        return left
                _ =>
                    return D.None
where
    define division(arg : C.Category, result : C.Category, start : Logic.Term, end : Logic.Term, out_l : Logic.Term, out_r : Logic.Term) : D.Option[Logic.Formula] !{} =
        let first <- place(arg, start, end)
        let second <- place(result, out_l, out_r)
        case (first, second)
            (D.Some(p), D.Some(q)) =>
                return D.Some(All(Implies(p, q)))
            _ =>
                return D.None

export define translate(a : C.Category, l : Logic.Term, r : Logic.Term, parameters : Int) : D.Option[Logic.Formula] !{} =
    let left <- M.term_ok(l, parameters)
    let right <- M.term_ok(r, parameters)
    if left && right && parameters >= 0 then
        let result <- place(a, l, r)
        return result
    else
        return D.None
```

The checker verifies the derivation and the witness chosen at each
instantiation. A grammar author specifies these in the certificate. For
discontinuity described by indexed separators, see the [checker for displacement
proofs](hypersequent.qvr.md).

Since implication introduction can discharge the last remaining assumption,
translating a category into MILL1 need not preserve the Lambek restriction on
empty antecedents. Use the [sequent checker](proof.qvr.md) when an analysis
depends on this restriction.

## A lexical assignment

In the case of grammars simple in the input string
([Moot, 2013, §3.2](https://doi.org/10.48550/arXiv.1305.6238)), `check_sentence` takes one category per word
in the order of the words. Numbering the boundaries of a string of length $n$
from 0 through $n$, we assign the occurrence at position $i$ the hypothesis
$\lVert A_i\rVert^{i,i+1}$ and require the goal $\lVert C\rVert^{0,n}$. A grammar assigning
first-order formulas directly can use `check`.

```qvr
export define boundary(i : Int) : Logic.Term !{} =
    let label <- D.show_int(i)
    return Fun(label, End)

export define check_sentence(xs : D.List[C.Category], p : Proof, goal : C.Category) : Bool !{} =
    let n <- D.length[C.Category](xs)
    let first <- boundary(0)
    let last <- boundary(n)
    let target <- place(goal, first, last)
    let lexical <- positions(xs, 0, first)
    case (lexical, target)
        (D.Some(words), D.Some(result)) =>
            let ok <- check(words, p, result, 0)
            return ok
        _ =>
            return false
where
    define positions(rest : D.List[C.Category], i : Int, start : Logic.Term) : D.Option[D.List[Logic.Formula]] !{} =
        case rest
            D.Nil =>
                return D.Some(D.Nil)
            D.Cons(a, more) =>
                let stop <- boundary(i + 1)
                let item <- place(a, start, stop)
                let tail <- positions(more, i + 1, stop)
                case (item, tail)
                    (D.Some(h), D.Some(t)) =>
                        return D.Some(D.Cons(h, t))
                    _ =>
                        return D.None
```

The [worked proofs](examples/first_order.qvr.md#a-dutch-verb-cluster) apply the
checker to a Dutch verb cluster, where a predicate with two pairs of positions
represents a discontinuous infinitive.

## References

- Moot, R. (2013). Extended Lambek calculi and first-order linear logic. *arXiv*. [doi:10.48550/arXiv.1305.6238](https://doi.org/10.48550/arXiv.1305.6238)
- Moot, R., & Piazza, M. (2001). Linguistic applications of first order intuitionistic linear logic. *Journal of Logic, Language and Information*, 10(2), 211–232. [doi:10.1023/A:1008399708659](https://doi.org/10.1023/A:1008399708659)

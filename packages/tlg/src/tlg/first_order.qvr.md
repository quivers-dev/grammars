---
title: First-order analyses of Lambek categories
description: Translate Lambek categories into position formulas and check their proofs with the shared linear-logic kernel.
---

A lexical entry assigns a category to an occurrence in a string. The first-order translation records that occurrence's left and right boundaries in the predicate arguments. The [linear-logic kernel](https://github.com/quivers-dev/logics/tree/f2ab7dd01c23710729c9506b6008c8c4764c8613/packages/linear_logic) checks the arguments of each inference and accounts for each hypothesis occurrence separately.

`Logic` and `Proof` denote the shared types. The constructors and checking operations are re-exported here so that a TLG analysis can construct a proof and check a sentence through the same import. Grammars that start with first-order predicates can call `check` directly.

```qvr
import std.data as D
import categorial as C
import substructural_logic as S
import linear_logic.lambek as P
export import linear_logic (Logic, Fun, End, Arg, Pred, Tensor, Implies, All, Exists, constant, span, scoped)
import linear_logic as M
export import linear_logic.first_order (Proof, Hyp, Abstract, Apply, Pair, Unpack, Generalize, Specialize, Pack, Open, infer, check)
```

## Position formulas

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

The category adapter implements `substructural_logic.Formulas` for the shared
[categories](https://github.com/quivers-dev/grammars/blob/main/packages/categorial/src/categorial.qvr.md). The Logics `Positions`
functor handles the connective clauses and binding. TLG provides a predicate
name for each unannotated atom. `translate` returns `None` when the translation
refuses the category or an endpoint is out of scope.

```qvr
module Categories : S.Formulas
    export family Formula : Type = C.Category
    export family Mode : Type = C.Mode
    export family Direction : Type = C.Direction

    export define same_formula(a : Formula, b : Formula) : Bool !{} =
        return a == b

    export define same_mode(a : Mode, b : Mode) : Bool !{} =
        return a == b

    export define same_direction(a : Direction, b : Direction) : Bool !{} =
        return a == b

    export define plain() : Mode !{} =
        return C.Plain

    export define leftward() : Direction !{} =
        return C.Left

    export define rightward() : Direction !{} =
        return C.Right

    export define canonical(a : Formula) : D.Option[Formula] !{} =
        C.canonical(a)

    export define view(a : Formula) : S.Shape[Formula, Mode, Direction] !{} =
        let shape <- C.binary(a)
        case shape
            D.Some((C.Divide(d, m), result, argument)) =>
                return S.Residual(d, m, result, argument)
            D.Some((C.Multiply(m), left, right)) =>
                return S.Product(m, left, right)
            D.Some((C.Both, left, right)) =>
                return S.Meet(left, right)
            D.Some((C.Either, left, right)) =>
                return S.Join(left, right)
            D.None =>
                case a
                    C.Diamond(m, child) =>
                        return S.Diamond(m, child)
                    C.Boxed(m, child) =>
                        return S.Box(m, child)
                    C.One =>
                        return S.Unit
                    _ =>
                        return S.Atomic

module AtomNames : P.AtomPredicates
    export family Formula : Type = C.Category

    export define predicate(a : Formula) : D.Option[String] !{} =
        case a
            C.Atom(name) =>
                return D.Some(name)
            _ =>
                return D.None

module Positions = P.Positions(Categories, AtomNames)

define place(a : C.Category, l : Logic.Term, r : Logic.Term) : D.Option[Logic.Formula] !{} =
    let translated <- Positions.place(a, l, r)
    case translated
        D.Ok(f) =>
            return D.Some(f)
        D.Err(_) =>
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

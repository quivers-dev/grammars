---
title: First-order analyses of Lambek categories
description: Translate Lambek categories into position formulas and check their proofs with the shared linear-logic kernel.
---

A categorial analysis whose constituents are not contiguous still needs a check. A lexical entry assigns a category to an occurrence in a string,
and the first-order translation of [Moot & Piazza (2001)](https://doi.org/10.1023/A:1008399708659)
records the left and right boundaries of that occurrence as arguments of a
predicate. A proof in first-order multiplicative intuitionistic linear logic
(MILL1) over the translated formulas then accounts for each hypothesis
occurrence separately, and a predicate with more than two position arguments
can describe a discontinuous constituent.

This module defines the translation of the `categorial` categories and a check
of a sentence against a proof. It defines neither the logic nor the proof
checker. The formula language `Logic`, its constructors `Fun`, `End`, `Arg`,
`Pred`, `Tensor`, `Implies`, `All`, and `Exists`, and the functions `constant`,
`span`, and `scoped` are defined in
[`linear_logic`](https://github.com/quivers-dev/logics/blob/f2ab7dd01c23710729c9506b6008c8c4764c8613/packages/linear_logic/src/linear_logic.qvr.md).
The family `Proof`, its nine constructors (`Hyp`, `Abstract`, `Apply`, `Pair`,
`Unpack`, `Generalize`, `Specialize`, `Pack`, `Open`), and the functions `infer`
and `check` are defined in
[`linear_logic.first_order`](https://github.com/quivers-dev/logics/blob/f2ab7dd01c23710729c9506b6008c8c4764c8613/packages/linear_logic/src/linear_logic/first_order.qvr.md).
Their contracts are stated there.

The import block re-exports all of these names, so that a TLG analysis can
construct a proof and check a sentence through one import. A grammar that
starts from first-order predicates can call `check` directly.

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
[Moot (2013, Table 5, equations (1)–(3))](https://doi.org/10.48550/arXiv.1305.6238), whose clauses are
the following.

$$
\lVert p\rVert^{l,r} = p(l, r), \qquad
\lVert A \bullet B\rVert^{l,r} = \exists x.\ \lVert A\rVert^{l,x} \otimes \lVert B\rVert^{x,r},
$$

$$
\lVert A / B\rVert^{l,r} = \forall x.\ \lVert B\rVert^{r,x} \multimap \lVert A\rVert^{l,x}, \qquad
\lVert B \backslash A\rVert^{l,r} = \forall x.\ \lVert B\rVert^{x,l} \multimap \lVert A\rVert^{x,r}.
$$

The interior boundary of a product is existentially quantified, and the far
endpoint of the argument to either slash is universally quantified. Each clause
thus introduces one binder, and both existing endpoints are shifted past it.

The clauses themselves are implemented by the functor `Positions` of
[`linear_logic.lambek`](https://github.com/quivers-dev/logics/blob/f2ab7dd01c23710729c9506b6008c8c4764c8613/packages/linear_logic/src/linear_logic/lambek.qvr.md),
which also defines the signature `AtomPredicates`. `Positions` takes a language
of formulas, in the sense of the signature `Formulas` of
[`substructural_logic`](https://github.com/quivers-dev/logics/blob/f2ab7dd01c23710729c9506b6008c8c4764c8613/packages/substructural_logic/src/substructural_logic.qvr.md),
and a predicate name for each of its atoms. This module supplies both
arguments for the
[categories](https://github.com/quivers-dev/grammars/blob/main/packages/categorial/src/categorial.qvr.md)
of `categorial`: the private module `Categories` implements `Formulas`, and
`AtomNames` names an atom without features by its own name.

`translate(a, l, r, parameters)` returns the formula $\lVert a\rVert^{l,r}$,
where `parameters` is the number of free term variables that the endpoints may
mention. It returns `D.None` when an endpoint is out of scope, when
`parameters` is negative, or when the translation refuses the category. The
translation refuses an atom with a feature bundle, since `AtomNames` assigns it
no predicate, and it refuses a division or product in a mode other than the
plain one, a unary modality, an additive, and the unit.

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
instantiation. A grammar author specifies these in the certificate, and the
module does not search for them. For discontinuity described by indexed
separators, see the [checker for displacement proofs](hypersequent.qvr.md).

Since implication introduction can discharge the last remaining assumption,
translating a category into MILL1 need not preserve the Lambek restriction on
empty antecedents. Use the [sequent checker](proof.qvr.md) when an analysis
depends on this restriction.

## A lexical assignment

For a grammar that is simple in the input string
([Moot, 2013, §3.2](https://doi.org/10.48550/arXiv.1305.6238)), `check_sentence` takes one category per word
in the order of the words. With the boundaries of a string of length $n$
numbered from 0 through $n$, the occurrence at position $i$ is assigned the
hypothesis $\lVert A_i\rVert^{i,i+1}$, and the goal is $\lVert C\rVert^{0,n}$.
`boundary(i)` is the constant that names boundary $i$, as defined by `Positions.boundary` in `linear_logic.lambek`. `check_sentence` returns
`false` when any category has no translation as well as when the proof fails.

```qvr
export define boundary(i : Int) : Logic.Term !{} =
    Positions.boundary(i)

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

This module contains no test of its own. The
[worked proofs](examples/first_order.qvr.md#a-dutch-verb-cluster) apply the
checker to a Dutch verb cluster, where a predicate with two pairs of positions
represents a discontinuous infinitive.

## References

- Moot, R. (2013). Extended Lambek calculi and first-order linear logic. *arXiv*. [doi:10.48550/arXiv.1305.6238](https://doi.org/10.48550/arXiv.1305.6238)
- Moot, R., & Piazza, M. (2001). Linguistic applications of first order intuitionistic linear logic. *Journal of Logic, Language and Information*, 10(2), 211–232. [doi:10.1023/A:1008399708659](https://doi.org/10.1023/A:1008399708659)

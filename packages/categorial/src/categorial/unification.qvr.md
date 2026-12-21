---
title: "Application over feature structures"
description: "Applies a functor encoded as a feature structure to its argument, letting argument and result share values such as number."
---

If a modifier combines with a plural noun, something must ensure that the resulting phrase is plural. The [unification of
categories](compatibility.qvr.md#unification) cannot express this requirement,
since it constrains the argument and the result of a slash separately. Following
[Uszkoreit (1986, §§1.2–1.3)](https://doi.org/10.3115/991365.991422), we instead
represent the argument and result of a functor as parts of a single [feature
structure](https://en.wikipedia.org/wiki/Feature_structure), in which their
values for number can be identified while their other attributes remain
independent.

This module defines application for functors represented in this way. It first
gives two layouts for the attributes of a functor, then states application for
two expressions in surface order, and finally shows why the result must be
extracted only after the argument has been unified with the functor.

## Two layouts for a functor

A functor is a graph, in the sense of
[`grammar.structures`](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar/structures.qvr.md),
with three distinguished paths: `arg` leads to the description of the argument
it seeks, `val` to the description of the result, and `dir` to a symbol, `left`
or `right`, that gives the side on which the argument occurs. A functor of
category $X / Y$ thus corresponds to the structure in (1).

$$
\begin{bmatrix}
\mathrm{val} & X \\
\mathrm{arg} & Y \\
\mathrm{dir} & \mathit{right}
\end{bmatrix}
\tag{1}
$$

`Layout` offers two ways of placing these attributes. In the `Direct` layout,
`arg`, `val`, and `dir` are attributes of the functor itself. In the `Nested`
layout, they are attributes of its `function` value, so that each of the three
paths is prefixed with `function`. The nested layout separates the grammatical
properties of a modifier from the properties of the function it denotes: a
modifier can be an adjective at its root while its argument and result are both
nominal.

The attribute names `arg`, `val`, `dir`, and `function` and the symbols `left`
and `right` are fixed by this module. A client chooses the layout and builds
its functors with those names.

```qvr
import std.data as D
import grammar.structures as G
import grammar.sorts as S
import categorial as C

export family Layout : Type deriving (Eq, Show)
    constructor Direct : Layout
    constructor Nested : Layout

define field(layout : Layout, name : String) : D.List[String] !{} =
    case layout
        Direct =>
            return D.Cons(name, D.Nil)
        Nested =>
            return D.Cons("function", D.Cons(name, D.Nil))

define orientation(side : C.Direction) : S.Sort !{} =
    case side
        C.Right =>
            return S.Symbol("right")
        C.Left =>
            return S.Symbol("left")
```

## Application in surface order

Let $F$ be the graph of a functor and $A$ the graph of its argument. Write
$F \sqcup_\pi G$ for the result of unifying $G$ with the value of the path
$\pi$ in $F$, which is defined only if $\pi$ is defined in $F$ and the two
descriptions are consistent, and write $F|_\pi$ for the subgraph of $F$
reachable from the value of $\pi$. Application on the side $\delta$ is then
given by (2).

$$
\mathrm{combine}_\delta(F, A) = \bigl((F \sqcup_{\mathrm{dir}} \delta) \sqcup_{\mathrm{arg}} A\bigr)\big|_{\mathrm{val}} \tag{2}
$$

The first unification checks that the functor seeks its argument on the side
where the argument occurs, the second imposes the constraints of the argument
on the functor, and the projection returns what the functor says about its
result. Each unification is carried out under the acyclic policy of
`grammar.structures`, which rejects a result that contains a cycle. This
requirement is the counterpart for graphs of the occurs check in the
unification of terms ([Robinson, 1965](https://doi.org/10.1145/321250.321253)).

`apply` takes a sort hierarchy, a layout, a direction, and two graphs. The
arguments `left` and `right` occur in surface order, and the direction
determines which of the two is the functor. In *the dog*, for instance, the
functor is the first of the two, while in *Kim sleeps* it is the second.
`apply` returns `None`, with no diagnostic, when (i) either graph has no
solution under the hierarchy, or the argument has more than one root; (ii) the path to `dir`, `arg`, or `val` is
undefined in the functor; (iii) the functor's `dir` is inconsistent with the
requested side; or (iv) the argument is inconsistent with the value of `arg`.

```qvr
#! Given two expressions in surface order, check the direction of application
#! and unify the argument with the functor's `arg` before projecting `val`.
export define apply(h : S.Hierarchy, layout : Layout, side : C.Direction, left : G.Graph, right : G.Graph) : D.Option[G.Graph] !{} =
    case side
        C.Right =>
            combine(h, layout, side, left, right)
        C.Left =>
            combine(h, layout, side, right, left)
```

## Projecting the value

Suppose that the result were extracted from the modifier before the argument
was unified with a plural noun. The two occurrences of the agreement feature
would then belong to distinct graphs, and the plurality of the noun would have
no bearing on the number of the phrase. `combine` thus projects the subgraph
rooted at `val` only after unification, as the order of operations in (2)
requires.

Reentrancy is what relates the argument to the result. When the paths
`arg.agr` and `val.agr` lead to the same node of $F$, a constraint that $A$
imposes on the first holds of the second, and the projection retains that node
because it is reachable from `val`. The [agreement
tests](examples/conformance.qvr.md) check which value survives projection in
each direction of application.

```qvr
define combine(h : S.Hierarchy, layout : Layout, side : C.Direction, functor : G.Graph, argument : G.Graph) : D.Option[G.Graph] !{} =
    let dir <- field(layout, "dir")
    let required <- orientation(side)
    let constraint <- G.rooted(D.Cons(G.Typed(0, required), D.Nil))
    let oriented <- G.unify_path(h, G.Acyclic, functor, 0, dir, constraint)
    case oriented
        D.None =>
            return D.None
        D.Some(g) =>
            let arg <- field(layout, "arg")
            let bound <- G.unify_path(h, G.Acyclic, g, 0, arg, argument)
            case bound
                D.Some(graph) =>
                    let val <- field(layout, "val")
                    let id <- G.at(graph, 0, val)
                    case id
                        D.Some(i) =>
                            G.project(graph, i)
                        D.None =>
                            return D.None
                D.None =>
                    return D.None
```

Application over feature structures generalizes the [application
rules](rules.qvr.md#selecting-the-directions-of-application) over
categories: the rules in the root module require the argument to have exactly
the category that the functor seeks, while (2) requires only that the two
descriptions be consistent and passes the result of reconciling them on to the
value.

## References

- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)
- Uszkoreit, H. (1986). Categorial unification grammars. *Coling 1986 Volume 1: The 11th International Conference on Computational Linguistics*, 187–194. [doi:10.3115/991365.991422](https://doi.org/10.3115/991365.991422)

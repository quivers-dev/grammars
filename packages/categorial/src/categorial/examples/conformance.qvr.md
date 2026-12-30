---
title: "A modifier that agrees with its argument"
description: "Builds a modifier whose argument and result share a number value, then checks that application recovers that number."
---

[Application over feature structures](../unification.qvr.md) should pass the number of a noun on to the phrase that a modifier forms with it. The phrase may
differ from the noun in many respects while agreeing with it in number. In
*small dogs*, for instance, the phrase is plural because the noun is. This
example builds such a modifier, following the representation of functors in
[Uszkoreit (1986)](https://doi.org/10.3115/991365.991422), and checks which
number each application returns.

## A functor with a shared value

The noun and the phrase are distinct nodes (1 and 2, respectively), both of
whose `agr` arcs lead to node 3. The modifier is the structure in (1), where
the tag $\boxed{1}$ marks the value that the argument and the result share,
i.e. node 3.

$$
\begin{bmatrix}
\mathrm{dir} & \delta \\
\mathrm{arg} & \begin{bmatrix} \mathit{noun} \\ \mathrm{agr} \quad \boxed{1} \end{bmatrix} \\
\mathrm{val} & \begin{bmatrix} \mathit{noun} \\ \mathrm{agr} \quad \boxed{1} \end{bmatrix}
\end{bmatrix}
\tag{1}
$$

Any constraint on the number of the noun thus holds of the phrase as well. In
the nested [representation of a
functor](../unification.qvr.md#two-layouts-for-a-functor), the modifier is
further specified as an adjective at its root while its argument and result
remain nominal.

`modifier` builds (1) in either layout from a direction symbol and the sort
that it requires of the shared `agr` value.

```qvr
import std.data as D
import grammar.structures as G
import grammar.sorts as S
import categorial as C
import categorial.unification as U

# The argument and result share the value of `agr`.
define modifier(layout : U.Layout, dir : String, expected : S.Sort) : G.Graph !{} =
    let links = D.Cons(G.Arc(1, "agr", 3), D.Cons(G.Arc(2, "agr", 3), D.Cons(G.Typed(3, expected), D.Nil)))
    let cats = D.Cons(G.Typed(1, S.Kind("noun")), D.Cons(G.Typed(2, S.Kind("noun")), links))
    let slots = D.Cons(G.Arc(0, "arg", 1), D.Cons(G.Arc(0, "val", 2), cats))
    let fields = D.Cons(G.Arc(0, "dir", 4), D.Cons(G.Typed(4, S.Symbol(dir)), slots))
    case layout
        U.Direct =>
            G.rooted(fields)
        U.Nested =>
            return G.Roots(D.Cons(5, D.Nil), D.Cons(G.Arc(5, "function", 0), D.Cons(G.Typed(5, S.Kind("adj")), fields)))
```

## Recovering number

In the first two applications of the test, only the noun specifies a value for
number. Since the success of application alone would show little about whether
the modifier enforces agreement, the test checks which value is recovered from
the result: `agrees` follows `agr` from the root of the result and compares the
sort it finds with the expected symbol.

```qvr
define noun(number : String) : G.Graph !{} =
    G.rooted(D.Cons(G.Typed(0, S.Kind("noun")), D.Cons(G.Arc(0, "agr", 1), D.Cons(G.Typed(1, S.Symbol(number)), D.Nil))))

define agrees(result : D.Option[G.Graph], expected : String) : Bool !{} =
    case result
        D.Some(g) =>
            let value <- G.at(g, 0, D.Cons("agr", D.Nil))
            case value
                D.Some(i) =>
                    let t <- G.label(g, i)
                    S.Sort.eq(t, S.Symbol(expected))
                D.None =>
                    return false
        D.None =>
            return false
```

## Varying the direction and agreement requirement

The test first places a modifier to the left of a singular noun and then places
one to the right of a plural noun. Application should fail if (i) the modifier
seeks its argument on the opposite side; (ii) it requires a singular argument
but combines with a plural noun; or (iii) the attributes of the functor are
sought at the root of a modifier that places them under `function`.

```qvr
test "argument information reaches a distinct result through a shared feature" =
    expect agrees(U.apply(S.Flat, U.Direct, C.Right, modifier(U.Direct, "right", S.AnySort), noun("sg")), "sg")
    expect agrees(U.apply(S.Flat, U.Nested, C.Left, noun("pl"), modifier(U.Nested, "left", S.AnySort)), "pl")
    expect U.apply(S.Flat, U.Direct, C.Right, modifier(U.Direct, "left", S.AnySort), noun("pl")) == D.None
    expect U.apply(S.Flat, U.Direct, C.Right, modifier(U.Direct, "right", S.Symbol("sg")), noun("pl")) == D.None
    expect U.apply(S.Flat, U.Direct, C.Right, modifier(U.Nested, "right", S.AnySort), noun("sg")) == D.None
```

The first failure arises at the check on `dir` and the second at the unification
at `arg`, while the third arises because the paths that the `Direct` layout
assumes are undefined at the root of a `Nested` functor. Since `apply` returns
`None` in all three cases, the test establishes only that each application
fails and not at which step. For mismatches between categories that have no
shared structure, see the [diagnostic examples](diagnostics.qvr.md).

## References

- Uszkoreit, H. (1986). Categorial unification grammars. *Coling 1986 Volume 1: The 11th International Conference on Computational Linguistics*, 187–194. [doi:10.3115/991365.991422](https://doi.org/10.3115/991365.991422)

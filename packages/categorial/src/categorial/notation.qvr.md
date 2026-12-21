---
title: "Two conventions for the backward slash"
description: "Declares a formula language with CCG and Lambek notations, which write the backward slash in opposite argument orders."
---

In *Kim likes Sandy*, *likes* takes *Sandy* to its right to form a verb phrase,
which in turn takes *Kim* to its left to form a sentence. Which of
$(S \backslash NP) / NP$ and $(NP \backslash S) / NP$ is the category of this
verb? Both are, under different conventions. In the convention that [Eisner
(1996, §2)](https://doi.org/10.3115/981863.981874) adopts for [combinatory
categorial
grammar](https://en.wikipedia.org/wiki/Combinatory_categorial_grammar) (CCG),
the verb is written $(S \backslash NP) / NP$, with the result of each slash on
its left. In the convention of [Lambek
(1958)](https://doi.org/10.1080/00029890.1958.11989160), it is written
$(NP \backslash S) / NP$, with the argument of the backward slash on its left.

The difference is confined to how the backward slash is read. This module
declares an [object
language](https://quivers.dev/reference/qvr/object-languages/) of formulas and
two [notations](https://quivers.dev/reference/qvr/notation/) for it. Whichever
notation is open, the [category](../categorial.qvr.md) obtained from a quoted
verb phrase has `S` as the result and `NP` as the argument of that slash.

## Formulas

A formula is a category as written, before its atoms and modes are interpreted.
`Formula` has one constructor for each connective of the [category
grammar](../categorial.qvr.md#categories), with a separate constructor for
each connective that bears a named mode. Atoms and mode names belong to the
data sort `Name`, and every other constructor builds a term of the object sort
`Cat`.

```qvr
import categorial as C

export syntax Formula
    sorts
        Cat : object
        Name : data
    constructors
        Named : Name -> Cat
        Over : Cat, Cat -> Cat
        Under : Cat, Cat -> Cat
        Pair : Cat, Cat -> Cat
        Both : Cat, Cat -> Cat
        Either : Cat, Cat -> Cat
        Unit : -> Cat
        Box : Name, Cat -> Cat
        Dia : Name, Cat -> Cat
        Forward : Name, Cat, Cat -> Cat
        Backward : Name, Cat, Cat -> Cat
        Product : Name, Cat, Cat -> Cat
```

## Atoms and connectives

The notation reads atomic categories and modes from strings, and so a lexicon
can introduce an atom or mode without changing the notation. Table 1 gives
the connectives that the two conventions share, from the tightest binding to
the loosest. Every binary connective associates to the left, and a slash in
either direction has the precedence of the forward slash.

| Written | Category | Binding |
|---|---|---|
| `□{i} X`, `◇{i} X` | $\Box_i X$, $\Diamond_i X$ | tightest |
| `X ⊗ Y`, `X ⊗{i} Y` | $X \bullet Y$, $X \bullet_i Y$ | |
| `X / Y`, `X /{i} Y` | $X / Y$, $X /_i Y$ | |
| `X ∧ Y` | $X \wedge Y$ | |
| `X ∨ Y` | $X \vee Y$ | loosest |

In particular, a product binds more tightly than a slash, and a slash more
tightly than either additive connective, so that `"S" / "NP" ⊗ "NP"` is
$S / (NP \bullet NP)$. The unit is written `𝟙`. A mode written on a connective
marks that occurrence only.

`Connectives` declares the forms of Table 1 and the precedence relations among
them. It contains no backward slash, and so a client opens it together with
one of the two notations of the next section.

```qvr
export notation Connectives for Formula
    atom : n => Named(n)
    one : "𝟙" => Unit
    product : X " ⊗ " Y [assoc=left] => Pair(X, Y)
    tensor : X " ⊗" "{" i "} " Y [assoc=left] => Product(i, X, Y)
    meet : X " ∧ " Y [assoc=left] => Both(X, Y)
    join : X " ∨ " Y [assoc=left] => Either(X, Y)
    box : "□" "{" i "} " X => Box(i, X)
    diamond : "◇" "{" i "} " X => Dia(i, X)
    box = diamond
    box > product
    product = tensor
    over : X " / " Y [assoc=left] => Over(X, Y)
    fwd : X " /" "{" i "} " Y [assoc=left] => Forward(i, X, Y)
    over = fwd
    product > over
    over > meet
    meet > join
```

## Writing a slash

Open `Connectives` along with either `CCG` or `Lambek`. Both interpret `X / Y`
as the category of an expression that takes a `Y` to its right to yield an `X`.
To require the `Y` on the left, write `X \ Y` with `CCG` and `Y \ X` with
`Lambek`. Enclose the name of a mode in braces immediately after the slash.

The two notations assign the same written form to different formulas.
Writing $r_{\mathrm{C}}$ and $r_{\mathrm{L}}$ for the readings under `CCG` and
`Lambek`, respectively,

$$
r_{\mathrm{C}}(\alpha \backslash \beta) = \mathrm{Under}(r_{\mathrm{C}}(\alpha), r_{\mathrm{C}}(\beta))
\qquad
r_{\mathrm{L}}(\alpha \backslash \beta) = \mathrm{Under}(r_{\mathrm{L}}(\beta), r_{\mathrm{L}}(\alpha)), \tag{1}
$$

and the two readings agree on every other connective. A formula written
without a backward slash thus denotes the same category under both. In each
notation, the backward slash has the precedence of the forward slash and
associates to the left as written.

```qvr
export notation CCG for Formula
    under : X " \\ " Y [assoc=left] => Under(X, Y)
    bwd : X " \\" "{" i "} " Y [assoc=left] => Backward(i, X, Y)
    Connectives.over = under
    under = bwd

export notation Lambek for Formula
    under : Y " \\ " X [assoc=left] => Under(X, Y)
    bwd : Y " \\" "{" i "} " X [assoc=left] => Backward(i, X, Y)
    Connectives.over = under
    under = bwd
```

## From a quotation to a category

`category` maps a formula to a value of
[`Category`](../categorial.qvr.md#categories) connective by connective. A
plain slash or product becomes the corresponding plain constructor, and a
connective written with a mode $i$ becomes the constructor that bears the mode
`Restricted(i)`. The unary operators are always written with a mode. The
function is total and pure, and it never returns a marked constructor with the
mode `Plain`.

A grammar might allow exactly the same combinations for a slash bearing a
particular mode as for a plain slash. Since changing the rules of that grammar
could distinguish the two, `category` retains the mode. The examples check
particular formulas under both the [CCG
convention](examples/notation.qvr.md) and the [Lambek
convention](examples/lambek.qvr.md).

```qvr
export define category(t : Formula.Cat) : C.Category !{} =
    case t
        Named(n) =>
            return C.Atom(n)
        Unit =>
            return C.One
        Over(x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Over(a, b)
        Under(x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Under(a, b)
        Pair(x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Times(a, b)
        Both(x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Meet(a, b)
        Either(x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Join(a, b)
        Box(i, x) =>
            let a <- category(x)
            return C.Boxed(C.Restricted(i), a)
        Dia(i, x) =>
            let a <- category(x)
            return C.Diamond(C.Restricted(i), a)
        Forward(i, x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Forward(C.Restricted(i), a, b)
        Backward(i, x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Backward(C.Restricted(i), a, b)
        Product(i, x, y) =>
            let a <- category(x)
            let b <- category(y)
            return C.Tensor(C.Restricted(i), a, b)
```

The categories that `category` returns can be decomposed with the
[structural measures](structure.qvr.md) and compared by
[unification](../categorial.qvr.md#unification) regardless of the convention in
which they were written.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154–170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)

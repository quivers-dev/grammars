---
title: "Two conventions for the backward slash"
description: "Declares CCG and Lambek notations for categories, which write the backward slash in opposite argument orders."
---

In *Kim likes Sandy*, *likes* takes *Sandy* to its right to form a verb phrase,
which in turn takes *Kim* to its left to form a sentence. Two conventions for
writing the category of this verb are in use, and they differ in the order of
the two sides of the backward slash. In the convention that [Eisner
(1996, §2)](https://doi.org/10.3115/981863.981874) adopts for [combinatory
categorial
grammar](https://en.wikipedia.org/wiki/Combinatory_categorial_grammar) (CCG),
the verb is written $(S \backslash NP) / NP$, with the result of each slash on
its left. In the convention of [Lambek
(1958)](https://doi.org/10.1080/00029890.1958.11989160), it is written
$(NP \backslash S) / NP$, with the argument of the backward slash on its left.

The difference is confined to how the backward slash is read. This module
declares two [notations](https://quivers.dev/reference/qvr/notation/) for the
[object language](https://quivers.dev/reference/qvr/object-languages/) of
[categories](category.qvr.md#categories). Whichever notation is open, a quoted
verb phrase is a category with `S` as the result and `NP` as the argument of
that slash.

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
import categorial.category as K

export notation Connectives for K.Categories
    atom : n => K.Atom(n)
    one : "𝟙" => K.One
    product : X " ⊗ " Y [assoc=left] => K.Tensor(K.Plain, X, Y)
    tensor : X " ⊗" "{" i "} " Y [assoc=left] => K.Tensor(K.Restricted(i), X, Y)
    meet : X " ∧ " Y [assoc=left] => K.Meet(X, Y)
    join : X " ∨ " Y [assoc=left] => K.Join(X, Y)
    box : "□" "{" i "} " X => K.Boxed(K.Restricted(i), X)
    diamond : "◇" "{" i "} " X => K.Diamond(K.Restricted(i), X)
    box = diamond
    box > product
    product = tensor
    over : X " / " Y [assoc=left] => K.Forward(K.Plain, X, Y)
    fwd : X " /" "{" i "} " Y [assoc=left] => K.Forward(K.Restricted(i), X, Y)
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
r_{\mathrm{C}}(\alpha \backslash \beta) = \mathrm{Backward}(\mathrm{Plain}, r_{\mathrm{C}}(\alpha), r_{\mathrm{C}}(\beta))
\qquad
r_{\mathrm{L}}(\alpha \backslash \beta) = \mathrm{Backward}(\mathrm{Plain}, r_{\mathrm{L}}(\beta), r_{\mathrm{L}}(\alpha)), \tag{1}
$$

and the two readings agree on every other connective. A formula written
without a backward slash thus denotes the same category under both. In each
notation, the backward slash has the precedence of the forward slash and
associates to the left as written.

```qvr
export notation CCG for K.Categories
    under : X " \\ " Y [assoc=left] => K.Backward(K.Plain, X, Y)
    bwd : X " \\" "{" i "} " Y [assoc=left] => K.Backward(K.Restricted(i), X, Y)
    Connectives.over = under
    under = bwd

export notation Lambek for K.Categories
    under : Y " \\ " X [assoc=left] => K.Backward(K.Plain, X, Y)
    bwd : Y " \\" "{" i "} " X [assoc=left] => K.Backward(K.Restricted(i), X, Y)
    Connectives.over = under
    under = bwd
```

## Quotations are categories

A quotation in these notations is a term of the syntax `Categories`, and so a
quoted formula is a [`Category`](category.qvr.md#categories) with no further
interpretation. A plain slash or product is the constructor at the mode
`Plain`, and a connective written with a mode $i$ is the constructor at the
mode `Restricted(i)`. The unary operators are always written with a mode.

A grammar might allow exactly the same combinations for a slash bearing a
particular mode as for a plain slash. Since changing the rules of that grammar
could distinguish the two, a quotation retains the mode. The examples check
particular formulas under both the [CCG
convention](examples/notation.qvr.md) and the [Lambek
convention](examples/lambek.qvr.md). A quoted category can be decomposed with
the [structural measures](structure.qvr.md) and compared by
[unification](compatibility.qvr.md#unification) regardless of the convention in
which it was written.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154–170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)

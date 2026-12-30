---
title: "Deduction signatures for categorial grammars"
description: "Quotes chart items as categories and declares deduction signatures for application, harmonic composition, products, and modalities."
---

A grammar derives an expression of one category from expressions of other categories by rules, and grammars that share their categories may differ in the rules they admit. This module relates categories to chart items and declares deduction signatures for application, harmonic composition, products and modalities, which a grammar extends with its atomic categories and lexical entries. [`categorial`](../categorial.qvr.md) exports it.

## Quoting a chart item

A deduction derives chart items of the form `span(I, J, X)`, written
$[i, j] : X$ here: the expression between positions $i$ and $j$ has category
$X$. The `X` of a chart item is a term of the deduction's signature and not a
value of `Category`, and so a computation that compares the categories of
several items, such as the noun phrases that occupy different intervals of one
chart, must first quote each item as the corresponding value. This quotation,
written $q$, is defined by (4). It depends on how the atoms and connectives in
`X` are interpreted but is independent of the interval that the item occupies.

A chart item could instead hold a term of [`Categories`](category.qvr.md#categories)
in its category slot, and a deduction whose items are given as facts accepts
one there. A lexical deduction does not: a lexical category is built from the
deduction's atoms and holds no data, so an entry cannot write `Atom("NP")`, and
a rule schema over directions, such as the harmonic composition below, writes
the slash of its spine as the index value `Fwd` or `Bwd`, which names no
constructor of `Categories`. The chart thus keeps atoms of its own for the
connectives, and the quotation relates them to the categories.

$$
q([i, j] : X) = q(X), \qquad
q(\mathrm{Fwd}(X, Y)) = q(X) / q(Y), \qquad
q(\mathrm{Bwd}(X, Y)) = q(X) \backslash q(Y), \qquad
q(\mathrm{S}) = \mathrm{S} \tag{4}
$$

Each clause is a [morphism
clause](https://quivers.dev/reference/qvr/meta-and-deriving/) built with the
quotation operations of
[`grammar`](../../../grammar/src/grammar.qvr.md).
A grammar adds one clause for each atomic category it declares: `atom` builds
the clause for one constructor and its label, and `atoms` builds the clauses
for every label of one owning signature.

```qvr
import grammar as G
import categorial.category as K
open K

export meta define atom(constructor : String, label : String) : MorphClause !{} =
    G.quote_atom("K.Atom", constructor, label)

export meta define atoms(owner : String, labels : Seq[String]) : Seq[MorphClause] !{} =
    G.quote_atoms("K.Atom", owner, labels)

#! Quote `S` as an atom, `Fwd` and `Bwd` as slashes, and a span as its category.
meta define categorial_quote : Morph !{} =
    let s <- atom("G.Chart.S", "S")
    let fwd = MorphClause("Categorial.Fwd", ValueCall("K.Forward", SeqCons(ValueCall("K.Plain", SeqNil), SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil)))))
    let bwd = MorphClause("Categorial.Bwd", ValueCall("K.Backward", SeqCons(ValueCall("K.Plain", SeqNil), SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil)))))
    let span = MorphClause("G.Chart.span", ValueVar("arg2"))
    return Morph(SeqCons(s, SeqCons(fwd, SeqCons(bwd, SeqCons(span, SeqNil)))))
```

## Building a deduction

A rule refers to a particular slash by writing `Fwd` or `Bwd` in its pattern.
A rule that generalizes across the two directions instead lets an index range
over `Dir`. `Categorial` adds the two slash constructors to the chart signature
of `grammar`, and `Reified` further derives the quotation in (4), so that a
deduction extending `Reified` inherits the four clauses above and adds one
clause for each atom it introduces. Since `Categorial` declares each slash as
a constructor with both of its argument sorts, these clauses apply even in a
grammar whose lexicon and rules use only marked slashes.

```qvr
#! A functor headed by `Fwd` takes its argument on the right and one headed by
#! `Bwd` takes its argument on the left.
export index Dir = Fwd | Bwd

#! Add the two slash constructors to the chart signature.
export deduction signature Categorial
    extends G.Chart
    constructor Fwd : Item, Item -> Item
    constructor Bwd : Item, Item -> Item

#! Quote chart items as values of `Category`.
export deduction signature Reified deriving (Quote[Category via categorial_quote])
    extends Categorial
```

## Selecting the directions of application

In *the dog*, the determiner precedes its argument. In *Kim sleeps*, the verb
follows its argument. The two rules of application in (5) cover these cases.
Both require the two expressions to be adjacent, as indicated by the shared
endpoint $k$.

$$
\frac{[i, k] : X / Y \qquad [k, j] : Y}{[i, j] : X}
\qquad\qquad
\frac{[i, k] : Y \qquad [k, j] : X \backslash Y}{[i, j] : X} \tag{5}
$$

Application is the form that [modus
ponens](https://en.wikipedia.org/wiki/Modus_ponens) takes when implication is
sensitive to order. Both rules follow from (2): instantiating $A \le C / B$ as
$X / Y \le X / Y$ gives $(X / Y) \bullet Y \le X$, and instantiating
$B \le C \backslash A$ as $X \backslash Y \le X \backslash Y$ gives
$Y \bullet (X \backslash Y) \le X$. A grammar with only these two rules is a
basic categorial grammar of the kind that [Bar-Hillel
(1953)](https://doi.org/10.2307/410452) describes.

Each rule has a signature of its own, and `Application` extends both. A grammar
thus selects a direction by choosing which signature its deduction extends, and
the [application example](examples/application.qvr.md) varies this
choice over one lexicon.

```qvr
export deduction signature ForwardApplication
    extends Categorial
    rule forward_application : span(I, K, Fwd(X, Y)), span(K, J, Y) |- span(I, J, X)

export deduction signature BackwardApplication
    extends Categorial
    rule backward_application : span(I, K, Y), span(K, J, Bwd(X, Y)) |- span(I, J, X)

export deduction signature Application
    extends ForwardApplication, BackwardApplication
```

## Composition

An expression of category $X / Y$ combines with one of category $Y / Z$ to
yield an expression of category $X / Z$. More generally, the second expression
might require $n$ arguments to yield a $Y$ ([Eisner, 1996, §2,
(4)](https://doi.org/10.3115/981863.981874)). Eisner's rule lets each of those
arguments occur on either side. In forward harmonic composition, each must
occur on the right, and in backward harmonic composition, each must occur on
the left. The two rules are given in (6).

$$
\frac{[i, k] : X / Y \qquad [k, j] : (\cdots(Y / Z_1) \cdots) / Z_n}{[i, j] : (\cdots(X / Z_1) \cdots) / Z_n}
\qquad
\frac{[i, k] : (\cdots(Y \backslash Z_1) \cdots) \backslash Z_n \qquad [k, j] : X \backslash Y}{[i, j] : (\cdots(X \backslash Z_1) \cdots) \backslash Z_n} \tag{6}
$$

The number $n$ is the *degree* of the composition, and (6) at $n = 0$ is (5).
Because every slash in (6) has the direction of the principal functor, both
rules preserve the order of the expressions involved, and each follows from (2)
given that the product is associative. The preservation of order distinguishes
harmonic composition from the crossed composition rules that
[`ccg`](../../../ccg/README.md) adds.

`HarmonicComposition` extends `Application` and states each rule once, with
the degree and the direction of the secondary functor's slashes as indices. It
then selects the instances of (6): degrees one through three, with every slash
in the direction of the principal functor. The calculus imposes no bound on the
degree. Three is a choice of this package, which a grammar can lower when it
extends the signature.

```qvr
#! To admit harmonic composition only up to degree `k`, write `extends
#! HarmonicComposition[n <= k]`.
export deduction signature HarmonicComposition
    extends Application
    rule forward_harmonic[n : Nat, e : Dir] : span(I, K, Fwd(X, Y)), span(K, J, Y |e Z ... n) |- span(I, J, X |e Z ... n)
    rule backward_harmonic[n : Nat, e : Dir] : span(I, K, Y |e Z ... n), span(K, J, Bwd(X, Y)) |- span(I, J, X |e Z ... n)
    rules forward_harmonic[n <= 3, e in {Fwd}] where n > 0, backward_harmonic[n <= 3, e in {Bwd}] where n > 0
```

## Currying a product

A functor that takes $A \bullet B$ on its right encounters $A$ first. If it
takes the same product on its left, $B$ is adjacent to the functor, and the
result of combining with $B$ must still take $A$ to its left. This difference
accounts for the order of the arguments in the two
[currying](https://en.wikipedia.org/wiki/Currying) rules, which appear in (7)
after the rule that forms a product from adjacent constituents.

$$
\frac{[i, k] : A \qquad [k, j] : B}{[i, j] : A \bullet B}
\qquad
\frac{[i, j] : X / (A \bullet B)}{[i, j] : (X / B) / A}
\qquad
\frac{[i, j] : X \backslash (A \bullet B)}{[i, j] : (X \backslash A) \backslash B} \tag{7}
$$

The forward rule is sound with respect to (2), since
$X / (A \bullet B) \le (X / B) / A$ holds just in case
$((X / (A \bullet B)) \bullet A) \bullet B \le X$, which follows from
application once the product is reassociated. The backward rule is the mirror
image.

`Product` adds the constructor `Tns` and the three rules of (7) to
`Categorial`. Since quotation must interpret `Tns`, a deduction that both
extends `Product` and quotes its chart items includes `product_clause` among
its clauses.

```qvr
#! Form a product from adjacent constituents. In result-first notation the two
#! currying rules take `C/(A*B)` to `(C/B)/A` and `C\(A*B)` to `(C\A)\B`,
#! respectively.
export deduction signature Product
    extends Categorial
    atoms Tns
    rule product_introduction : span(I, K, A), span(K, J, B) |- span(I, J, Tns(A, B))
    rule curry_forward : span(I, J, Fwd(X, Tns(A, B))) |- span(I, J, Fwd(Fwd(X, B), A))
    rule curry_backward : span(I, J, Bwd(X, Tns(A, B))) |- span(I, J, Bwd(Bwd(X, A), B))

#! Quote `Tns(A, B)` as `Tensor(Plain, A, B)`.
export meta define product_clause : MorphClause !{} =
    return MorphClause("Product.Tns", ValueCall("K.Tensor", SeqCons(ValueCall("K.Plain", SeqNil), SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil)))))
```

## Modalities

Two grammars might distinguish the same modes but differ in which of those modes
admit composition. A deduction extending `Modalities` inherits the constructors
for marking categories: `ModeFwd` and `ModeBwd` for slashes that bear a mode,
and `Dia` and `Box` for the unary operators. In the systems that [Moortgat
(1997)](https://doi.org/10.1016/B978-044481714-3/50005-9) surveys, the unary
operators are themselves a residuated pair, with $\Diamond_m A \le B$ just in
case $A \le \Box_m B$. But this signature states no rules, and so the rules of
the extending deduction determine which combinations each marking licenses.

```qvr
export deduction signature Modalities
    extends Categorial
    atoms Dia, Box, ModeFwd, ModeBwd
```

## Quoting a marked category

The two arguments of `Dia(m, x)` have different types when `m` is a mode and
`x` is a category. `SortedModalities` states this distinction in the chart: it
declares a sort `Mode`, and each of its four marked constructors takes a `Mode`
as its first argument. A grammar that extends it declares its modes as atoms
of sort `Mode`.

The signature `SortedReified` quotes an item as a `Category` and a mode as a
`K.Mode`. `modal_clauses` gives its clauses for the marked slashes and the
unary operators, which are independent of the inventory of modes, `modes`
builds one clause for each mode that a grammar declares, and `sorted_quote`
adds both to the four clauses of (4). The [application
example](examples/application.qvr.md#quoting-a-marked-slash) builds both maps
for a grammar with one mode.

```qvr
export deduction signature SortedModalities
    extends Categorial
    sorts
        Mode : object
    constructor ModeFwd : Mode, Item, Item -> Item
    constructor ModeBwd : Mode, Item, Item -> Item
    constructor Dia : Mode, Item -> Item
    constructor Box : Mode, Item -> Item

#! Map each declared mode to the corresponding restriction on a slash.
export meta define modes(owner : String, labels : Seq[String]) : Seq[MorphClause] !{} =
    G.quote_atoms("K.Restricted", owner, labels)

#! The first argument of each marked constructor is the image of a mode.
export meta define modal_clauses() : Seq[MorphClause] !{} =
    let unary = SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil))
    let binary = SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqCons(ValueVar("arg2"), SeqNil)))
    let fwd = MorphClause("SortedModalities.ModeFwd", ValueCall("K.Forward", binary))
    let bwd = MorphClause("SortedModalities.ModeBwd", ValueCall("K.Backward", binary))
    let dia = MorphClause("SortedModalities.Dia", ValueCall("K.Diamond", unary))
    let box = MorphClause("SortedModalities.Box", ValueCall("K.Boxed", unary))
    return SeqCons(fwd, SeqCons(bwd, SeqCons(dia, SeqCons(box, SeqNil))))

#! Interpret a signature with the indicated inventory of modes.
export meta define sorted_quote(restrictions : Seq[MorphClause]) : Morph !{} =
    let image <- categorial_quote()
    let Morph(base) = image
    let marked <- modal_clauses()
    let extra <- seq_append[MorphClause](marked, restrictions)
    let clauses <- seq_append[MorphClause](base, extra)
    return Morph(clauses)

meta define uninstantiated : Morph !{} =
    sorted_quote(SeqNil)

#! A grammar adds one clause for each mode it declares.
export deduction signature SortedReified deriving (Quote[Category, K.Mode via uninstantiated])
    extends SortedModalities
```

Two packages extend the categories and signatures above:
[`ccg`](../../../ccg/README.md) adds the
combinators of combinatory categorial grammar, and
[`tlg`](../../../tlg/README.md) adds the
logical and structural rules of type-logical grammar. Within this package,
[`categorial.notation`](notation.qvr.md) provides two conventions for
writing categories, [`categorial.structure`](structure.qvr.md)
measures their argument structure, and
[`categorial.unification`](unification.qvr.md) uses feature
structures to relate the argument and result of a functor, so that a modifier,
for instance, agrees in number with the noun it modifies.

## References

- Bar-Hillel, Y. (1953). A quasi-arithmetical notation for syntactic description. *Language*, 29(1), 47–58. [doi:10.2307/410452](https://doi.org/10.2307/410452)
- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Moortgat, M. (1997). Categorial type logics. In J. van Benthem & A. ter Meulen (Eds.), *Handbook of logic and language* (pp. 93–177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)

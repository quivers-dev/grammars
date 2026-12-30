---
title: "Meanings for a categorial grammar"
description: "Pairs each combinatory rule with its lambda-term combinator and applies the combinator to the terms of a rule's premises."
---

In a categorial grammar, a derivation fixes its own meaning. Each category corresponds to a semantic type and each combinatory rule to an operation on meanings of those types, and so the meaning of a constituent is the result of applying the operation for the rule that derived it to the meanings of its parts ([Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001)). A constituent of category $S/NP$, for instance, combines with an $NP$ to its right to form a sentence, and its interpretation applies to the interpretation of that noun phrase.

This module states the correspondence as operations that take the [lambda terms](https://quivers.dev/reference/qvr/object-languages/) of a rule's premises to the term of its conclusion. [Multiset-CCG](multiset.qvr.md) calls them when it replays one derivation, wherein the degree of a composition is an integer read from the proof. For the proofs that a chart finds, the [typed readings](readings.qvr.md) assign the same terms through a checked interpretation whose rule instances each fix a degree. A grammar can also record the meaning in the chart itself, as a fourth argument of each item, and this module re-exports the signatures for that analysis from `std.grammar.ccg.semantics`.

The first two sections describe the re-exported signatures and their quotation. The third gives the term for each combinator, the fourth defines the operations for composition, and the fifth those for substitution, D and type raising.

## Extending the chart

An item `span(I, J, X, M)` assigns the meaning `M` to the words from `I` up to `J` under the category `X`. The signature `Semantic` declares the two slashes and the constructor `App` for the application of one meaning to another, and `Application` derives the meaning `App(F, A)` when a functor with meaning `F` takes an argument with meaning `A` on either side. A grammar whose lexicon or rules abstract in a meaning extends `Binding` as well, which declares the binder `Lam`.

## Interpreting a quotation

The signature `Reified` derives the quotation of an item as a value of the family `Sign`, and `ReifiedBinding` does so for a grammar whose meanings contain abstractions. `meaning` reads the meaning of a quoted item as a lambda term, and `normal_meaning` also reduces that term to normal form. Each returns `None` for a sign that is not a meaning.

```qvr
export import std.grammar.ccg.semantics (Semantic, Binding, Application, Reified, ReifiedBinding, Sign, Atom, Over, Under, Spanned, Apply, Abstract, Variable, Bound, atom, atoms, meaning, normal_meaning)
```

## The combinators as lambda terms

Let $\tau$ map each atomic category to a base type and each functor to a function type, ignoring the direction of the slash:

$$\tau(X/Y) = \tau(X\backslash Y) = \tau(Y) \to \tau(X).$$

Under the [Curry-Howard correspondence](https://en.wikipedia.org/wiki/Curry%E2%80%93Howard_correspondence), a derivation of category $X$ is then a term of type $\tau(X)$ in the [simply typed lambda calculus](https://en.wikipedia.org/wiki/Simply_typed_lambda_calculus), and each rule contributes a closed term, its *combinator*. The table below gives the interpretation of each forward harmonic rule of the [chart](../ccg.qvr.md#categories-and-rules), with $f$ the meaning of the primary premise, $g$ that of the secondary premise and $a$ that of an argument.

| Rule | Premises | Conclusion |
| --- | --- | --- |
| Application | $X/Y : f \quad Y : a$ | $X : f\ a$ |
| Composition | $X/Y : f \quad Y/Z : g$ | $X/Z : \lambda z.\ f\ (g\ z)$ |
| Type raising | $X : a$ | $T/(T\backslash X) : \lambda p.\ p\ a$ |
| Substitution | $(X/Y)/Z : f \quad Y/Z : g$ | $X/Z : \lambda z.\ f\ z\ (g\ z)$ |
| D | $X/(Y/Z) : f \quad Y/W : g$ | $X/(W/Z) : \lambda h.\ f\ (\lambda z.\ g\ (h\ z))$ |

Composition, type raising, and substitution are the combinators that the CCG literature, following [combinatory logic](https://en.wikipedia.org/wiki/Combinatory_logic), writes as $\mathbf{B} = \lambda f g z.\ f\ (g\ z)$, $\mathbf{T} = \lambda a p.\ p\ a$, and $\mathbf{S} = \lambda f g z.\ f\ z\ (g\ z)$. Since $\tau$ ignores the directions of slashes, the backward and crossed variants of each rule have the term given for the forward harmonic one.

At degree $n$, composition abstracts over all the arguments that the secondary functor still lacks:

$$\mathbf{B}^n = \lambda f  g  z_n \ldots z_1.\ f\ (g\ z_n \cdots z_1),$$

where $z_n$ is the argument of the outermost transferred slash and thus the first that the result receives ([Eisner, 1996, §4, (11)](https://doi.org/10.3115/981863.981874), who numbers the arguments in the opposite order).

## Applying a rule directly to terms

For a composition of degree $n$ with primary term $f$ and secondary term $g$, `compose_term(n, f, g)` returns $\lambda z_n \ldots z_1.\ f\ (g\ z_n \cdots z_1)$, which at $n = 0$ is the application $f\ g$. It returns `None` exactly when $n$ is negative. The operation does not consult the types of $f$ and $g$, so the caller is responsible for the premises having categories that the rule relates.

Since $f$ and $g$ may contain free variables, both are shifted past the binders that the rule introduces. Without the shift, the innermost new binder would capture a free variable with index zero in $g$. The [derivation tests](examples/derivations.qvr.md#comparing-terms) place such a variable in a lexical term and check that it remains free.

In [Multiset-CCG](multiset.qvr.md#composing-across-a-clause-boundary), the argument that $g$ discharges can occur between two groups of unfilled arguments of $f$, either of which may be empty. Suppose $f$ still seeks $b$ arguments before the position that $g$ fills and $a$ arguments after it, and $g$ itself lacks $n$. To preserve the correspondence between argument positions and semantic roles, `compose_at(b, n, a, f, g)` inserts the application of $g$ at that position:

$$\lambda x_1 \ldots x_b\ z_1 \ldots z_n\ y_1 \ldots y_a.\ f\ x_1 \cdots x_b\ (g\ z_1 \cdots z_n)\ y_1 \cdots y_a.$$

Here the binders are written outermost first, so $z_1$ in this display is the variable that the display of $\mathbf{B}^n$ above calls $z_n$. `compose_at` returns `None` if any of $b$, $n$ and $a$ is negative, and `compose_term` is the case $b = a = 0$.

Two private functions implement these operations. The first, `arguments`, applies a term to $k$ consecutive bound variables, outermost first, and `abstract_n` wraps a term in $k$ binders. Both helpers fold over the indices from zero up to their count, and they are called only with counts that `compose_at` and `lift` have already checked to be nonnegative.

```qvr
import std.data as D
import std.syntax.lambda as L

#! Interpret B^n as λz1 … zn. f (g z1 … zn). At n = 0 this gives application.
#! Shifting both operands prevents capture of their free variables.
export define compose_term(n : Int, f : L.Lambda.Term, g : L.Lambda.Term) : D.Option[L.Lambda.Term] !{} =
    compose_at(0, n, 0, f, g)

#! Transfer the n arguments of the secondary functor at the position it fills
#! in the primary. In Multiset-CCG, unfilled roles may occur on either side
#! of this position.
export define compose_at(before : Int, n : Int, after : Int, f : L.Lambda.Term, g : L.Lambda.Term) : D.Option[L.Lambda.Term] !{} =
    if before < 0 || n < 0 || after < 0 then
        return D.None
    else
        let total = before + n + after
        let primary <- L.Lambda.Term.shift.Term(f, 0, total)
        let secondary <- L.Lambda.Term.shift.Term(g, 0, total)
        let prefix <- arguments(before, total, primary)
        let inserted <- arguments(n, n + after, secondary)
        let body <- arguments(after, after, L.App(prefix, inserted))
        let result <- abstract_n(total, body)
        return D.Some(result)

#! The term applied to the bound variables with indices remaining - 1 down to
#! remaining - k, outermost first.
define arguments(k : Int, remaining : Int, term : L.Lambda.Term) : L.Lambda.Term !{} =
    let indices <- D.range(remaining - k, remaining)
    let outermost <- D.reverse[Int](indices)
    D.fold_left[Int, L.Lambda.Term](apply_to, term, outermost)
where
    define apply_to(t : L.Lambda.Term, i : Int) : L.Lambda.Term !{} =
        return L.App(t, L.Lambda.Term.var(i))

#! The term beneath k binders.
define abstract_n(k : Int, term : L.Lambda.Term) : L.Lambda.Term !{} =
    let binders <- D.range(0, k)
    D.fold_left[Int, L.Lambda.Term](bind, term, binders)
where
    define bind(t : L.Lambda.Term, i : Int) : L.Lambda.Term !{} =
        return L.Lam(t)
```

## Sharing and embedding

In $\mathbf{S}$, both $f$ and $g$ apply to the same variable $z$, giving $\lambda z.\ f\ z\ (g\ z)$. In D, the argument of $f$ is a function formed by composing $g$ with a third function $h$, giving $\lambda h.\ f\ (\lambda z.\ g\ (h\ z))$. Suppose $g$ takes an argument of type $\tau(W)$ and $h$ maps $\tau(Z)$ to $\tau(W)$. For $z$ of type $\tau(Z)$, it follows that $g$ applies to $h\ z$. This is the parenthesization of the unary combinator $\lambda h\,x.\ f\ (h\ x)$ of [Hoyt and Baldridge (2008, §4.2, (36))](https://aclanthology.org/P08-1038/), which their derivation in (41) applies to the secondary functor.

`lifted_term(n, f, g)` generalizes D to an embedded functor with $n$ arguments, abstracting over each inside the argument of $f$:

$$\lambda h.\ f\ (\lambda z_n \ldots z_1.\ g\ (h\ z_n \cdots z_1)).$$

It returns `None` when $n < 1$, and `distribute_term` is the case $n = 1$. `raise_term(a)` gives $\lambda p.\ p\ a$ for type raising. `substitute_term`, `distribute_term` and `raise_term` are total, and each shifts the terms it receives past the binders it introduces, as `compose_at` does.

```qvr
#! The same variable occurs twice in the interpretation of S, λz. (f z) (g
#! z).
export define substitute_term(f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    let primary <- L.Lambda.Term.shift.Term(f, 0, 1)
    let secondary <- L.Lambda.Term.shift.Term(g, 0, 1)
    let z = L.Lambda.Term.var(0)
    return L.Lam(L.App(L.App(primary, z), L.App(secondary, z)))

#! In the interpretation of D, λh. f (λz. g (h z)), the argument of f is g ∘
#! h.
export define distribute_term(f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    lift(1, f, g)

#! Abstract over each of the n transferred arguments inside the argument of
#! f.
export define lifted_term(n : Int, f : L.Lambda.Term, g : L.Lambda.Term) : D.Option[L.Lambda.Term] !{} =
    if n < 1 then
        return D.None
    else
        let t <- lift(n, f, g)
        return D.Some(t)

define lift(n : Int, f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    let primary <- L.Lambda.Term.shift.Term(f, 0, 1)
    let secondary <- L.Lambda.Term.shift.Term(g, 0, n + 1)
    let hz <- arguments(n, n, L.Lambda.Term.var(n))
    let inner <- abstract_n(n, L.App(secondary, hz))
    return L.Lam(L.App(primary, inner))

export define raise_term(x : L.Lambda.Term) : L.Lambda.Term !{} =
    let argument <- L.Lambda.Term.shift.Term(x, 0, 1)
    return L.Lam(L.App(L.Lambda.Term.var(0), argument))
```

The [derivation tests](examples/derivations.qvr.md#comparing-terms) call `compose_term`, `substitute_term`, `distribute_term` and `raise_term` on terms with free variables, check that `compose_term` and `lifted_term` return `None` below their least degree, and check the terms that an [interpretation of the chart](examples/derivations.qvr.md#reading-each-accepted-proof) assigns to the accepted proofs. A [property of the typed readings](readings.qvr.md#term-builders) checks that the term builders of that module return the same terms as `compose_term`, `lifted_term`, `substitute_term` and `raise_term`. The [dependency analysis](dependencies.qvr.md) reads the relations among the words of a derivation off the normal forms of these terms. The [category operations](rules.qvr.md) give the category that each rule derives.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
- Steedman, M. (2000). *The syntactic process*. MIT Press. [doi:10.7551/mitpress/6591.001.0001](https://doi.org/10.7551/mitpress/6591.001.0001)

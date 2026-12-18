---
title: "Meanings for a categorial grammar"
description: "Pairs each combinatory rule with its lambda-term combinator and applies the combinator to the terms of a rule's premises."
---

What does a derivation mean? In a categorial grammar the answer is fixed by
the derivation itself. Each category corresponds to a semantic type, each
combinatory rule to an operation on meanings of those types, and the meaning
of a constituent is obtained by applying the operation for the rule that
derived it to the meanings of its parts
([Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001)). A
constituent of category $S/NP$, for instance, combines with an $NP$ to its
right to form a sentence, and its interpretation applies to the
interpretation of the noun phrase.

This module states that correspondence as a set of operations that apply
the interpretation of a rule directly to
[lambda terms](https://quivers.dev/reference/qvr/object-languages/). The
[proof checker](proof.qvr.md) and [Multiset-CCG](multiset.qvr.md) use them
when they replay one derivation, in which the degree of a composition is a
number read from the proof. For every proof that a chart finds, the
[typed readings](readings.qvr.md) assign the same terms by a checked
interpretation of the proof, with the degree fixed by the rule instance.
Chart signatures whose items carry a meaning beside the category, together
with the quotation of those items as signs, are part of the Quivers
standard library as `std.grammar.ccg.semantics`. We begin with the terms
for the combinators and then give the operations that build them, first for
composition and then for substitution, D and type raising.

## The combinators as lambda terms

Let $\tau$ map each atomic category to a base type and each functor to a
function type, ignoring the direction of the slash:

$$\tau(X/Y) = \tau(X\backslash Y) = \tau(Y) \to \tau(X).$$

Under the
[Curry-Howard correspondence](https://en.wikipedia.org/wiki/Curry%E2%80%93Howard_correspondence),
a derivation of category $X$ is then a term of type $\tau(X)$ in the
[simply typed lambda calculus](https://en.wikipedia.org/wiki/Simply_typed_lambda_calculus),
and each rule contributes a closed term, its *combinator*. Writing $f$ for
the meaning of the primary premise and $g$ for that of the secondary, the
rules of the [chart](../ccg.qvr.md#categories-and-rules) have the following
interpretations.

| Rule | Premises | Conclusion |
| --- | --- | --- |
| Application | $X/Y : f \quad Y : a$ | $X : f\ a$ |
| Composition | $X/Y : f \quad Y/Z : g$ | $X/Z : \lambda z.\ f\ (g\ z)$ |
| Type raising | $X : a$ | $T/(T\backslash X) : \lambda p.\ p\ a$ |
| Substitution | $(X/Y)/Z : f \quad Y/Z : g$ | $X/Z : \lambda z.\ f\ z\ (g\ z)$ |
| D | $X/(Y/Z) : f \quad Y/W : g$ | $X/(W/Z) : \lambda h.\ f\ (\lambda z.\ g\ (h\ z))$ |

Composition, type raising, and substitution are the combinators that the
CCG literature, following
[combinatory logic](https://en.wikipedia.org/wiki/Combinatory_logic), writes
as $\mathbf{B} = \lambda f g z.\ f\ (g\ z)$,
$\mathbf{T} = \lambda a p.\ p\ a$, and
$\mathbf{S} = \lambda f g z.\ f\ z\ (g\ z)$. The interpretation of a rule
does not depend on the directions of its slashes, so the backward and
crossed variants of each rule share the term given for the forward harmonic
one. At degree $n$, composition abstracts over all the arguments that the
secondary functor still lacks:

$$\mathbf{B}^n = \lambda f  g  z_n \ldots z_1.\ f\ (g\ z_n \cdots z_1),$$

where $z_n$ is the argument of the outermost transferred slash and thus the
first that the result receives
([Eisner, 1996, §2, (4)](https://doi.org/10.3115/981863.981874)).

## Applying a rule directly to terms

The operations below build the term for a rule from the terms of its
premises. For a composition of degree $n$, `compose_term` returns
$\lambda z_n \ldots z_1.\ f\ (g\ z_n \cdots z_1)$, which at $n = 0$ is the
application $f\ g$.

Since $f$ and $g$ may contain free variables, each is shifted past the
binders that the rule introduces. Without the shift, a free variable with
index zero in $g$ would be captured by the innermost new binder. The
[derivation tests](examples/derivations.qvr.md#comparing-terms) place such a
variable in a lexical term to check that it remains free.

In [Multiset-CCG](multiset.qvr.md#composing-across-a-clause-boundary), the
argument that $g$ discharges can occur between two groups of unfilled
arguments of $f$, either of which may be empty. Suppose $f$ still seeks $b$
arguments before the position that $g$ fills and $a$ arguments after it, and
$g$ itself lacks $n$. To preserve the correspondence between argument
positions and semantic roles, `compose_at` inserts the application of $g$ at
that position:

$$\lambda x_1 \ldots x_b\ z_1 \ldots z_n\ y_1 \ldots y_a.\ f\ x_1 \cdots x_b\ (g\ z_1 \cdots z_n)\ y_1 \cdots y_a.$$

`compose_term` is the case $b = a = 0$.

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
        let primary <- L.Lambda.Term.shift(f, 0, total)
        let secondary <- L.Lambda.Term.shift(g, 0, total)
        let prefix <- arguments(before, total, primary)
        let inserted <- arguments(n, n + after, secondary)
        let body <- arguments(after, after, L.App(prefix, inserted))
        let result <- abstract_n(total, body)
        return D.Some(result)

define arguments(k : Int, remaining : Int, term : L.Lambda.Term) : L.Lambda.Term !{} =
    if k == 0 then
        return term
    else
        arguments(k - 1, remaining - 1, L.App(term, L.Lambda.Term.var(remaining - 1)))

define abstract_n(k : Int, term : L.Lambda.Term) : L.Lambda.Term !{} =
    if k == 0 then
        return term
    else
        let wrapped <- abstract_n(k - 1, L.Lam(term))
        return wrapped
```

## Sharing and embedding

In $\mathbf{S}$, both $f$ and $g$ apply to the same variable $z$, giving
$\lambda z.\ f\ z\ (g\ z)$. In D, the argument of $f$ is a function formed
by composing $g$ with a third function $h$, giving
$\lambda h.\ f\ (\lambda z.\ g\ (h\ z))$. Suppose $g$ takes an argument of
type $\tau(W)$ and $h$ maps $\tau(Z)$ to $\tau(W)$. For $z$ of type
$\tau(Z)$, it follows that $g$ applies to $h\ z$, which is the
parenthesization of [Hoyt and Baldridge (2008, (1)–(2))](https://aclanthology.org/P08-1038/)
implicit in their derivation in (41).

`lifted_term` generalizes D to an embedded functor with $n$ arguments,
abstracting over each inside the argument of $f$:

$$\lambda h.\ f\ (\lambda z_n \ldots z_1.\ g\ (h\ z_n \cdots z_1)).$$

It requires $n \ge 1$. `raise_term` gives $\lambda p.\ p\ a$ for type
raising.

```qvr
#! The same variable occurs twice in the interpretation of S, λz. (f z) (g
#! z).
export define substitute_term(f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    let primary <- L.Lambda.Term.shift(f, 0, 1)
    let secondary <- L.Lambda.Term.shift(g, 0, 1)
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
    let primary <- L.Lambda.Term.shift(f, 0, 1)
    let secondary <- L.Lambda.Term.shift(g, 0, n + 1)
    let hz <- arguments(n, n, L.Lambda.Term.var(n))
    let inner <- abstract_n(n, L.App(secondary, hz))
    return L.Lam(L.App(primary, inner))

export define raise_term(x : L.Lambda.Term) : L.Lambda.Term !{} =
    let argument <- L.Lambda.Term.shift(x, 0, 1)
    return L.Lam(L.App(L.Lambda.Term.var(0), argument))
```

The terms defined here are the ones the [proof checker](licensing.qvr.md#the-four-conditions)
assigns at each step of a derivation, and the
[dependency analysis](dependencies.qvr.md) reads the relations among the
words of a derivation off their normal forms. For the category that each
rule derives, see the [category operations](rules.qvr.md).

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
- Steedman, M. (2000). *The syntactic process*. MIT Press. [doi:10.7551/mitpress/6591.001.0001](https://doi.org/10.7551/mitpress/6591.001.0001)

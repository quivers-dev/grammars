---
title: "Pairing a category with a meaning"
description: "Defines signs pairing a category with a lambda term, compares meanings by normal form, and declares lambda abstraction a binder."
---

Two derivations of an expression may assign it the same syntactic category and
distinct interpretations. In *everyone saw someone*, for instance, both
derivations yield a sentence, but they differ in the relative scope of the two
quantifiers. To keep track of both dimensions, a grammar derives *signs*,
which pair a category with a meaning.

This module defines the type of signs, with meanings drawn from the [lambda
terms](https://quivers.dev/reference/stdlib/syntax/lambda.qvr/) of the
Quivers standard library, the comparison of meanings by normal form, and a
signature that declares lambda abstraction as a binder.

## Signs

Let $C$ be a type of categories and $\Lambda$ the set of [lambda
terms](https://en.wikipedia.org/wiki/Lambda_calculus) of `std.syntax.lambda`,
which extends abstraction and application with constants, pairs and their
projections, and the unit and bind of a monad. A sign is a pair

$$
\langle c, m \rangle \in C \times \Lambda
$$

with the total projections `category` and `meaning`. Since `Sign` is
parameterized by $C$, grammars that differ in how they represent syntactic
categories can use the same representation of meanings. A sign records no
relation between its two components: nothing in this module requires the
term to have the semantic type that a grammar associates with the category.
The [chart signature](../grammar.qvr.md) provides the spans that those
grammars can associate with their signs.

```qvr
import std.syntax.lambda as L

export family Sign[C : Type] : Type
    constructor Paired : C * L.Lambda.Term -> Sign[C]

export define category[C : Type](s : Sign[C]) : C !{} =
    let Paired(c, _) = s
    return c

export define meaning[C : Type](s : Sign[C]) : L.Lambda.Term !{} =
    let Paired(_, term) = s
    return term
```

## Comparing meanings

Two terms that differ in how many reduction steps have already been carried
out may nonetheless denote the same meaning. The term $(\lambda x.\
\mathit{bark}(x))\ \mathit{dog}$ and the term $\mathit{bark}(\mathit{dog})$,
for instance, are distinct as syntactic objects, and the first reduces to the
second in one step of beta reduction.

$$
(\lambda x.\ M)\ N \to_\beta M[x := N]
$$

A term is in [normal form](https://en.wikipedia.org/wiki/Beta_normal_form)
when no reduction applies to it, and by the [Church–Rosser
theorem](https://en.wikipedia.org/wiki/Church%E2%80%93Rosser_theorem) a term
has at most one normal form under beta reduction. Writing $m{\downarrow}$ for
the normal form of $m$, the meanings of two signs can thus be compared by
comparing $m_1{\downarrow}$ and $m_2{\downarrow}$. Because the standard
library represents bound variables by [de Bruijn
indices](https://en.wikipedia.org/wiki/De_Bruijn_index), two terms that differ
only in the names of their bound variables are already identical.

`normal_meaning` returns $m{\downarrow}$ as computed by the library's
`Lambda.Term.normalize`. That operation orients more than the beta rule. It
also reduces a projection of a pair and applies the three monad laws, and it
rewrites innermost redexes first. The uniqueness claim above is the
Church–Rosser theorem for beta reduction alone, and this package neither
proves nor tests confluence of the larger system.

The terms carry no typing discipline of their own, and so not every term has
a normal form: $(\lambda x.\ x\ x)\ (\lambda x.\ x\ x)$ reduces only to
itself. The innermost strategy can also fail to terminate on a term that has
a normal form, as when a diverging argument is passed to a function that
discards it. A grammar must thus ensure that reduction terminates for the
terms to which it applies `normal_meaning`, which it can do, for instance, by
assigning its lexical entries terms that are typable in a simply typed
discipline. `meaning` returns the term as stored and always terminates.

```qvr
export define normal_meaning[C : Type](s : Sign[C]) : L.Lambda.Term !{} =
    let term <- meaning[C](s)
    let normal <- L.Lambda.Term.normalize(term)
    return normal
```

```qvr
define dog() : L.Lambda.Term !{} =
    return L.Const("dog", L.Base("e"))

define redex() : L.Lambda.Term !{} =
    return L.App(L.Lam(L.Lambda.Term.var(0)), L.Const("dog", L.Base("e")))

define predication() : L.Lambda.Term !{} =
    return L.App(L.Lam(L.App(L.Const("bark", L.Arrow(L.Base("e"), L.Base("t"))), L.Lambda.Term.var(0))), L.Const("dog", L.Base("e")))

define reduced_predication() : L.Lambda.Term !{} =
    return L.App(L.Const("bark", L.Arrow(L.Base("e"), L.Base("t"))), L.Const("dog", L.Base("e")))

define reads_category() : Bool !{} =
    let word <- dog()
    let c <- category[String](Paired("NP", word))
    return c == "NP"

define keeps_meaning() : Bool !{} =
    let term <- redex()
    let m <- meaning[String](Paired("NP", term))
    L.Lambda.Term.eq(m, term)

define normalizes_identity() : Bool !{} =
    let term <- redex()
    let word <- dog()
    let m <- normal_meaning[String](Paired("NP", term))
    L.Lambda.Term.eq(m, word)

define normalizes_predication() : Bool !{} =
    let term <- predication()
    let expected <- reduced_predication()
    let m <- normal_meaning[String](Paired("S", term))
    L.Lambda.Term.eq(m, expected)
```

```qvr example
expect reads_category()
expect keeps_meaning()
expect normalizes_identity()
expect normalizes_predication()
```

## Binding in a deduction

A rule that introduces a lambda abstraction binds a variable in the meaning of
its conclusion. A deduction can inherit the declaration of `Lam` as a binder
from the signature `Binding` regardless of how it represents syntactic
categories.

```qvr
export deduction signature Binding
    binders Lam
```

Signs say nothing about agreement or about where a constituent occurs in the
input. For the former, a grammar can take its categories $C$ to include
[feature bundles](features.qvr.md) or [feature
structures](structures.qvr.md), and for the latter it can pair signs with the
items of [the chart](../grammar.qvr.md) or of [the two-interval
chart](yield.qvr.md).

The type checker establishes the types of the three operations. This module
contains no tests, so the agreement of `normal_meaning` with the reduction
described above rests on the examples in the standard library's own module.

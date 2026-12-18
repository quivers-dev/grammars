---
title: "Typed readings of proofs"
description: "Assigns each proof that a chart finds a lambda term of the semantic type of its category, by a checked interpretation with one operation per rule instance."
---

A chart over the [combinatory rules](../ccg.qvr.md) finds proofs, and each
proof determines a meaning by the
[Curry-Howard reading of the rules](semantics.qvr.md#the-combinators-as-lambda-terms).
Computing that meaning is a separate question from finding the proof: the
same chart can be read for its count, its best weight, its meanings or its
dependencies. This module provides the second half as a *checked
interpretation*. A grammar declares an
[index map](https://quivers.dev/reference/qvr/deductions/) from its
categories to semantic types and an `interpret` declaration that names one
operation per rule instance and one meaning per lexical entry. The compiler
then checks, for every rule instance the grammar can use, that the operation
takes readings of the premises' types to a reading of the conclusion's type,
and `parse_proofs` returns the reading of each proof alongside it.

We first give the semantic types and the readings indexed by them, then the
term builders shared by the operations, and finally the operations for each
family of rules. The [examples](examples/readings.qvr.md) attach them to
grammars, and the [skeleton interpretation](skeletons.qvr.md) uses the same
builders to read dependencies off every proof.

## Semantic types and readings

The index map sends each category $X$ to its type $\tau(X)$, ignoring the
direction of a slash: $\tau(X/Y) = \tau(X\backslash Y) = \tau(Y) \to \tau(X)$.
`Ty` lists the atomic types a grammar may target and the two type formers.
Besides the arrow, `Raising(a, t)` is the image of a raising marker
`RaiseRight(X, T)` or `RaiseLeft(X, T)`, which is a meaning of type $a$
that may be raised over the target $t$. `Conjunction` is the image of the
coordinator category `Conj`, and `Mark` the image of a punctuation mark.

A `Reading(t)` is a term of the
[lambda calculus](https://quivers.dev/reference/qvr/object-languages/)
together with the semantic type $t$ it has. The type is an index of the
reading, so a rule operation that would combine readings of mismatched
types is rejected when the grammar is compiled, not when a sentence is
parsed. The term itself may contain typed constants, pairs, and the
monadic `Return` and `Bind`, all of which the operations below pass through
unchanged.

```qvr
import std.syntax.lambda as L

#! Semantic types: the images of categories under a grammar's index map.
export index Ty = Entity | Truth | Conjunction | Mark | Arrow(Ty, Ty) | Raising(Ty, Ty)

#! A lambda term of semantic type t.
export family Reading(t : Ty) : Type
    constructor Read[a : Ty] : L.Lambda.Term -> Reading(a)

#! The term of a reading.
export define term[a : Ty](r : Reading(a)) : L.Lambda.Term !{} =
    let Read(t) = r
    return t
```

## Term builders

Every operation shifts the terms of its premises past the binders it
introduces, so that a free variable in a lexical term, or a word variable in
a [skeleton](skeletons.qvr.md), is never captured. Each builder fixes the
number of binders. The degree of a composition is part of the name of a
rule instance, such as `forward_harmonic_2_Fwd`, and so an interpretation
names the builder for that degree directly. For composition of degree $n$
the builder gives
$\lambda z_n \ldots z_1.\ f\ (g\ z_n \cdots z_1)$
([Eisner, 1996, §2, (4)](https://doi.org/10.3115/981863.981874)). For D of
degree $n$ it gives
$\lambda h.\ f\ (\lambda z_n \ldots z_1.\ g\ (h\ z_n \cdots z_1))$, and for
the predictive rules
$\lambda h.\ f\ (\lambda z_n \ldots z_1.\ h\ (g\ z_n \cdots z_1))$.

```qvr
define up(t : L.Lambda.Term, k : Int) : L.Lambda.Term !{} =
    L.Lambda.Term.shift(t, 0, k)

define x(k : Int) : L.Lambda.Term !{} =
    return L.Lambda.Term.var(k)

#! The degrees one through three at which the signatures of the root module
#! instantiate composition, D and prediction.
export family Degree : Type
    constructor One : Degree
    constructor Two : Degree
    constructor Three : Degree

define width(k : Degree) : Int !{} =
    case k
        One =>
            return 1
        Two =>
            return 2
        Three =>
            return 3

#! g applied to the k innermost bound variables, outermost first.
define saturated(g : L.Lambda.Term, k : Degree) : L.Lambda.Term !{} =
    let v0 <- x(0)
    let v1 <- x(1)
    let v2 <- x(2)
    case k
        One =>
            return L.App(g, v0)
        Two =>
            return L.App(L.App(g, v1), v0)
        Three =>
            return L.App(L.App(L.App(g, v2), v1), v0)

define bound(body : L.Lambda.Term, k : Degree) : L.Lambda.Term !{} =
    case k
        One =>
            return L.Lam(body)
        Two =>
            return L.Lam(L.Lam(body))
        Three =>
            return L.Lam(L.Lam(L.Lam(body)))

#! λz_k … z_1. f (g z_k … z_1).
export define composed(k : Degree, f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    let n <- width(k)
    let p <- up(f, n)
    let s <- up(g, n)
    let inner <- saturated(s, k)
    bound(L.App(p, inner), k)

#! λh. f (λz_k … z_1. g (h z_k … z_1)).
export define lifted(k : Degree, f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    let n <- width(k)
    let p <- up(f, 1)
    let s <- up(g, n + 1)
    let h <- x(n)
    let inner <- saturated(h, k)
    let body <- bound(L.App(s, inner), k)
    return L.Lam(L.App(p, body))

#! λh. f (λz_k … z_1. h (g z_k … z_1)).
export define predicted(k : Degree, f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    let n <- width(k)
    let p <- up(f, 1)
    let s <- up(g, n + 1)
    let inner <- saturated(s, k)
    let h <- x(n)
    let body <- bound(L.App(h, inner), k)
    return L.Lam(L.App(p, body))

#! λz. f z (g z).
export define shared(f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    let p <- up(f, 1)
    let s <- up(g, 1)
    let z <- x(0)
    return L.Lam(L.App(L.App(p, z), L.App(s, z)))

#! λp. p a.
export define raised(a : L.Lambda.Term) : L.Lambda.Term !{} =
    let b <- up(a, 1)
    let p <- x(0)
    return L.Lam(L.App(p, b))

#! λh. f (λz. h z a), the reading of subject prediction.
export define subject_predicted(f : L.Lambda.Term, a : L.Lambda.Term) : L.Lambda.Term !{} =
    let p <- up(f, 1)
    let b <- up(a, 2)
    let h <- x(1)
    let z <- x(0)
    return L.Lam(L.App(p, L.Lam(L.App(L.App(h, z), b))))
```

The builders accept the degrees one through three that the signatures of
the root module instantiate, and `Degree` has exactly one constructor for
each. A grammar that instantiates a schema at a higher degree has no
operation of the right type for that instance, and the compiler rejects its
interpretation.

```qvr example
let f = L.Const("f", L.Unknown("f"))
let g = L.Const("g", L.Unknown("g"))
let a = L.Const("a", L.Unknown("a"))
let b = L.Const("b", L.Unknown("b"))
let two <- composed(Two, f, g)
expect L.Lambda.Term.normalize(L.App(L.App(two, a), b)) == L.App(f, L.App(L.App(g, a), b))
let r <- raised(a)
expect L.Lambda.Term.normalize(L.App(r, f)) == L.App(f, a)
let free <- composed(One, L.Lambda.Term.var(0), L.Lambda.Term.var(0))
expect free == L.Lam(L.App(L.Lambda.Term.var(1), L.App(L.Lambda.Term.var(1), L.Lambda.Term.var(0))))
```

The last example places the free variable with index zero in both operands
of a composition. Beneath the new binder it has index one, and so it remains
free.

## Application and composition

The operations take the readings of the premises in the order in which the
premises occur in the rule, that is, in surface order. The backward
operations thus receive the argument first. Crossed and mixed composition
have the same readings as harmonic composition of the same degree, since
the reading does not depend on the directions of the slashes.

```qvr
export define forward_apply[a : Ty, b : Ty](f : Reading(Arrow(a, b)), y : Reading(a)) : Reading(b) !{} =
    let Read(p) = f
    let Read(s) = y
    return Read(L.App(p, s))

export define backward_apply[a : Ty, b : Ty](y : Reading(a), f : Reading(Arrow(a, b))) : Reading(b) !{} =
    forward_apply[a, b](f, y)

export define forward_compose_1[a : Ty, b : Ty, c : Ty](f : Reading(Arrow(b, c)), g : Reading(Arrow(a, b))) : Reading(Arrow(a, c)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    let t <- composed(One, t_f, t_g)
    return Read(t)

export define backward_compose_1[a : Ty, b : Ty, c : Ty](g : Reading(Arrow(a, b)), f : Reading(Arrow(b, c))) : Reading(Arrow(a, c)) !{} =
    forward_compose_1[a, b, c](f, g)

export define forward_compose_2[a1 : Ty, a2 : Ty, b : Ty, c : Ty](f : Reading(Arrow(b, c)), g : Reading(Arrow(a2, Arrow(a1, b)))) : Reading(Arrow(a2, Arrow(a1, c))) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    let t <- composed(Two, t_f, t_g)
    return Read(t)

export define backward_compose_2[a1 : Ty, a2 : Ty, b : Ty, c : Ty](g : Reading(Arrow(a2, Arrow(a1, b))), f : Reading(Arrow(b, c))) : Reading(Arrow(a2, Arrow(a1, c))) !{} =
    forward_compose_2[a1, a2, b, c](f, g)

export define forward_compose_3[a1 : Ty, a2 : Ty, a3 : Ty, b : Ty, c : Ty](f : Reading(Arrow(b, c)), g : Reading(Arrow(a3, Arrow(a2, Arrow(a1, b))))) : Reading(Arrow(a3, Arrow(a2, Arrow(a1, c)))) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    let t <- composed(Three, t_f, t_g)
    return Read(t)

export define backward_compose_3[a1 : Ty, a2 : Ty, a3 : Ty, b : Ty, c : Ty](g : Reading(Arrow(a3, Arrow(a2, Arrow(a1, b)))), f : Reading(Arrow(b, c))) : Reading(Arrow(a3, Arrow(a2, Arrow(a1, c)))) !{} =
    forward_compose_3[a1, a2, a3, b, c](f, g)
```

## Substitution and D

Substitution passes the same argument $z$ to both premises. D passes its
argument $h$ through the secondary functor $g$, so that the argument of $f$
is $g \circ h$ in the sense of
[Hoyt and Baldridge (2008, (1)–(2))](https://aclanthology.org/P08-1038/).
The operations below cover D of degrees one through three, where the degree
counts the arguments of the embedded functor that the result keeps.

```qvr
export define forward_substitute[z : Ty, y : Ty, r : Ty](f : Reading(Arrow(z, Arrow(y, r))), g : Reading(Arrow(z, y))) : Reading(Arrow(z, r)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    let t <- shared(t_f, t_g)
    return Read(t)

export define backward_substitute[z : Ty, y : Ty, r : Ty](g : Reading(Arrow(z, y)), f : Reading(Arrow(z, Arrow(y, r)))) : Reading(Arrow(z, r)) !{} =
    forward_substitute[z, y, r](f, g)

export define forward_distribute_1[z : Ty, y : Ty, r : Ty, w : Ty](f : Reading(Arrow(Arrow(z, y), r)), g : Reading(Arrow(w, y))) : Reading(Arrow(Arrow(z, w), r)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    let t <- lifted(One, t_f, t_g)
    return Read(t)

export define backward_distribute_1[z : Ty, y : Ty, r : Ty, w : Ty](g : Reading(Arrow(w, y)), f : Reading(Arrow(Arrow(z, y), r))) : Reading(Arrow(Arrow(z, w), r)) !{} =
    forward_distribute_1[z, y, r, w](f, g)

export define forward_distribute_2[z1 : Ty, z2 : Ty, y : Ty, r : Ty, w : Ty](f : Reading(Arrow(Arrow(z2, Arrow(z1, y)), r)), g : Reading(Arrow(w, y))) : Reading(Arrow(Arrow(z2, Arrow(z1, w)), r)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    let t <- lifted(Two, t_f, t_g)
    return Read(t)

export define backward_distribute_2[z1 : Ty, z2 : Ty, y : Ty, r : Ty, w : Ty](g : Reading(Arrow(w, y)), f : Reading(Arrow(Arrow(z2, Arrow(z1, y)), r))) : Reading(Arrow(Arrow(z2, Arrow(z1, w)), r)) !{} =
    forward_distribute_2[z1, z2, y, r, w](f, g)

export define forward_distribute_3[z1 : Ty, z2 : Ty, z3 : Ty, y : Ty, r : Ty, w : Ty](f : Reading(Arrow(Arrow(z3, Arrow(z2, Arrow(z1, y))), r)), g : Reading(Arrow(w, y))) : Reading(Arrow(Arrow(z3, Arrow(z2, Arrow(z1, w))), r)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    let t <- lifted(Three, t_f, t_g)
    return Read(t)

export define backward_distribute_3[z1 : Ty, z2 : Ty, z3 : Ty, y : Ty, r : Ty, w : Ty](g : Reading(Arrow(w, y)), f : Reading(Arrow(Arrow(z3, Arrow(z2, Arrow(z1, y))), r))) : Reading(Arrow(Arrow(z3, Arrow(z2, Arrow(z1, w))), r)) !{} =
    forward_distribute_3[z1, z2, z3, y, r, w](f, g)
```

## Prediction

A [predictive rule](prediction.qvr.md) combines a functor seeking $Y\Gamma$
with one member of the pair that would compose to $Y\Gamma$, and it leaves
the functor seeking the other member $h$. The reading applies $f$ to the
composition of $h$ with the member $g$ already found. For Wittenburg's
subject rule, the member found is the subject $a$, and the verb phrase $h$
receives it after its own argument $z$.

```qvr
export define predict_1[z : Ty, w : Ty, y : Ty, r : Ty](f : Reading(Arrow(Arrow(z, y), r)), g : Reading(Arrow(z, w))) : Reading(Arrow(Arrow(w, y), r)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    let t <- predicted(One, t_f, t_g)
    return Read(t)

export define predict_1_left[z : Ty, w : Ty, y : Ty, r : Ty](g : Reading(Arrow(z, w)), f : Reading(Arrow(Arrow(z, y), r))) : Reading(Arrow(Arrow(w, y), r)) !{} =
    predict_1[z, w, y, r](f, g)

export define predict_2[z1 : Ty, z2 : Ty, w : Ty, y : Ty, r : Ty](f : Reading(Arrow(Arrow(z2, Arrow(z1, y)), r)), g : Reading(Arrow(z2, Arrow(z1, w)))) : Reading(Arrow(Arrow(w, y), r)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    let t <- predicted(Two, t_f, t_g)
    return Read(t)

export define predict_2_left[z1 : Ty, z2 : Ty, w : Ty, y : Ty, r : Ty](g : Reading(Arrow(z2, Arrow(z1, w))), f : Reading(Arrow(Arrow(z2, Arrow(z1, y)), r))) : Reading(Arrow(Arrow(w, y), r)) !{} =
    predict_2[z1, z2, w, y, r](f, g)

export define predict_3[z1 : Ty, z2 : Ty, z3 : Ty, w : Ty, y : Ty, r : Ty](f : Reading(Arrow(Arrow(z3, Arrow(z2, Arrow(z1, y))), r)), g : Reading(Arrow(z3, Arrow(z2, Arrow(z1, w))))) : Reading(Arrow(Arrow(w, y), r)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    let t <- predicted(Three, t_f, t_g)
    return Read(t)

export define predict_3_left[z1 : Ty, z2 : Ty, z3 : Ty, w : Ty, y : Ty, r : Ty](g : Reading(Arrow(z3, Arrow(z2, Arrow(z1, w)))), f : Reading(Arrow(Arrow(z3, Arrow(z2, Arrow(z1, y))), r))) : Reading(Arrow(Arrow(w, y), r)) !{} =
    predict_3[z1, z2, z3, w, y, r](f, g)

export define predict_subject[z : Ty, s : Ty, n : Ty, r : Ty](f : Reading(Arrow(Arrow(z, s), r)), a : Reading(n)) : Reading(Arrow(Arrow(z, Arrow(n, s)), r)) !{} =
    let Read(t_f) = f
    let Read(t_a) = a
    let t <- subject_predicted(t_f, t_a)
    return Read(t)
```

## Raising, coordination and punctuation

Raising gives $\lambda p.\ p\ a$ for a marker of type `Raising(a, t)`.
Ternary coordination applies the coordinator to the two conjuncts in
surface order, as the [proof checker](proof.qvr.md#consuming-the-lexical-assignment)
does. In the [binary analysis](raising.qvr.md#binary-coordination), the
image of `Pending(X)` is a function from $\tau(X)$ to itself, so that the
pending constituent $\lambda f.\ c\ f\ g$ applies to the left conjunct by
ordinary application. A punctuation mark keeps the reading of the
expression it attaches to.

```qvr
export define raise[a : Ty, t : Ty](m : Reading(Raising(a, t))) : Reading(Arrow(Arrow(a, t), t)) !{} =
    let Read(t_m) = m
    let r <- raised(t_m)
    return Read(r)

export define coordinate[a : Ty](f : Reading(a), c : Reading(Conjunction), g : Reading(a)) : Reading(a) !{} =
    let Read(p) = f
    let Read(op) = c
    let Read(s) = g
    return Read(L.App(L.App(op, p), s))

export define mark_conjunct[a : Ty](c : Reading(Conjunction), g : Reading(a)) : Reading(Arrow(a, a)) !{} =
    let Read(op) = c
    let Read(t_g) = g
    let s <- up(t_g, 1)
    let o <- up(op, 1)
    let f <- x(0)
    return Read(L.Lam(L.App(L.App(o, f), s)))

export define finish_conjunction[a : Ty](f : Reading(a), pending : Reading(Arrow(a, a))) : Reading(a) !{} =
    backward_apply[a, a](f, pending)

export define initial[a : Ty](mark : Reading(Mark), y : Reading(a)) : Reading(a) !{} =
    return y

export define final[a : Ty](y : Reading(a), mark : Reading(Mark)) : Reading(a) !{} =
    return y
```

Each operation is total on its typed inputs, and none of them inspects a
term. The only conditions on a step are thus the ones the chart has already
checked, and a proof that `parse_proofs` returns always has a reading.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)

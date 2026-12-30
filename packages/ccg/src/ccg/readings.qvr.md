---
title: "Typed readings of proofs"
description: "Assigns each proof that a chart finds a lambda term indexed by the semantic type of its category, through a checked interpretation with one operation per rule or rule schema."
---

A chart over the [combinatory rules](../ccg.qvr.md) finds proofs, and each proof determines a meaning by the [Curry-Howard reading of the rules](semantics.qvr.md#the-combinators-as-lambda-terms). Finding a proof and computing its meaning are separate computations, since the same chart can be read for its count, its best weight, its meanings or its dependencies.

This module provides the operations for reading meanings off proofs through a checked interpretation. A grammar declares an [index map](https://quivers.dev/guides/deduction/#reindexed-proof-interpretations) from its categories to semantic types and an `interpret` declaration that gives one operation per rule or rule schema and one meaning per lexical entry. For every rule instance the grammar can use, the compiler then checks that the operation takes readings indexed by the types of the premises to a reading indexed by the type of the conclusion, and `parse_proofs` returns each proof together with its reading.

The first section defines the semantic types and the readings indexed by them, the second the notation for the combinators of the rules and the term builders that the operations share, and the remaining sections the operations for each family of rules. The readings of the [predictive rules](prediction.qvr.md#readings-of-the-predictive-rules) and the [skeleton interpretation](skeletons.qvr.md), which reads dependencies off every proof, use the same builders. The [examples](examples/readings.qvr.md) attach the operations to grammars.

## Semantic types and readings

The index map sends each category $X$ to its type $\tau(X)$, ignoring the direction of a slash: $\tau(X/Y) = \tau(X\backslash Y) = \tau(Y) \to \tau(X)$. `Ty` lists the atomic types that a grammar may target, `Entity` and `Truth`, together with two type formers and two types for words that are not functors. `Arrow(a, b)` is the function type $a \to b$. `Raising(a, t)` is the image of a raising marker `RaiseRight(X, T)` or `RaiseLeft(X, T)`, that is, of a meaning of type $a$ that may be raised over the target $t$. `Conjunction` is the image of the coordinator category `Conj`, and `Mark` is the image of a punctuation mark.

A `Reading(t)` is a term of the [lambda calculus](https://quivers.dev/reference/qvr/object-languages/) indexed by a semantic type $t$. Since the type is an index of the reading, the compiler rejects an interpretation whose rule operation would combine readings of mismatched types, and it does so before any sentence is parsed. The index is a declaration, though: `Read` accepts any term at any index, and nothing checks that a lexical term has the type its entry declares. The term may also contain typed constants, pairs, and the monadic `Return` and `Bind`, which every operation below leaves unchanged.

`term` returns the lambda term of a reading.

```qvr
import ccg.semantics as S
import std.data as D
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

The combinator of each rule is a lambda term over the terms of the premises. The [notation](https://quivers.dev/reference/qvr/notation/) `Combinators` states these terms once, as productions on the lambda calculus that are written with named binders, so that `f ∘₁ g` stands for $\lambda z.\ f\ (g\ z)$. A quotation such as `[| $f ∘₁ $g |]` builds the term of a production from the terms `f` and `g`. It shifts their free variables past the binders that the production introduces, so that the new binders do not capture a free variable in a lexical term or a word variable in a [skeleton](skeletons.qvr.md).

Each production introduces a fixed number of binders, and so composition, D and prediction each have one production for each of the degrees one through three. Since the degree of a composition is part of the name of a rule instance, such as `forward_harmonic_2_Fwd`, an interpretation selects the production for that degree by the operation it assigns to the instance.

Each builder is a function that returns the quotation of one production. For a primary term $f$ and a secondary term $g$, the table below gives the productions that each builder quotes and the term that they stand for, where $k$ is the degree.

| Builder | Notation | Term |
| --- | --- | --- |
| `composed(k, f, g)` | `f ∘₁ g`, `f ∘₂ g`, `f ∘₃ g` | $\lambda z_k \ldots z_1.\ f\ (g\ z_k \cdots z_1)$ |
| `lifted(k, f, g)` | `f ▷₁ g`, `f ▷₂ g`, `f ▷₃ g` | $\lambda h.\ f\ (\lambda z_k \ldots z_1.\ g\ (h\ z_k \cdots z_1))$ |
| `predicted(k, f, g)` | `f ▶₁ g`, `f ▶₂ g`, `f ▶₃ g` | $\lambda h.\ f\ (\lambda z_k \ldots z_1.\ h\ (g\ z_k \cdots z_1))$ |
| `shared(f, g)` | `f ⊛ g` | $\lambda z.\ f\ z\ (g\ z)$ |
| `raised(a)` | `↑ a` | $\lambda p.\ p\ a$ |
| `subject_predicted(f, a)` | `f ⋉ a` | $\lambda h.\ f\ (\lambda z.\ h\ z\ a)$ |

`composed` is composition of degree $k$ ([Eisner, 1996, §2, (4)](https://doi.org/10.3115/981863.981874)), `lifted` is D of degree $k$, and `predicted` and `subject_predicted` are the readings of the predictive rules. The degree is a value of `Degree`, which has one constructor for each of the degrees one through three, so each builder is total and no call can request a degree that it does not define. The notation has one further production, `c ⋊ g`, for the pending conjunct of [binary coordination](#raising-coordination-and-punctuation), which the operation for that rule quotes directly.

```qvr
#! The combinators of the rules as lambda terms over the terms of the
#! premises. The outermost binder of each group of arguments comes first.
export notation Combinators for L.Lambda
    compose_one : f " ∘₁ " g => L.Lam(z. L.App(f, L.App(g, z)))
    compose_two : f " ∘₂ " g => L.Lam(z2. L.Lam(z1. L.App(f, L.App(L.App(g, z2), z1))))
    compose_three : f " ∘₃ " g => L.Lam(z3. L.Lam(z2. L.Lam(z1. L.App(f, L.App(L.App(L.App(g, z3), z2), z1)))))
    lift_one : f " ▷₁ " g => L.Lam(h. L.App(f, L.Lam(z. L.App(g, L.App(h, z)))))
    lift_two : f " ▷₂ " g => L.Lam(h. L.App(f, L.Lam(z2. L.Lam(z1. L.App(g, L.App(L.App(h, z2), z1))))))
    lift_three : f " ▷₃ " g => L.Lam(h. L.App(f, L.Lam(z3. L.Lam(z2. L.Lam(z1. L.App(g, L.App(L.App(L.App(h, z3), z2), z1)))))))
    predict_one : f " ▶₁ " g => L.Lam(h. L.App(f, L.Lam(z. L.App(h, L.App(g, z)))))
    predict_two : f " ▶₂ " g => L.Lam(h. L.App(f, L.Lam(z2. L.Lam(z1. L.App(h, L.App(L.App(g, z2), z1))))))
    predict_three : f " ▶₃ " g => L.Lam(h. L.App(f, L.Lam(z3. L.Lam(z2. L.Lam(z1. L.App(h, L.App(L.App(L.App(g, z3), z2), z1)))))))
    share : f " ⊛ " g => L.Lam(z. L.App(L.App(f, z), L.App(g, z)))
    raise_argument : "↑ " a => L.Lam(p. L.App(p, a))
    predict_subject : f " ⋉ " a => L.Lam(h. L.App(f, L.Lam(z. L.App(L.App(h, z), a))))
    pend : c " ⋊ " g => L.Lam(f. L.App(L.App(c, f), g))

open notation Combinators

#! The degrees one through three at which the signatures of the root module
#! instantiate composition, D and prediction.
export family Degree : Type
    constructor One : Degree
    constructor Two : Degree
    constructor Three : Degree

#! λz_k … z_1. f (g z_k … z_1).
export define composed(k : Degree, f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    case k
        One =>
            return [| $f ∘₁ $g |]
        Two =>
            return [| $f ∘₂ $g |]
        Three =>
            return [| $f ∘₃ $g |]

#! λh. f (λz_k … z_1. g (h z_k … z_1)).
export define lifted(k : Degree, f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    case k
        One =>
            return [| $f ▷₁ $g |]
        Two =>
            return [| $f ▷₂ $g |]
        Three =>
            return [| $f ▷₃ $g |]

#! λh. f (λz_k … z_1. h (g z_k … z_1)).
export define predicted(k : Degree, f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    case k
        One =>
            return [| $f ▶₁ $g |]
        Two =>
            return [| $f ▶₂ $g |]
        Three =>
            return [| $f ▶₃ $g |]

#! λz. f z (g z).
export define shared(f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    return [| $f ⊛ $g |]

#! λp. p a.
export define raised(a : L.Lambda.Term) : L.Lambda.Term !{} =
    return [| ↑ $a |]

#! λh. f (λz. h z a), the reading of subject prediction.
export define subject_predicted(f : L.Lambda.Term, a : L.Lambda.Term) : L.Lambda.Term !{} =
    return [| $f ⋉ $a |]
```

The signatures of the root module instantiate composition at degrees one through three, which are the degrees that `Degree` provides. For a grammar that instantiates a schema at a higher degree, this module has no operation of the right type for that instance, and the grammar must provide its own.

The example below checks three cases on constants `f`, `g`, `a` and `b`: (i) a composition of degree two applied to `a` and then `b` normalizes to $f\ (g\ a\ b)$; (ii) a raised `a` applied to `f` normalizes to $f\ a$; and (iii) a composition of degree one whose operands are both the free variable with index zero keeps that variable free.

```qvr example
let f = L.Const("f", L.Unknown("f"))
let g = L.Const("g", L.Unknown("g"))
let a = L.Const("a", L.Unknown("a"))
let b = L.Const("b", L.Unknown("b"))
let two = composed(Two, f, g)
expect L.Lambda.Term.normalize(L.App(L.App(two, a), b)) == L.App(f, L.App(L.App(g, a), b))
let r = raised(a)
expect L.Lambda.Term.normalize(L.App(r, f)) == L.App(f, a)
let free = composed(One, L.Lambda.Term.var(0), L.Lambda.Term.var(0))
expect free == L.Lam(L.App(L.Lambda.Term.var(1), L.App(L.Lambda.Term.var(1), L.Lambda.Term.var(0))))
```

In the third case, the free variable has index one beneath the new binder in both operands, and so the binder does not capture it.

The second example checks the remaining builders in the same way. It applies a composition of degree three to three arguments, applies `lifted` and `predicted` at each degree to a constant `h`, and applies `shared` and `subject_predicted`, comparing each normal form with the term that the rule's reading prescribes. Its last five lines check the term that each builder returns on the free variable with index zero.

```qvr example
let f = L.Const("f", L.Unknown("f"))
let g = L.Const("g", L.Unknown("g"))
let h = L.Const("h", L.Unknown("h"))
let a = L.Const("a", L.Unknown("a"))
let b = L.Const("b", L.Unknown("b"))
let c = L.Const("c", L.Unknown("c"))
let v0 = L.Lambda.Term.var(0)
let v1 = L.Lambda.Term.var(1)
let v2 = L.Lambda.Term.var(2)
let three = composed(Three, f, g)
expect L.Lambda.Term.normalize(L.App(L.App(L.App(three, a), b), c)) == L.App(f, L.App(L.App(L.App(g, a), b), c))
expect L.Lambda.Term.normalize(L.App(lifted(One, f, g), h)) == L.App(f, L.Lam(L.App(g, L.App(h, v0))))
expect L.Lambda.Term.normalize(L.App(lifted(Two, f, g), h)) == L.App(f, L.Lam(L.Lam(L.App(g, L.App(L.App(h, v1), v0)))))
expect L.Lambda.Term.normalize(L.App(lifted(Three, f, g), h)) == L.App(f, L.Lam(L.Lam(L.Lam(L.App(g, L.App(L.App(L.App(h, v2), v1), v0))))))
expect L.Lambda.Term.normalize(L.App(predicted(One, f, g), h)) == L.App(f, L.Lam(L.App(h, L.App(g, v0))))
expect L.Lambda.Term.normalize(L.App(predicted(Two, f, g), h)) == L.App(f, L.Lam(L.Lam(L.App(h, L.App(L.App(g, v1), v0)))))
expect L.Lambda.Term.normalize(L.App(predicted(Three, f, g), h)) == L.App(f, L.Lam(L.Lam(L.Lam(L.App(h, L.App(L.App(L.App(g, v2), v1), v0))))))
expect L.Lambda.Term.normalize(L.App(shared(f, g), a)) == L.App(L.App(f, a), L.App(g, a))
expect L.Lambda.Term.normalize(L.App(subject_predicted(f, a), h)) == L.App(f, L.Lam(L.App(L.App(h, v0), a)))
expect lifted(One, v0, v0) == L.Lam(L.App(v1, L.Lam(L.App(v2, L.App(v1, v0)))))
expect predicted(One, v0, v0) == L.Lam(L.App(v1, L.Lam(L.App(v1, L.App(v2, v0)))))
expect shared(v0, v0) == L.Lam(L.App(L.App(v1, v0), L.App(v1, v0)))
expect raised(v0) == L.Lam(L.App(v0, v1))
expect subject_predicted(v0, v0) == L.Lam(L.App(v1, L.Lam(L.App(L.App(v1, v0), v2))))
```

The property below relates the builders to the [operations on terms](semantics.qvr.md#applying-a-rule-directly-to-terms). On generated terms and at every degree, `composed`, `lifted`, `shared` and `raised` return the terms that `compose_term`, `lifted_term`, `substitute_term` and `raise_term` return.

```qvr
# The number of arguments that a builder of each degree abstracts over.
define width(k : Degree) : Int !{} =
    case k
        One =>
            return 1
        Two =>
            return 2
        Three =>
            return 3

property "the builders build the terms of ccg.semantics" [cases=200, seed=3] forall (k : Degree, f : L.Lambda.Term, g : L.Lambda.Term) =
    let n = width(k)
    expect S.compose_term(n, f, g) == D.Some(composed(k, f, g))
    expect S.lifted_term(n, f, g) == D.Some(lifted(k, f, g))
    expect S.substitute_term(f, g) == shared(f, g)
    expect S.raise_term(f) == raised(f)
```

## Application and composition

Each operation takes the readings of the premises in the order in which the premises occur in the rule, that is, in surface order. A backward operation thus receives the argument or the secondary functor first and delegates to the forward operation with its arguments exchanged. Crossed and mixed composition have the readings of harmonic composition of the same degree, since a reading does not depend on the directions of the slashes.

In the signatures below, `forward_compose_k` takes a primary reading of type $b \to c$ and a secondary reading of type $a_k \to \cdots \to a_1 \to b$ to a reading of type $a_k \to \cdots \to a_1 \to c$.

The interpretation of a [certificate](examples/certificates.qvr.md#reading-the-proof-that-search-found) has a single carrier, `L.Lambda.Term`, for the readings of all the categories. The first four operations below serve such an interpretation, and they take bare terms in surface order. In `right_apply` the functor is the left premise and selects its argument on the right, and in `left_apply` it is the right premise and selects its argument on the left. `right_compose` and `left_compose` are the corresponding operations for composition of degree one, with the primary functor on the left and on the right, respectively.

```qvr
#! The left premise applies to the right premise.
export define right_apply(f : L.Lambda.Term, y : L.Lambda.Term) : L.Lambda.Term !{} =
    return L.App(f, y)

#! The right premise applies to the left premise.
export define left_apply(y : L.Lambda.Term, f : L.Lambda.Term) : L.Lambda.Term !{} =
    right_apply(f, y)

#! Compose at degree one with the primary functor on the left.
export define right_compose(f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    return [| $f ∘₁ $g |]

#! Compose at degree one with the primary functor on the right.
export define left_compose(g : L.Lambda.Term, f : L.Lambda.Term) : L.Lambda.Term !{} =
    right_compose(f, g)

export define forward_apply[a : Ty, b : Ty](f : Reading(Arrow(a, b)), y : Reading(a)) : Reading(b) !{} =
    let Read(p) = f
    let Read(s) = y
    return Read(L.App(p, s))

export define backward_apply[a : Ty, b : Ty](y : Reading(a), f : Reading(Arrow(a, b))) : Reading(b) !{} =
    forward_apply[a, b](f, y)

export define forward_compose_1[a : Ty, b : Ty, c : Ty](f : Reading(Arrow(b, c)), g : Reading(Arrow(a, b))) : Reading(Arrow(a, c)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    return Read([| $t_f ∘₁ $t_g |])

export define backward_compose_1[a : Ty, b : Ty, c : Ty](g : Reading(Arrow(a, b)), f : Reading(Arrow(b, c))) : Reading(Arrow(a, c)) !{} =
    forward_compose_1[a, b, c](f, g)

export define forward_compose_2[a1 : Ty, a2 : Ty, b : Ty, c : Ty](f : Reading(Arrow(b, c)), g : Reading(Arrow(a2, Arrow(a1, b)))) : Reading(Arrow(a2, Arrow(a1, c))) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    return Read([| $t_f ∘₂ $t_g |])

export define backward_compose_2[a1 : Ty, a2 : Ty, b : Ty, c : Ty](g : Reading(Arrow(a2, Arrow(a1, b))), f : Reading(Arrow(b, c))) : Reading(Arrow(a2, Arrow(a1, c))) !{} =
    forward_compose_2[a1, a2, b, c](f, g)

export define forward_compose_3[a1 : Ty, a2 : Ty, a3 : Ty, b : Ty, c : Ty](f : Reading(Arrow(b, c)), g : Reading(Arrow(a3, Arrow(a2, Arrow(a1, b))))) : Reading(Arrow(a3, Arrow(a2, Arrow(a1, c)))) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    return Read([| $t_f ∘₃ $t_g |])

export define backward_compose_3[a1 : Ty, a2 : Ty, a3 : Ty, b : Ty, c : Ty](g : Reading(Arrow(a3, Arrow(a2, Arrow(a1, b)))), f : Reading(Arrow(b, c))) : Reading(Arrow(a3, Arrow(a2, Arrow(a1, c)))) !{} =
    forward_compose_3[a1, a2, a3, b, c](f, g)
```

## Substitution and D

Substitution passes the same argument $z$ to both premises. D passes its argument $h$ through the secondary functor $g$, so that the argument of $f$ is $g \circ h$ in the sense of [Hoyt and Baldridge (2008, (1)–(2))](https://aclanthology.org/P08-1038/). The operations below cover D of degrees one through three, where the degree counts the arguments of the embedded functor that the result keeps.

`forward_substitute` takes a primary reading of type $z \to y \to r$ and a secondary reading of type $z \to y$ to a reading of type $z \to r$. `forward_distribute_k` takes a primary reading of type $(z_k \to \cdots \to z_1 \to y) \to r$ and a secondary reading of type $w \to y$ to a reading of type $(z_k \to \cdots \to z_1 \to w) \to r$.

```qvr
export define forward_substitute[z : Ty, y : Ty, r : Ty](f : Reading(Arrow(z, Arrow(y, r))), g : Reading(Arrow(z, y))) : Reading(Arrow(z, r)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    return Read([| $t_f ⊛ $t_g |])

export define backward_substitute[z : Ty, y : Ty, r : Ty](g : Reading(Arrow(z, y)), f : Reading(Arrow(z, Arrow(y, r)))) : Reading(Arrow(z, r)) !{} =
    forward_substitute[z, y, r](f, g)

export define forward_distribute_1[z : Ty, y : Ty, r : Ty, w : Ty](f : Reading(Arrow(Arrow(z, y), r)), g : Reading(Arrow(w, y))) : Reading(Arrow(Arrow(z, w), r)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    return Read([| $t_f ▷₁ $t_g |])

export define backward_distribute_1[z : Ty, y : Ty, r : Ty, w : Ty](g : Reading(Arrow(w, y)), f : Reading(Arrow(Arrow(z, y), r))) : Reading(Arrow(Arrow(z, w), r)) !{} =
    forward_distribute_1[z, y, r, w](f, g)

export define forward_distribute_2[z1 : Ty, z2 : Ty, y : Ty, r : Ty, w : Ty](f : Reading(Arrow(Arrow(z2, Arrow(z1, y)), r)), g : Reading(Arrow(w, y))) : Reading(Arrow(Arrow(z2, Arrow(z1, w)), r)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    return Read([| $t_f ▷₂ $t_g |])

export define backward_distribute_2[z1 : Ty, z2 : Ty, y : Ty, r : Ty, w : Ty](g : Reading(Arrow(w, y)), f : Reading(Arrow(Arrow(z2, Arrow(z1, y)), r))) : Reading(Arrow(Arrow(z2, Arrow(z1, w)), r)) !{} =
    forward_distribute_2[z1, z2, y, r, w](f, g)

export define forward_distribute_3[z1 : Ty, z2 : Ty, z3 : Ty, y : Ty, r : Ty, w : Ty](f : Reading(Arrow(Arrow(z3, Arrow(z2, Arrow(z1, y))), r)), g : Reading(Arrow(w, y))) : Reading(Arrow(Arrow(z3, Arrow(z2, Arrow(z1, w))), r)) !{} =
    let Read(t_f) = f
    let Read(t_g) = g
    return Read([| $t_f ▷₃ $t_g |])

export define backward_distribute_3[z1 : Ty, z2 : Ty, z3 : Ty, y : Ty, r : Ty, w : Ty](g : Reading(Arrow(w, y)), f : Reading(Arrow(Arrow(z3, Arrow(z2, Arrow(z1, y))), r))) : Reading(Arrow(Arrow(z3, Arrow(z2, Arrow(z1, w))), r)) !{} =
    forward_distribute_3[z1, z2, z3, y, r, w](f, g)
```

## Raising, coordination and punctuation

`raise` gives $\lambda p.\ p\ a$ for a marker whose reading has type `Raising(a, t)`, and its result has type $(a \to t) \to t$. `coordinate` interprets ternary coordination by applying the coordinator to the two conjuncts in surface order.

In the [binary analysis](raising.qvr.md#binary-coordination), the image of `Pending(X)` is a function from $\tau(X)$ to itself. For a coordinator $c$ and a right conjunct $g$, `mark_conjunct` returns the pending constituent $\lambda f.\ c\ f\ g$, written `c ⋊ g`, which `finish_conjunction` applies to the left conjunct by backward application. `initial` and `final` return the reading of the expression that the punctuation mark attaches to.

```qvr
export define raise[a : Ty, t : Ty](m : Reading(Raising(a, t))) : Reading(Arrow(Arrow(a, t), t)) !{} =
    let Read(t_m) = m
    return Read([| ↑ $t_m |])

export define coordinate[a : Ty](f : Reading(a), c : Reading(Conjunction), g : Reading(a)) : Reading(a) !{} =
    let Read(p) = f
    let Read(op) = c
    let Read(s) = g
    return Read(L.App(L.App(op, p), s))

export define mark_conjunct[a : Ty](c : Reading(Conjunction), g : Reading(a)) : Reading(Arrow(a, a)) !{} =
    let Read(op) = c
    let Read(t_g) = g
    return Read([| $op ⋊ $t_g |])

export define finish_conjunction[a : Ty](f : Reading(a), pending : Reading(Arrow(a, a))) : Reading(a) !{} =
    backward_apply[a, a](f, pending)

export define initial[a : Ty](mark : Reading(Mark), y : Reading(a)) : Reading(a) !{} =
    return y

export define final[a : Ty](y : Reading(a), mark : Reading(Mark)) : Reading(a) !{} =
    return y
```

Each operation is total on its typed inputs, and none inspects a term. The only conditions on a step are thus the ones the chart has already checked, and so every proof that `parse_proofs` returns has a reading.

The compiler establishes the type indices in the signatures above for every grammar that uses them. The terms are checked on fewer cases. The [examples](examples/readings.qvr.md) attach application, composition of degree one, raising, substitution, D, punctuation and binary coordination to grammars and compare the normal form of each proof's reading with an expected term. No test in this package attaches composition of degree two or three to a grammar, though the [checks above](#term-builders) evaluate the builders at those degrees.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)

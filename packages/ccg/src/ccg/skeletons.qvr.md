---
title: "Skeletons of every proof"
description: "Interprets each proof that a chart finds with one variable per word, so that the dependency relation can be read off all proofs of a sentence."
---

A chart finds proofs without reporting which word fills which argument position in each. The [dependency relation](dependencies.qvr.md) is defined on the *skeleton* of a proof, that is, the term obtained by letting the free variable $x_i$ stand for the meaning of the word at position $i$. A [supplied proof](analysis.qvr.md) gets its skeleton by replacing the lexical meanings before replay. For the proofs that a chart finds, this module assigns the skeleton through a checked interpretation, as the [typed readings](readings.qvr.md) assign meanings.

An interpretation assigns a lexical entry its value without access to the position at which the word occurs. Each word thus receives the variable $x_0$, and a skeleton records its *width*, the number of words it spans. When two skeletons combine, the variables of the right operand are shifted by the width of the left one. A skeleton over the span from $i$ to $j$ then uses the variables $x_0, \ldots, x_{j-i-1}$ in surface order, and so the skeleton of a whole sentence uses $x_i$ for the word at position $i$.

Coordination follows the [pointwise interpretation](dependencies.qvr.md#coordination) $\Phi_n$, whose index $n$ is the number of arguments the conjuncts take. To supply that index, a skeleton also records the *arity* of its semantic type, which is the number of arrows on the right spine of the type, so that $e \to (e \to t)$ has arity two. Each operation computes the arity of its result from the arities of its premises, and each lexical entry supplies evidence of its own.

## Skeletons

A `Skeleton(t)` is a triple of a width, a term and an arity, indexed by a semantic type `t` of [`ccg.readings`](readings.qvr.md#semantic-types-and-readings). The type index is checked by the compiler, as it is for a reading. The arity is a value of the family `Arity(t)`, which has exactly one member for each type `t` and which `count` converts to an integer. The grammar supplies this value with each lexical entry through `word`, and the type checker rejects an entry whose evidence does not fit its type, so a lexical entry cannot select the wrong $\Phi_n$ under coordination. For a raising marker of type `Raising(a, t)`, the evidence is `RaisingArity` applied to the evidence for the target `t`.

The fence below defines the family, the constructor `word` for a single word, and the projection `skeleton_term`. The private `after` returns the term of a right operand shifted past the words of a left one.

```qvr
import ccg.readings as R
import ccg.dependencies as T
import std.data as D
import std.syntax.lambda as L

#! Evidence for the arity of a semantic type, which counts the arrows on its
#! right spine. Each atomic type has arity zero, Arrow(a, b) has one more than
#! b, and Raising(a, t) has the arity of its target t. A type has exactly one
#! such value, so a lexical entry cannot misstate its arity.
export family Arity(t : R.Ty) : Type deriving (Fold)
    constructor EntityArity : Arity(R.Entity)
    constructor TruthArity : Arity(R.Truth)
    constructor ConjunctionArity : Arity(R.Conjunction)
    constructor MarkArity : Arity(R.Mark)
    constructor ArrowArity[a : R.Ty, b : R.Ty] : Arity(b) -> Arity(R.Arrow(a, b))
    constructor RaisingArity[a : R.Ty, u : R.Ty] : Arity(u) -> Arity(R.Raising(a, u))

#! The number of arrows that the evidence records.
export define count[a : R.Ty](arity : Arity(a)) : Int !{} =
    Arity.fold[Int, a](none, none, none, none, one_more, same, arity)
where
    define none() : Int !{} =
        return 0

    define one_more(n : Int) : Int !{} =
        return n + 1

    define same(n : Int) : Int !{} =
        return n

#! A skeleton of type t: the width of its span, the term with one free
#! variable per word, and the arity of t.
export family Skeleton(t : R.Ty) : Type
    constructor Skeletal[a : R.Ty] : Int * L.Lambda.Term * Arity(a) -> Skeleton(a)

#! The skeleton of a single word, given the arity of its type.
export define word[a : R.Ty](arity : Arity(a)) : Skeleton(a) !{} =
    return Skeletal(1, L.Lambda.Term.var(0), arity)

export define skeleton_term[a : R.Ty](s : Skeleton(a)) : L.Lambda.Term !{} =
    let Skeletal(_, t, _) = s
    return t

define width[a : R.Ty](s : Skeleton(a)) : Int !{} =
    let Skeletal(n, _, _) = s
    return n

define arity_of[a : R.Ty](s : Skeleton(a)) : Arity(a) !{} =
    let Skeletal(_, _, k) = s
    return k

#! The arity of the result of a function type.
define result_arity[a : R.Ty, b : R.Ty](arity : Arity(R.Arrow(a, b))) : Arity(b) !{} =
    let ArrowArity(inner) = arity
    return inner

#! The term of the right skeleton, shifted past the words of the left one.
define after[a : R.Ty, b : R.Ty](left : Skeleton(a), right : Skeleton(b)) : L.Lambda.Term !{} =
    let m <- width[a](left)
    let Skeletal(_, t, _) = right
    L.Lambda.Term.shift(t, 0, m)
```

## Binary operations

Every binary operation shifts the right term, applies the [term builder](readings.qvr.md#term-builders) of the rule to the two terms in the order that the rule's reading takes them, and adds the widths. The arity of the result follows from its type, as the table below shows for a primary functor of arity $k$. Since each operation must build evidence for the type of its result, the type checker enforces the table. Since each operation must build evidence for the type of its result, the type checker enforces the table.

| Rule | Arity of the result |
| --- | --- |
| Application | $k - 1$ |
| Composition of degree $n$ | $k + n - 1$ |
| Substitution | $k - 1$ |
| D | $k$ |

Application removes one argument from the functor. Composition of degree $n$ keeps the $n$ arguments of the secondary functor and the arguments of the primary functor's result. Substitution removes the argument it supplies, and D replaces the argument of the primary functor with another, which leaves the right spine unchanged.

The operations below have the type signatures of the corresponding operations on readings. The private `forward_by` and `backward_by` implement composition, substitution and D for a primary functor that precedes or follows the secondary one, taking the degree, the change in arity and the builder as arguments.

```qvr
define joined[a : R.Ty, b : R.Ty, c : R.Ty](left : Skeleton(a), right : Skeleton(b), t : L.Lambda.Term, arity : Arity(c)) : Skeleton(c) !{} =
    let m <- width[a](left)
    let n <- width[b](right)
    return Skeletal(m + n, t, arity)

export define forward_apply[a : R.Ty, b : R.Ty](f : Skeleton(R.Arrow(a, b)), y : Skeleton(a)) : Skeleton(b) !{} =
    let p <- skeleton_term[R.Arrow(a, b)](f)
    let s <- after[R.Arrow(a, b), a](f, y)
    let k <- arity_of[R.Arrow(a, b)](f)
    let r <- result_arity[a, b](k)
    joined[R.Arrow(a, b), a, b](f, y, L.App(p, s), r)

export define backward_apply[a : R.Ty, b : R.Ty](y : Skeleton(a), f : Skeleton(R.Arrow(a, b))) : Skeleton(b) !{} =
    let s <- skeleton_term[a](y)
    let p <- after[a, R.Arrow(a, b)](y, f)
    let k <- arity_of[R.Arrow(a, b)](f)
    let r <- result_arity[a, b](k)
    joined[a, R.Arrow(a, b), b](y, f, L.App(p, s), r)

family SkeletonBuilder : Type
    constructor ComposeSkeleton : SkeletonBuilder
    constructor SubstituteSkeleton : SkeletonBuilder
    constructor DistributeSkeleton : SkeletonBuilder

define build_term(builder : SkeletonBuilder, k : R.Degree, f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    case builder
        ComposeSkeleton =>
            R.composed(k, f, g)
        SubstituteSkeleton =>
            R.shared(f, g)
        DistributeSkeleton =>
            R.lifted(k, f, g)

# The primary functor f precedes the secondary g.
define forward_by[c : R.Ty, d : R.Ty, e : R.Ty](f : Skeleton(c), g : Skeleton(d), k : R.Degree, arity : Arity(e), builder : SkeletonBuilder) : Skeleton(e) !{} =
    let p <- skeleton_term[c](f)
    let s <- after[c, d](f, g)
    let t <- build_term(builder, k, p, s)
    joined[c, d, e](f, g, t, arity)

# The secondary functor g precedes the primary f.
define backward_by[c : R.Ty, d : R.Ty, e : R.Ty](g : Skeleton(d), f : Skeleton(c), k : R.Degree, arity : Arity(e), builder : SkeletonBuilder) : Skeleton(e) !{} =
    let s <- skeleton_term[d](g)
    let p <- after[d, c](g, f)
    let t <- build_term(builder, k, p, s)
    joined[d, c, e](g, f, t, arity)

# The arity of a composition of degree one, two or three: the result of the
# primary functor beneath the arguments of the secondary one.
define composed_1[a : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c))) : Arity(R.Arrow(a, c)) !{} =
    let k <- arity_of[R.Arrow(b, c)](f)
    let r <- result_arity[b, c](k)
    return ArrowArity[a, c](r)

define composed_2[a1 : R.Ty, a2 : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c))) : Arity(R.Arrow(a2, R.Arrow(a1, c))) !{} =
    let inner <- composed_1[a1, b, c](f)
    return ArrowArity[a2, R.Arrow(a1, c)](inner)

define composed_3[a1 : R.Ty, a2 : R.Ty, a3 : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c))) : Arity(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, c)))) !{} =
    let inner <- composed_2[a1, a2, b, c](f)
    return ArrowArity[a3, R.Arrow(a2, R.Arrow(a1, c))](inner)

# The arity of a substitution: the result of the primary functor beneath the
# argument that both premises share.
define substituted[z : R.Ty, y : R.Ty, r : R.Ty](f : Skeleton(R.Arrow(z, R.Arrow(y, r)))) : Arity(R.Arrow(z, r)) !{} =
    let k <- arity_of[R.Arrow(z, R.Arrow(y, r))](f)
    let middle <- result_arity[z, R.Arrow(y, r)](k)
    let inner <- result_arity[y, r](middle)
    return ArrowArity[z, r](inner)

# The arity of D: the result of the primary functor beneath the new argument.
define distributed[q : R.Ty, x : R.Ty, r : R.Ty](f : Skeleton(R.Arrow(q, r))) : Arity(R.Arrow(x, r)) !{} =
    let k <- arity_of[R.Arrow(q, r)](f)
    let inner <- result_arity[q, r](k)
    return ArrowArity[x, r](inner)

export define forward_compose_1[a : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c)), g : Skeleton(R.Arrow(a, b))) : Skeleton(R.Arrow(a, c)) !{} =
    let arity <- composed_1[a, b, c](f)
    forward_by[R.Arrow(b, c), R.Arrow(a, b), R.Arrow(a, c)](f, g, R.One, arity, ComposeSkeleton)

export define backward_compose_1[a : R.Ty, b : R.Ty, c : R.Ty](g : Skeleton(R.Arrow(a, b)), f : Skeleton(R.Arrow(b, c))) : Skeleton(R.Arrow(a, c)) !{} =
    let arity <- composed_1[a, b, c](f)
    backward_by[R.Arrow(b, c), R.Arrow(a, b), R.Arrow(a, c)](g, f, R.One, arity, ComposeSkeleton)

export define forward_compose_2[a1 : R.Ty, a2 : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c)), g : Skeleton(R.Arrow(a2, R.Arrow(a1, b)))) : Skeleton(R.Arrow(a2, R.Arrow(a1, c))) !{} =
    let arity <- composed_2[a1, a2, b, c](f)
    forward_by[R.Arrow(b, c), R.Arrow(a2, R.Arrow(a1, b)), R.Arrow(a2, R.Arrow(a1, c))](f, g, R.Two, arity, ComposeSkeleton)

export define backward_compose_2[a1 : R.Ty, a2 : R.Ty, b : R.Ty, c : R.Ty](g : Skeleton(R.Arrow(a2, R.Arrow(a1, b))), f : Skeleton(R.Arrow(b, c))) : Skeleton(R.Arrow(a2, R.Arrow(a1, c))) !{} =
    let arity <- composed_2[a1, a2, b, c](f)
    backward_by[R.Arrow(b, c), R.Arrow(a2, R.Arrow(a1, b)), R.Arrow(a2, R.Arrow(a1, c))](g, f, R.Two, arity, ComposeSkeleton)

export define forward_compose_3[a1 : R.Ty, a2 : R.Ty, a3 : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c)), g : Skeleton(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, b))))) : Skeleton(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, c)))) !{} =
    let arity <- composed_3[a1, a2, a3, b, c](f)
    forward_by[R.Arrow(b, c), R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, b))), R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, c)))](f, g, R.Three, arity, ComposeSkeleton)

export define backward_compose_3[a1 : R.Ty, a2 : R.Ty, a3 : R.Ty, b : R.Ty, c : R.Ty](g : Skeleton(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, b)))), f : Skeleton(R.Arrow(b, c))) : Skeleton(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, c)))) !{} =
    let arity <- composed_3[a1, a2, a3, b, c](f)
    backward_by[R.Arrow(b, c), R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, b))), R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, c)))](g, f, R.Three, arity, ComposeSkeleton)

export define forward_substitute[z : R.Ty, y : R.Ty, r : R.Ty](f : Skeleton(R.Arrow(z, R.Arrow(y, r))), g : Skeleton(R.Arrow(z, y))) : Skeleton(R.Arrow(z, r)) !{} =
    let arity <- substituted[z, y, r](f)
    forward_by[R.Arrow(z, R.Arrow(y, r)), R.Arrow(z, y), R.Arrow(z, r)](f, g, R.One, arity, SubstituteSkeleton)

export define backward_substitute[z : R.Ty, y : R.Ty, r : R.Ty](g : Skeleton(R.Arrow(z, y)), f : Skeleton(R.Arrow(z, R.Arrow(y, r)))) : Skeleton(R.Arrow(z, r)) !{} =
    let arity <- substituted[z, y, r](f)
    backward_by[R.Arrow(z, R.Arrow(y, r)), R.Arrow(z, y), R.Arrow(z, r)](g, f, R.One, arity, SubstituteSkeleton)

export define forward_distribute_1[z : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](f : Skeleton(R.Arrow(R.Arrow(z, y), r)), g : Skeleton(R.Arrow(w, y))) : Skeleton(R.Arrow(R.Arrow(z, w), r)) !{} =
    let arity <- distributed[R.Arrow(z, y), R.Arrow(z, w), r](f)
    forward_by[R.Arrow(R.Arrow(z, y), r), R.Arrow(w, y), R.Arrow(R.Arrow(z, w), r)](f, g, R.One, arity, DistributeSkeleton)

export define backward_distribute_1[z : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](g : Skeleton(R.Arrow(w, y)), f : Skeleton(R.Arrow(R.Arrow(z, y), r))) : Skeleton(R.Arrow(R.Arrow(z, w), r)) !{} =
    let arity <- distributed[R.Arrow(z, y), R.Arrow(z, w), r](f)
    backward_by[R.Arrow(R.Arrow(z, y), r), R.Arrow(w, y), R.Arrow(R.Arrow(z, w), r)](g, f, R.One, arity, DistributeSkeleton)

export define forward_distribute_2[z1 : R.Ty, z2 : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](f : Skeleton(R.Arrow(R.Arrow(z2, R.Arrow(z1, y)), r)), g : Skeleton(R.Arrow(w, y))) : Skeleton(R.Arrow(R.Arrow(z2, R.Arrow(z1, w)), r)) !{} =
    let arity <- distributed[R.Arrow(z2, R.Arrow(z1, y)), R.Arrow(z2, R.Arrow(z1, w)), r](f)
    forward_by[R.Arrow(R.Arrow(z2, R.Arrow(z1, y)), r), R.Arrow(w, y), R.Arrow(R.Arrow(z2, R.Arrow(z1, w)), r)](f, g, R.Two, arity, DistributeSkeleton)

export define backward_distribute_2[z1 : R.Ty, z2 : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](g : Skeleton(R.Arrow(w, y)), f : Skeleton(R.Arrow(R.Arrow(z2, R.Arrow(z1, y)), r))) : Skeleton(R.Arrow(R.Arrow(z2, R.Arrow(z1, w)), r)) !{} =
    let arity <- distributed[R.Arrow(z2, R.Arrow(z1, y)), R.Arrow(z2, R.Arrow(z1, w)), r](f)
    backward_by[R.Arrow(R.Arrow(z2, R.Arrow(z1, y)), r), R.Arrow(w, y), R.Arrow(R.Arrow(z2, R.Arrow(z1, w)), r)](g, f, R.Two, arity, DistributeSkeleton)

export define forward_distribute_3[z1 : R.Ty, z2 : R.Ty, z3 : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](f : Skeleton(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), r)), g : Skeleton(R.Arrow(w, y))) : Skeleton(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))), r)) !{} =
    let arity <- distributed[R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))), r](f)
    forward_by[R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), r), R.Arrow(w, y), R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))), r)](f, g, R.Three, arity, DistributeSkeleton)

export define backward_distribute_3[z1 : R.Ty, z2 : R.Ty, z3 : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](g : Skeleton(R.Arrow(w, y)), f : Skeleton(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), r))) : Skeleton(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))), r)) !{} =
    let arity <- distributed[R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))), r](f)
    backward_by[R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), r), R.Arrow(w, y), R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))), r)](g, f, R.Three, arity, DistributeSkeleton)
```

## Raising, coordination and punctuation

`raise` keeps the width and gives the raised term an arity one more than that of its target. In a ternary coordination, the coordinator stands between its conjuncts. Its skeleton is the variable $x_0$ of width one, and `coordinate` replaces it with $\Phi_n(x_0)$, for $n$ the arity of the left conjunct, before shifting it and the right conjunct past the words to their left.

In the binary analysis, `mark_conjunct` forms a function of the left conjunct from the coordinator and the right conjunct, and `finish_conjunction` completes it by backward application. A punctuation mark counts as a word, so that positions in the skeleton remain positions in the string, but `initial` and `final` discard its term.

```qvr
export define raise[a : R.Ty, t : R.Ty](m : Skeleton(R.Raising(a, t))) : Skeleton(R.Arrow(R.Arrow(a, t), t)) !{} =
    let Skeletal(n, s, k) = m
    let RaisingArity(target) = k
    let r <- R.raised(s)
    return Skeletal(n, r, ArrowArity[R.Arrow(a, t), t](target))

# The pointwise interpretation of a coordinator over conjuncts of arity k.
define pointwise_over[a : R.Ty](k : Arity(a), op : L.Lambda.Term) : L.Lambda.Term !{} =
    let n <- count[a](k)
    let slots <- D.range(0, n)
    T.conjunction[Int](slots, op)

export define coordinate[a : R.Ty](f : Skeleton(a), c : Skeleton(R.Conjunction), g : Skeleton(a)) : Skeleton(a) !{} =
    let Skeletal(m, p, _) = f
    let Skeletal(j, op, _) = c
    let Skeletal(n, s, _) = g
    let k <- arity_of[a](f)
    let lifted <- pointwise_over[a](k, op)
    let middle <- L.Lambda.Term.shift(lifted, 0, m)
    let right <- L.Lambda.Term.shift(s, 0, m + j)
    return Skeletal(m + j + n, L.App(L.App(middle, p), right), k)

export define mark_conjunct[a : R.Ty](c : Skeleton(R.Conjunction), g : Skeleton(a)) : Skeleton(R.Arrow(a, a)) !{} =
    let Skeletal(j, op, _) = c
    let Skeletal(n, s, _) = g
    let k <- arity_of[a](g)
    let lifted <- pointwise_over[a](k, op)
    let right <- L.Lambda.Term.shift(s, 0, j + 1)
    let operator <- L.Lambda.Term.shift(lifted, 0, 1)
    return Skeletal(j + n, L.Lam(L.App(L.App(operator, L.Lambda.Term.var(0)), right)), ArrowArity[a, a](k))

export define finish_conjunction[a : R.Ty](f : Skeleton(a), pending : Skeleton(R.Arrow(a, a))) : Skeleton(a) !{} =
    backward_apply[a, a](f, pending)

export define initial[a : R.Ty](mark : Skeleton(R.Mark), y : Skeleton(a)) : Skeleton(a) !{} =
    let Skeletal(j, _, _) = mark
    let Skeletal(n, s, k) = y
    let shifted <- L.Lambda.Term.shift(s, 0, j)
    return Skeletal(j + n, shifted, k)

export define final[a : R.Ty](y : Skeleton(a), mark : Skeleton(R.Mark)) : Skeleton(a) !{} =
    let Skeletal(n, s, k) = y
    let Skeletal(j, _, _) = mark
    return Skeletal(n + j, s, k)
```

In `mark_conjunct`, the pending function binds the left conjunct, which precedes the coordinator. Under that binder, the coordinator is shifted by one and the right conjunct by one plus the width of the coordinator. The application in `finish_conjunction` then shifts the free variables of the pending function past the words of the left conjunct, which places every variable at its position in the string.

This module contains no tests. The [reading examples](examples/readings.qvr.md#dependencies-of-every-proof) attach `forward_apply`, `backward_apply`, the two compositions of degree one, `raise` and `coordinate` to a grammar and read the dependencies of the proofs of two sentences with [`dependencies`](dependencies.qvr.md#reading-the-dependencies-off-a-normal-form). The [later examples](examples/readings.qvr.md#substitution-d-punctuation-and-binary-coordination) attach the operations for substitution, D, punctuation and binary coordination to two further grammars. No test in this package attaches composition of degree two or three to a grammar.

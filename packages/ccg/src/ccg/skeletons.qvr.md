---
title: "Skeletons of every proof"
description: "Interprets each proof that a chart finds with one variable per word, so that the dependency relation can be read off all proofs of a sentence."
---

The [dependency relation](dependencies.qvr.md) is defined on the *skeleton*
of a proof, the term obtained by letting the free variable $x_i$ stand for
the meaning of the word at position $i$. A
[supplied proof](analysis.qvr.md) gets its skeleton by replacing the lexical
meanings before replay. For the proofs that a chart finds, this module
assigns the skeleton by a checked interpretation, in the same way that the
[typed readings](readings.qvr.md) assign meanings.

An interpretation assigns a lexical entry its value without knowing where
the word occurs. We thus give each word the variable $x_0$ and let a
skeleton record its *width*, the number of words it spans. When two
skeletons combine, the variables of the right operand are shifted by the
width of the left one. Since a skeleton over $[i, j)$ uses the variables
$x_0 \ldots x_{j-i-1}$ in surface order, the skeleton of a whole sentence
uses $x_i$ for the word at position $i$.

Coordination follows the
[pointwise interpretation](dependencies.qvr.md#coordination) $\Phi_n$, whose
index $n$ is the number of arguments the conjuncts take. A skeleton
also records the *arity* of its semantic type, the number of
arrows on the right spine of the type, so that $e \to (e \to t)$ has arity
two. Each operation computes the arity of its result from those of its
premises, and each lexical entry states its own.

## Skeletons

```qvr
import ccg.readings as R
import ccg.dependencies as T
import std.syntax.lambda as L

#! A skeleton of type t: the width of its span, the term with one free
#! variable per word, and the arity of t. For a raising marker of type
#! Raising(a, t), the arity is that of the target t.
export family Skeleton(t : R.Ty) : Type
    constructor Skeletal[a : R.Ty] : Int * L.Lambda.Term * Int -> Skeleton(a)

#! The skeleton of a single word whose type has the given arity.
export define word[a : R.Ty](arity : Int) : Skeleton(a) !{} =
    return Skeletal(1, L.Lambda.Term.var(0), arity)

export define skeleton_term[a : R.Ty](s : Skeleton(a)) : L.Lambda.Term !{} =
    let Skeletal(_, t, _) = s
    return t

define width[a : R.Ty](s : Skeleton(a)) : Int !{} =
    let Skeletal(n, _, _) = s
    return n

define arity_of[a : R.Ty](s : Skeleton(a)) : Int !{} =
    let Skeletal(_, _, k) = s
    return k

#! The term of the right skeleton, shifted past the words of the left one.
define after[a : R.Ty, b : R.Ty](left : Skeleton(a), right : Skeleton(b)) : L.Lambda.Term !{} =
    let m <- width[a](left)
    let Skeletal(_, t, _) = right
    L.Lambda.Term.shift(t, 0, m)
```

## Binary operations

Every binary operation shifts the right term, applies the
[term builder](readings.qvr.md#term-builders) of the rule to the two terms
in the order that the rule's reading takes them, and adds the widths. The
arity of the result follows from its type. Application removes one argument
from the functor. Composition of degree $n$ keeps the $n$ arguments of the
secondary functor and the arguments of the primary functor's result, so its
arity is that of the primary functor plus $n - 1$. Substitution removes the
argument it supplies, and D keeps the arity of the primary functor.

```qvr
define joined[a : R.Ty, b : R.Ty, c : R.Ty](left : Skeleton(a), right : Skeleton(b), t : L.Lambda.Term, arity : Int) : Skeleton(c) !{} =
    let m <- width[a](left)
    let n <- width[b](right)
    return Skeletal(m + n, t, arity)

export define forward_apply[a : R.Ty, b : R.Ty](f : Skeleton(R.Arrow(a, b)), y : Skeleton(a)) : Skeleton(b) !{} =
    let p <- skeleton_term[R.Arrow(a, b)](f)
    let s <- after[R.Arrow(a, b), a](f, y)
    let k <- arity_of[R.Arrow(a, b)](f)
    joined[R.Arrow(a, b), a, b](f, y, L.App(p, s), k - 1)

export define backward_apply[a : R.Ty, b : R.Ty](y : Skeleton(a), f : Skeleton(R.Arrow(a, b))) : Skeleton(b) !{} =
    let s <- skeleton_term[a](y)
    let p <- after[a, R.Arrow(a, b)](y, f)
    let k <- arity_of[R.Arrow(a, b)](f)
    joined[a, R.Arrow(a, b), b](y, f, L.App(p, s), k - 1)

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
define forward_by[c : R.Ty, d : R.Ty, e : R.Ty](f : Skeleton(c), g : Skeleton(d), k : R.Degree, added : Int, builder : SkeletonBuilder) : Skeleton(e) !{} =
    let p <- skeleton_term[c](f)
    let s <- after[c, d](f, g)
    let t <- build_term(builder, k, p, s)
    let arity <- arity_of[c](f)
    joined[c, d, e](f, g, t, arity + added)

# The secondary functor g precedes the primary f.
define backward_by[c : R.Ty, d : R.Ty, e : R.Ty](g : Skeleton(d), f : Skeleton(c), k : R.Degree, added : Int, builder : SkeletonBuilder) : Skeleton(e) !{} =
    let s <- skeleton_term[d](g)
    let p <- after[d, c](g, f)
    let t <- build_term(builder, k, p, s)
    let arity <- arity_of[c](f)
    joined[d, c, e](g, f, t, arity + added)

export define forward_compose_1[a : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c)), g : Skeleton(R.Arrow(a, b))) : Skeleton(R.Arrow(a, c)) !{} =
    forward_by[R.Arrow(b, c), R.Arrow(a, b), R.Arrow(a, c)](f, g, R.One, 0, ComposeSkeleton)

export define backward_compose_1[a : R.Ty, b : R.Ty, c : R.Ty](g : Skeleton(R.Arrow(a, b)), f : Skeleton(R.Arrow(b, c))) : Skeleton(R.Arrow(a, c)) !{} =
    backward_by[R.Arrow(b, c), R.Arrow(a, b), R.Arrow(a, c)](g, f, R.One, 0, ComposeSkeleton)

export define forward_compose_2[a1 : R.Ty, a2 : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c)), g : Skeleton(R.Arrow(a2, R.Arrow(a1, b)))) : Skeleton(R.Arrow(a2, R.Arrow(a1, c))) !{} =
    forward_by[R.Arrow(b, c), R.Arrow(a2, R.Arrow(a1, b)), R.Arrow(a2, R.Arrow(a1, c))](f, g, R.Two, 1, ComposeSkeleton)

export define backward_compose_2[a1 : R.Ty, a2 : R.Ty, b : R.Ty, c : R.Ty](g : Skeleton(R.Arrow(a2, R.Arrow(a1, b))), f : Skeleton(R.Arrow(b, c))) : Skeleton(R.Arrow(a2, R.Arrow(a1, c))) !{} =
    backward_by[R.Arrow(b, c), R.Arrow(a2, R.Arrow(a1, b)), R.Arrow(a2, R.Arrow(a1, c))](g, f, R.Two, 1, ComposeSkeleton)

export define forward_compose_3[a1 : R.Ty, a2 : R.Ty, a3 : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c)), g : Skeleton(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, b))))) : Skeleton(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, c)))) !{} =
    forward_by[R.Arrow(b, c), R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, b))), R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, c)))](f, g, R.Three, 2, ComposeSkeleton)

export define backward_compose_3[a1 : R.Ty, a2 : R.Ty, a3 : R.Ty, b : R.Ty, c : R.Ty](g : Skeleton(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, b)))), f : Skeleton(R.Arrow(b, c))) : Skeleton(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, c)))) !{} =
    backward_by[R.Arrow(b, c), R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, b))), R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, c)))](g, f, R.Three, 2, ComposeSkeleton)

export define forward_substitute[z : R.Ty, y : R.Ty, r : R.Ty](f : Skeleton(R.Arrow(z, R.Arrow(y, r))), g : Skeleton(R.Arrow(z, y))) : Skeleton(R.Arrow(z, r)) !{} =
    forward_by[R.Arrow(z, R.Arrow(y, r)), R.Arrow(z, y), R.Arrow(z, r)](f, g, R.One, -1, SubstituteSkeleton)

export define backward_substitute[z : R.Ty, y : R.Ty, r : R.Ty](g : Skeleton(R.Arrow(z, y)), f : Skeleton(R.Arrow(z, R.Arrow(y, r)))) : Skeleton(R.Arrow(z, r)) !{} =
    backward_by[R.Arrow(z, R.Arrow(y, r)), R.Arrow(z, y), R.Arrow(z, r)](g, f, R.One, -1, SubstituteSkeleton)

export define forward_distribute_1[z : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](f : Skeleton(R.Arrow(R.Arrow(z, y), r)), g : Skeleton(R.Arrow(w, y))) : Skeleton(R.Arrow(R.Arrow(z, w), r)) !{} =
    forward_by[R.Arrow(R.Arrow(z, y), r), R.Arrow(w, y), R.Arrow(R.Arrow(z, w), r)](f, g, R.One, 0, DistributeSkeleton)

export define backward_distribute_1[z : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](g : Skeleton(R.Arrow(w, y)), f : Skeleton(R.Arrow(R.Arrow(z, y), r))) : Skeleton(R.Arrow(R.Arrow(z, w), r)) !{} =
    backward_by[R.Arrow(R.Arrow(z, y), r), R.Arrow(w, y), R.Arrow(R.Arrow(z, w), r)](g, f, R.One, 0, DistributeSkeleton)

export define forward_distribute_2[z1 : R.Ty, z2 : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](f : Skeleton(R.Arrow(R.Arrow(z2, R.Arrow(z1, y)), r)), g : Skeleton(R.Arrow(w, y))) : Skeleton(R.Arrow(R.Arrow(z2, R.Arrow(z1, w)), r)) !{} =
    forward_by[R.Arrow(R.Arrow(z2, R.Arrow(z1, y)), r), R.Arrow(w, y), R.Arrow(R.Arrow(z2, R.Arrow(z1, w)), r)](f, g, R.Two, 0, DistributeSkeleton)

export define backward_distribute_2[z1 : R.Ty, z2 : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](g : Skeleton(R.Arrow(w, y)), f : Skeleton(R.Arrow(R.Arrow(z2, R.Arrow(z1, y)), r))) : Skeleton(R.Arrow(R.Arrow(z2, R.Arrow(z1, w)), r)) !{} =
    backward_by[R.Arrow(R.Arrow(z2, R.Arrow(z1, y)), r), R.Arrow(w, y), R.Arrow(R.Arrow(z2, R.Arrow(z1, w)), r)](g, f, R.Two, 0, DistributeSkeleton)

export define forward_distribute_3[z1 : R.Ty, z2 : R.Ty, z3 : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](f : Skeleton(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), r)), g : Skeleton(R.Arrow(w, y))) : Skeleton(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))), r)) !{} =
    forward_by[R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), r), R.Arrow(w, y), R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))), r)](f, g, R.Three, 0, DistributeSkeleton)

export define backward_distribute_3[z1 : R.Ty, z2 : R.Ty, z3 : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](g : Skeleton(R.Arrow(w, y)), f : Skeleton(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), r))) : Skeleton(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))), r)) !{} =
    backward_by[R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), r), R.Arrow(w, y), R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))), r)](g, f, R.Three, 0, DistributeSkeleton)
```

## Raising, coordination and punctuation

Raising keeps the width and gives the raised term an arity one more than
that of its target. The coordinator of a ternary coordination stands between
its conjuncts. Its skeleton is the variable $x_0$ of width one, and the
operation replaces it with $\Phi_n(x_0)$ for the arity $n$ of the conjuncts
before shifting it and the right conjunct past the words to their left. In
the binary analysis, the coordinator and the right conjunct form a function
of the left conjunct, which ordinary application then completes. A
punctuation mark counts as a word, so that positions in the skeleton remain
positions in the string, but it contributes nothing to the term.

```qvr
export define raise[a : R.Ty, t : R.Ty](m : Skeleton(R.Raising(a, t))) : Skeleton(R.Arrow(R.Arrow(a, t), t)) !{} =
    let Skeletal(n, s, k) = m
    let r <- R.raised(s)
    return Skeletal(n, r, k + 1)

export define coordinate[a : R.Ty](f : Skeleton(a), c : Skeleton(R.Conjunction), g : Skeleton(a)) : Skeleton(a) !{} =
    let Skeletal(m, p, k) = f
    let Skeletal(j, op, _) = c
    let Skeletal(n, s, _) = g
    let lifted <- T.conjunction(k, op)
    let middle <- L.Lambda.Term.shift(lifted, 0, m)
    let right <- L.Lambda.Term.shift(s, 0, m + j)
    return Skeletal(m + j + n, L.App(L.App(middle, p), right), k)

export define mark_conjunct[a : R.Ty](c : Skeleton(R.Conjunction), g : Skeleton(a)) : Skeleton(R.Arrow(a, a)) !{} =
    let Skeletal(j, op, _) = c
    let Skeletal(n, s, k) = g
    let lifted <- T.conjunction(k, op)
    let right <- L.Lambda.Term.shift(s, 0, j + 1)
    let operator <- L.Lambda.Term.shift(lifted, 0, 1)
    return Skeletal(j + n, L.Lam(L.App(L.App(operator, L.Lambda.Term.var(0)), right)), k + 1)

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

In `mark_conjunct`, the pending function binds the left conjunct, which
precedes the coordinator. Its variable is thus the innermost binder, and
the coordinator and the right conjunct are shifted past it as well as, for
the conjunct, past the coordinator's own width. The application in
`finish_conjunction` then shifts the pending function past the words of the
left conjunct, which places every variable at its position in the string.

The [reading examples](examples/readings.qvr.md#dependencies-of-every-proof)
attach these operations to a grammar and read the dependencies of every
proof of a sentence with [`dependencies`](dependencies.qvr.md#reading-the-dependencies-off-a-normal-form).

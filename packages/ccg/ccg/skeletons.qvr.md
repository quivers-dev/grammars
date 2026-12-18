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

The difficulty is that an interpretation assigns a lexical entry its value
without knowing where the word occurs. We therefore give each word the
variable $x_0$ and let a skeleton record its *width*, the number of words it
spans. When two skeletons combine, the variables of the right operand are
shifted by the width of the left one. Since a skeleton over $[i, j)$ uses
the variables $x_0 \ldots x_{j-i-1}$ in surface order, the skeleton of a
whole sentence uses $x_i$ for the word at position $i$. Coordination
follows the [pointwise interpretation](dependencies.qvr.md#coordination),
whose arity is read from the semantic type of the conjuncts. A skeleton
thus also carries a `Shape`, a value that mirrors the type index and from
which the arity can be computed.

## Shapes and skeletons

```qvr
import ccg.readings as R
import ccg.dependencies as T
import std.syntax.lambda as L

#! A value that mirrors the semantic type t. Its constructors correspond
#! one to one to those of R.Ty.
export family Shape(t : R.Ty) : Type
    constructor EntityShape : Shape(R.Entity)
    constructor TruthShape : Shape(R.Truth)
    constructor ConjunctionShape : Shape(R.Conjunction)
    constructor MarkShape : Shape(R.Mark)
    constructor ArrowShape[a : R.Ty, b : R.Ty] : Shape(a) * Shape(b) -> Shape(R.Arrow(a, b))
    constructor RaisingShape[a : R.Ty, b : R.Ty] : Shape(a) * Shape(b) -> Shape(R.Raising(a, b))

#! A skeleton of type t: the width of its span, the term with one free
#! variable per word, and the shape of t.
export family Skeleton(t : R.Ty) : Type
    constructor Skeletal[a : R.Ty] : Int * L.Lambda.Term * Shape(a) -> Skeleton(a)

#! The skeleton of a single word of type a.
export define word[a : R.Ty](shape : Shape(a)) : Skeleton(a) !{} =
    return Skeletal(1, L.Lambda.Term.var(0), shape)

export define skeleton_term[a : R.Ty](s : Skeleton(a)) : L.Lambda.Term !{} =
    let Skeletal(_, t, _) = s
    return t

#! The number of arguments a function of this shape takes before it returns
#! a value of base type.
export define arity[a : R.Ty](s : Shape(a)) : Int !{} =
    case s motive (b : R.Ty) => Int
        ArrowShape[p, q](_, r) =>
            let rest <- arity[q](r)
            return rest + 1
        _ =>
            return 0

define domain[a : R.Ty, b : R.Ty](s : Shape(R.Arrow(a, b))) : Shape(a) !{} =
    let ArrowShape(d, _) = s
    return d

define codomain[a : R.Ty, b : R.Ty](s : Shape(R.Arrow(a, b))) : Shape(b) !{} =
    let ArrowShape(_, c) = s
    return c
```

`arity` descends the shape, which is a value of a recursive family. Its
recursion follows the structure of the semantic type and terminates with it.

## Aligning two skeletons

Every binary operation shifts the right term by the width of the left one,
applies the corresponding [typed operation](readings.qvr.md) to the two
terms, and adds the widths. The shape of the result is assembled from the
shapes of the premises in the same way that the result type is assembled
from theirs.

```qvr
#! The right term, shifted past the words of the left skeleton.
define after[a : R.Ty, b : R.Ty](left : Skeleton(a), right : Skeleton(b)) : L.Lambda.Term !{} =
    let Skeletal(m, _, _) = left
    let Skeletal(_, t, _) = right
    L.Lambda.Term.shift(t, 0, m)

define total[a : R.Ty, b : R.Ty](left : Skeleton(a), right : Skeleton(b)) : Int !{} =
    let Skeletal(m, _, _) = left
    let Skeletal(n, _, _) = right
    return m + n

export define forward_apply[a : R.Ty, b : R.Ty](f : Skeleton(R.Arrow(a, b)), y : Skeleton(a)) : Skeleton(b) !{} =
    let Skeletal(_, p, shape) = f
    let s <- after[R.Arrow(a, b), a](f, y)
    let n <- total[R.Arrow(a, b), a](f, y)
    let out <- codomain[a, b](shape)
    let r <- R.forward_apply[a, b](R.Read(p), R.Read(s))
    let R.Read(t) = r
    return Skeletal(n, t, out)

export define backward_apply[a : R.Ty, b : R.Ty](y : Skeleton(a), f : Skeleton(R.Arrow(a, b))) : Skeleton(b) !{} =
    let Skeletal(_, s, _) = y
    let Skeletal(_, _, shape) = f
    let p <- after[a, R.Arrow(a, b)](y, f)
    let n <- total[a, R.Arrow(a, b)](y, f)
    let out <- codomain[a, b](shape)
    let r <- R.backward_apply[a, b](R.Read(s), R.Read(p))
    let R.Read(t) = r
    return Skeletal(n, t, out)

export define forward_compose_1[a : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c)), g : Skeleton(R.Arrow(a, b))) : Skeleton(R.Arrow(a, c)) !{} =
    let Skeletal(_, p, fs) = f
    let Skeletal(_, _, gs) = g
    let s <- after[R.Arrow(b, c), R.Arrow(a, b)](f, g)
    let n <- total[R.Arrow(b, c), R.Arrow(a, b)](f, g)
    let sa <- domain[a, b](gs)
    let sc <- codomain[b, c](fs)
    let r <- R.forward_compose_1[a, b, c](R.Read(p), R.Read(s))
    let R.Read(t) = r
    return Skeletal(n, t, ArrowShape(sa, sc))

export define backward_compose_1[a : R.Ty, b : R.Ty, c : R.Ty](g : Skeleton(R.Arrow(a, b)), f : Skeleton(R.Arrow(b, c))) : Skeleton(R.Arrow(a, c)) !{} =
    let Skeletal(_, s, gs) = g
    let Skeletal(_, _, fs) = f
    let p <- after[R.Arrow(a, b), R.Arrow(b, c)](g, f)
    let n <- total[R.Arrow(a, b), R.Arrow(b, c)](g, f)
    let sa <- domain[a, b](gs)
    let sc <- codomain[b, c](fs)
    let r <- R.backward_compose_1[a, b, c](R.Read(s), R.Read(p))
    let R.Read(t) = r
    return Skeletal(n, t, ArrowShape(sa, sc))

export define raise[a : R.Ty, t : R.Ty](m : Skeleton(R.Raising(a, t))) : Skeleton(R.Arrow(R.Arrow(a, t), t)) !{} =
    let Skeletal(n, s, shape) = m
    let RaisingShape(sa, st) = shape
    let r <- R.raise[a, t](R.Read(s))
    let R.Read(u) = r
    return Skeletal(n, u, ArrowShape(ArrowShape(sa, st), st))
```

## Composition at higher degrees, substitution and D

The remaining binary rules follow the same pattern. Each operation takes the
shapes of the arguments that the result keeps from the secondary premise
and the shape of the result from the primary one.

```qvr
export define forward_compose_2[a1 : R.Ty, a2 : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c)), g : Skeleton(R.Arrow(a2, R.Arrow(a1, b)))) : Skeleton(R.Arrow(a2, R.Arrow(a1, c))) !{} =
    let Skeletal(_, p, fs) = f
    let Skeletal(_, _, gs) = g
    let s <- after[R.Arrow(b, c), R.Arrow(a2, R.Arrow(a1, b))](f, g)
    let n <- total[R.Arrow(b, c), R.Arrow(a2, R.Arrow(a1, b))](f, g)
    let s2 <- domain[a2, R.Arrow(a1, b)](gs)
    let inner <- codomain[a2, R.Arrow(a1, b)](gs)
    let s1 <- domain[a1, b](inner)
    let sc <- codomain[b, c](fs)
    let t <- R.composed(R.Two, p, s)
    return Skeletal(n, t, ArrowShape(s2, ArrowShape(s1, sc)))

export define backward_compose_2[a1 : R.Ty, a2 : R.Ty, b : R.Ty, c : R.Ty](g : Skeleton(R.Arrow(a2, R.Arrow(a1, b))), f : Skeleton(R.Arrow(b, c))) : Skeleton(R.Arrow(a2, R.Arrow(a1, c))) !{} =
    let Skeletal(_, s, gs) = g
    let Skeletal(_, _, fs) = f
    let p <- after[R.Arrow(a2, R.Arrow(a1, b)), R.Arrow(b, c)](g, f)
    let n <- total[R.Arrow(a2, R.Arrow(a1, b)), R.Arrow(b, c)](g, f)
    let s2 <- domain[a2, R.Arrow(a1, b)](gs)
    let inner <- codomain[a2, R.Arrow(a1, b)](gs)
    let s1 <- domain[a1, b](inner)
    let sc <- codomain[b, c](fs)
    let t <- R.composed(R.Two, p, s)
    return Skeletal(n, t, ArrowShape(s2, ArrowShape(s1, sc)))

export define forward_substitute[z : R.Ty, y : R.Ty, r : R.Ty](f : Skeleton(R.Arrow(z, R.Arrow(y, r))), g : Skeleton(R.Arrow(z, y))) : Skeleton(R.Arrow(z, r)) !{} =
    let Skeletal(_, p, fs) = f
    let s <- after[R.Arrow(z, R.Arrow(y, r)), R.Arrow(z, y)](f, g)
    let n <- total[R.Arrow(z, R.Arrow(y, r)), R.Arrow(z, y)](f, g)
    let sz <- domain[z, R.Arrow(y, r)](fs)
    let rest <- codomain[z, R.Arrow(y, r)](fs)
    let sr <- codomain[y, r](rest)
    let t <- R.shared(p, s)
    return Skeletal(n, t, ArrowShape(sz, sr))

export define backward_substitute[z : R.Ty, y : R.Ty, r : R.Ty](g : Skeleton(R.Arrow(z, y)), f : Skeleton(R.Arrow(z, R.Arrow(y, r)))) : Skeleton(R.Arrow(z, r)) !{} =
    let Skeletal(_, s, _) = g
    let Skeletal(_, _, fs) = f
    let p <- after[R.Arrow(z, y), R.Arrow(z, R.Arrow(y, r))](g, f)
    let n <- total[R.Arrow(z, y), R.Arrow(z, R.Arrow(y, r))](g, f)
    let sz <- domain[z, R.Arrow(y, r)](fs)
    let rest <- codomain[z, R.Arrow(y, r)](fs)
    let sr <- codomain[y, r](rest)
    let t <- R.shared(p, s)
    return Skeletal(n, t, ArrowShape(sz, sr))

export define forward_distribute_1[z : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](f : Skeleton(R.Arrow(R.Arrow(z, y), r)), g : Skeleton(R.Arrow(w, y))) : Skeleton(R.Arrow(R.Arrow(z, w), r)) !{} =
    let Skeletal(_, p, fs) = f
    let Skeletal(_, _, gs) = g
    let s <- after[R.Arrow(R.Arrow(z, y), r), R.Arrow(w, y)](f, g)
    let n <- total[R.Arrow(R.Arrow(z, y), r), R.Arrow(w, y)](f, g)
    let embedded <- domain[R.Arrow(z, y), r](fs)
    let sz <- domain[z, y](embedded)
    let sr <- codomain[R.Arrow(z, y), r](fs)
    let sw <- domain[w, y](gs)
    let t <- R.lifted(R.One, p, s)
    return Skeletal(n, t, ArrowShape(ArrowShape(sz, sw), sr))

export define backward_distribute_1[z : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](g : Skeleton(R.Arrow(w, y)), f : Skeleton(R.Arrow(R.Arrow(z, y), r))) : Skeleton(R.Arrow(R.Arrow(z, w), r)) !{} =
    let Skeletal(_, s, gs) = g
    let Skeletal(_, _, fs) = f
    let p <- after[R.Arrow(w, y), R.Arrow(R.Arrow(z, y), r)](g, f)
    let n <- total[R.Arrow(w, y), R.Arrow(R.Arrow(z, y), r)](g, f)
    let embedded <- domain[R.Arrow(z, y), r](fs)
    let sz <- domain[z, y](embedded)
    let sr <- codomain[R.Arrow(z, y), r](fs)
    let sw <- domain[w, y](gs)
    let t <- R.lifted(R.One, p, s)
    return Skeletal(n, t, ArrowShape(ArrowShape(sz, sw), sr))
```

Composition of degree three and D of degrees two and three have the same
form with one or two more arguments carried over. A grammar that uses them
adds the corresponding operations in the same way; the
[typed readings](readings.qvr.md#substitution-and-d) already provide the
terms.

## Pointwise coordination

The coordinator of a ternary coordination stands between its conjuncts.
Its skeleton is the variable $x_0$ of width one, and the operation replaces
it with $\Phi_n(x_0)$ for the arity $n$ of the conjuncts before shifting it
and the right conjunct past the words to their left.

```qvr
export define coordinate[a : R.Ty](f : Skeleton(a), c : Skeleton(R.Conjunction), g : Skeleton(a)) : Skeleton(a) !{} =
    let Skeletal(m, p, shape) = f
    let Skeletal(k, op, _) = c
    let Skeletal(n, s, _) = g
    let arguments <- arity[a](shape)
    let lifted <- T.conjunction(arguments, op)
    let middle <- L.Lambda.Term.shift(lifted, 0, m)
    let right <- L.Lambda.Term.shift(s, 0, m + k)
    return Skeletal(m + k + n, L.App(L.App(middle, p), right), shape)
```

The [reading examples](examples/readings.qvr.md#dependencies-of-every-proof)
attach these operations to a grammar and read the dependencies of every
proof of a sentence with [`dependencies`](dependencies.qvr.md#reading-the-dependencies-off-a-normal-form).

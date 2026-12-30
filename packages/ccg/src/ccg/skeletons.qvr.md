---
title: "Skeletons of every proof"
description: "Interprets each proof that a chart finds with one variable per word, so that the dependency relation can be read off all proofs of a sentence."
---

A chart finds proofs without reporting which word fills which argument position in each. The [dependency relation](dependencies.qvr.md) is defined on the *skeleton* of a proof, that is, the term obtained by letting the free variable $x_i$ stand for the meaning of the word at position $i$. A [given proof](analysis.qvr.md) gets its skeleton by replacing the lexical meanings before replay. For the proofs that a chart finds, this module assigns the skeleton through a checked interpretation, as the [typed readings](readings.qvr.md) assign meanings.

A skeleton is thus the [reading](readings.qvr.md) of a proof whose lexical meanings are variables, and the operation on skeletons for a rule applies the operation on readings for that rule to the readings of its premises. The two interpretations differ in their lexical entries and in coordination. In an `interpret` declaration, the operation for a lexical entry takes the endpoints of the word's span as static arguments, so the entry of a word that begins at position $i$ receives the variable $x_i$, and the skeleton of any span uses the variables of the words in it.

Coordination follows the [pointwise interpretation](dependencies.qvr.md#coordination) $\Phi_n$, whose index $n$ is the number of arguments the conjuncts take. To determine that index, a skeleton also records the *arity* of its semantic type, which is the number of arrows on the right spine of the type, so that $e \to (e \to t)$ has arity two. Each operation computes the arity of its result from the arities of its premises, and each lexical entry provides evidence of its own.

## Skeletons

A `Skeleton(t)` is a pair of a reading and an arity, both indexed by a semantic type `t` of [`ccg.readings`](readings.qvr.md#semantic-types-and-readings). The type index is checked by the compiler, as it is for a reading. The arity is a value of the family `Arity(t)`, which has exactly one member for each type `t`, and `count` is the fold of that value to an integer.

The grammar records the arity with each lexical entry through `word`, and the type checker rejects an entry whose evidence does not fit its type, so a lexical entry cannot select the wrong $\Phi_n$ under coordination. For a raising marker of type `Raising(a, t)`, the evidence is `RaisingArity` applied to the evidence for the target `t`.

`word(position, arity)` builds the skeleton of the word at a position, whose reading is the free variable with that index, and `skeleton_term` returns the term of a skeleton.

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

#! A skeleton of type t: the reading of a proof whose word at position i means
#! the free variable with index i, and the arity of t.
export family Skeleton(t : R.Ty) : Type
    constructor Skeletal[a : R.Ty] : R.Reading(a), Arity(a) -> Skeleton(a)

#! The skeleton of the word at a position, given the arity of its type.
export define word[a : R.Ty](position : Int, arity : Arity(a)) : Skeleton(a) !{} =
    return Skeletal(R.Read(L.Lambda.Term.var(position)), arity)

export define skeleton_term[a : R.Ty](s : Skeleton(a)) : L.Lambda.Term !{} =
    let Skeletal(R.Read(t), _) = s
    return t
```

## Binary operations

Every binary operation applies the operation on readings for its rule to the readings of its premises. The arity of the result follows from its type, as the table below shows for a primary functor of arity $k$. Since each operation must build evidence for the type of its result, the type checker enforces the table.

| Rule | Arity of the result |
| --- | --- |
| Application | $k - 1$ |
| Composition of degree $n$ | $k + n - 1$ |
| Substitution | $k - 1$ |
| D | $k$ |

Application removes one argument from the functor. Composition of degree $n$ keeps the $n$ arguments of the secondary functor and the arguments of the primary functor's result. Substitution removes the argument it provides, and D replaces the argument of the primary functor with another, which leaves the right spine unchanged.

The operations below have the type signatures of the corresponding operations on readings, and a backward operation is the forward one with its premises exchanged.

```qvr
export define forward_apply[a : R.Ty, b : R.Ty](f : Skeleton(R.Arrow(a, b)), g : Skeleton(a)) : Skeleton(b) !{} =
    let Skeletal(p, ArrowArity(k)) = f
    let Skeletal(s, _) = g
    let reading <- R.forward_apply[a, b](p, s)
    return Skeletal(reading, k)

export define backward_apply[a : R.Ty, b : R.Ty](g : Skeleton(a), f : Skeleton(R.Arrow(a, b))) : Skeleton(b) !{} =
    forward_apply[a, b](f, g)

export define forward_compose_1[a : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c)), g : Skeleton(R.Arrow(a, b))) : Skeleton(R.Arrow(a, c)) !{} =
    let Skeletal(p, ArrowArity(k)) = f
    let Skeletal(s, _) = g
    let reading <- R.forward_compose_1[a, b, c](p, s)
    return Skeletal(reading, ArrowArity(k))

export define backward_compose_1[a : R.Ty, b : R.Ty, c : R.Ty](g : Skeleton(R.Arrow(a, b)), f : Skeleton(R.Arrow(b, c))) : Skeleton(R.Arrow(a, c)) !{} =
    forward_compose_1[a, b, c](f, g)

export define forward_compose_2[a1 : R.Ty, a2 : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c)), g : Skeleton(R.Arrow(a2, R.Arrow(a1, b)))) : Skeleton(R.Arrow(a2, R.Arrow(a1, c))) !{} =
    let Skeletal(p, ArrowArity(k)) = f
    let Skeletal(s, _) = g
    let reading <- R.forward_compose_2[a1, a2, b, c](p, s)
    return Skeletal(reading, ArrowArity(ArrowArity(k)))

export define backward_compose_2[a1 : R.Ty, a2 : R.Ty, b : R.Ty, c : R.Ty](g : Skeleton(R.Arrow(a2, R.Arrow(a1, b))), f : Skeleton(R.Arrow(b, c))) : Skeleton(R.Arrow(a2, R.Arrow(a1, c))) !{} =
    forward_compose_2[a1, a2, b, c](f, g)

export define forward_compose_3[a1 : R.Ty, a2 : R.Ty, a3 : R.Ty, b : R.Ty, c : R.Ty](f : Skeleton(R.Arrow(b, c)), g : Skeleton(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, b))))) : Skeleton(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, c)))) !{} =
    let Skeletal(p, ArrowArity(k)) = f
    let Skeletal(s, _) = g
    let reading <- R.forward_compose_3[a1, a2, a3, b, c](p, s)
    return Skeletal(reading, ArrowArity(ArrowArity(ArrowArity(k))))

export define backward_compose_3[a1 : R.Ty, a2 : R.Ty, a3 : R.Ty, b : R.Ty, c : R.Ty](g : Skeleton(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, b)))), f : Skeleton(R.Arrow(b, c))) : Skeleton(R.Arrow(a3, R.Arrow(a2, R.Arrow(a1, c)))) !{} =
    forward_compose_3[a1, a2, a3, b, c](f, g)

export define forward_substitute[z : R.Ty, y : R.Ty, r : R.Ty](f : Skeleton(R.Arrow(z, R.Arrow(y, r))), g : Skeleton(R.Arrow(z, y))) : Skeleton(R.Arrow(z, r)) !{} =
    let Skeletal(p, ArrowArity(ArrowArity(k))) = f
    let Skeletal(s, _) = g
    let reading <- R.forward_substitute[z, y, r](p, s)
    return Skeletal(reading, ArrowArity(k))

export define backward_substitute[z : R.Ty, y : R.Ty, r : R.Ty](g : Skeleton(R.Arrow(z, y)), f : Skeleton(R.Arrow(z, R.Arrow(y, r)))) : Skeleton(R.Arrow(z, r)) !{} =
    forward_substitute[z, y, r](f, g)

export define forward_distribute_1[z : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](f : Skeleton(R.Arrow(R.Arrow(z, y), r)), g : Skeleton(R.Arrow(w, y))) : Skeleton(R.Arrow(R.Arrow(z, w), r)) !{} =
    let Skeletal(p, ArrowArity(k)) = f
    let Skeletal(s, _) = g
    let reading <- R.forward_distribute_1[z, y, r, w](p, s)
    return Skeletal(reading, ArrowArity(k))

export define backward_distribute_1[z : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](g : Skeleton(R.Arrow(w, y)), f : Skeleton(R.Arrow(R.Arrow(z, y), r))) : Skeleton(R.Arrow(R.Arrow(z, w), r)) !{} =
    forward_distribute_1[z, y, r, w](f, g)

export define forward_distribute_2[z1 : R.Ty, z2 : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](f : Skeleton(R.Arrow(R.Arrow(z2, R.Arrow(z1, y)), r)), g : Skeleton(R.Arrow(w, y))) : Skeleton(R.Arrow(R.Arrow(z2, R.Arrow(z1, w)), r)) !{} =
    let Skeletal(p, ArrowArity(k)) = f
    let Skeletal(s, _) = g
    let reading <- R.forward_distribute_2[z1, z2, y, r, w](p, s)
    return Skeletal(reading, ArrowArity(k))

export define backward_distribute_2[z1 : R.Ty, z2 : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](g : Skeleton(R.Arrow(w, y)), f : Skeleton(R.Arrow(R.Arrow(z2, R.Arrow(z1, y)), r))) : Skeleton(R.Arrow(R.Arrow(z2, R.Arrow(z1, w)), r)) !{} =
    forward_distribute_2[z1, z2, y, r, w](f, g)

export define forward_distribute_3[z1 : R.Ty, z2 : R.Ty, z3 : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](f : Skeleton(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), r)), g : Skeleton(R.Arrow(w, y))) : Skeleton(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))), r)) !{} =
    let Skeletal(p, ArrowArity(k)) = f
    let Skeletal(s, _) = g
    let reading <- R.forward_distribute_3[z1, z2, z3, y, r, w](p, s)
    return Skeletal(reading, ArrowArity(k))

export define backward_distribute_3[z1 : R.Ty, z2 : R.Ty, z3 : R.Ty, y : R.Ty, r : R.Ty, w : R.Ty](g : Skeleton(R.Arrow(w, y)), f : Skeleton(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, y))), r))) : Skeleton(R.Arrow(R.Arrow(z3, R.Arrow(z2, R.Arrow(z1, w))), r)) !{} =
    forward_distribute_3[z1, z2, z3, y, r, w](f, g)
```

## Raising, coordination and punctuation

`raise` gives the raised reading an arity one more than that of its target. `coordinate` replaces the coordinator's term $c$ with $\Phi_n(c)$, for $n$ the arity of the left conjunct, before it applies the operation on readings for the ternary rule. The private `pointwise_over` builds $\Phi_n(c)$ with [`conjunction`](dependencies.qvr.md#coordination) from the evidence of that arity.

In the binary analysis, `mark_conjunct` replaces the coordinator's term in the same way, for $n$ the arity of the right conjunct, and forms a function of the left conjunct from the result and the right conjunct. `finish_conjunction` completes that function by backward application. A punctuation mark is a word and occupies a position, but `initial` and `final` discard its skeleton.

```qvr
export define raise[a : R.Ty, t : R.Ty](m : Skeleton(R.Raising(a, t))) : Skeleton(R.Arrow(R.Arrow(a, t), t)) !{} =
    let Skeletal(s, RaisingArity(target)) = m
    let reading <- R.raise[a, t](s)
    return Skeletal(reading, ArrowArity(target))

#! The coordinator interpreted pointwise over conjuncts of arity k.
define pointwise_over[a : R.Ty](k : Arity(a), c : R.Reading(R.Conjunction)) : R.Reading(R.Conjunction) !{} =
    let R.Read(op) = c
    let n <- count[a](k)
    let slots <- D.range(0, n)
    let lifted <- T.conjunction[Int](slots, op)
    return R.Read(lifted)

export define coordinate[a : R.Ty](f : Skeleton(a), c : Skeleton(R.Conjunction), g : Skeleton(a)) : Skeleton(a) !{} =
    let Skeletal(p, k) = f
    let Skeletal(op, _) = c
    let Skeletal(s, _) = g
    let lifted <- pointwise_over[a](k, op)
    let reading <- R.coordinate[a](p, lifted, s)
    return Skeletal(reading, k)

export define mark_conjunct[a : R.Ty](c : Skeleton(R.Conjunction), g : Skeleton(a)) : Skeleton(R.Arrow(a, a)) !{} =
    let Skeletal(op, _) = c
    let Skeletal(s, k) = g
    let lifted <- pointwise_over[a](k, op)
    let reading <- R.mark_conjunct[a](lifted, s)
    return Skeletal(reading, ArrowArity(k))

export define finish_conjunction[a : R.Ty](f : Skeleton(a), pending : Skeleton(R.Arrow(a, a))) : Skeleton(a) !{} =
    backward_apply[a, a](f, pending)

export define initial[a : R.Ty](mark : Skeleton(R.Mark), y : Skeleton(a)) : Skeleton(a) !{} =
    return y

export define final[a : R.Ty](y : Skeleton(a), mark : Skeleton(R.Mark)) : Skeleton(a) !{} =
    return y
```

The [reading examples](examples/readings.qvr.md#dependencies-of-every-proof) attach `forward_apply`, `backward_apply`, the two compositions of degree one, `raise` and `coordinate` to a grammar and read the dependencies of the proofs of two sentences with [`dependencies`](dependencies.qvr.md#reading-the-dependencies-off-a-normal-form). The [later examples](examples/readings.qvr.md#substitution-d-punctuation-and-binary-coordination) attach the operations for substitution, D, punctuation and binary coordination to two further grammars. No test in this package attaches composition of degree two or three to a grammar.

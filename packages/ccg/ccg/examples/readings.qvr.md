---
title: "Readings and dependencies of every proof"
description: "Attaches typed readings and skeletons to small grammars and checks the meaning and the dependencies of every proof that the chart finds."
---

The [typed readings](../readings.qvr.md) and the
[skeletons](../skeletons.qvr.md) are interpretations of proofs, and so a
grammar gets them by declaring an index map and an `interpret` block. Each
example below parses one sentence with `parse_proofs`, which returns every
proof up to a limit together with its interpretation, and checks that all
of them agree on what the sentence means or on which word fills which
argument. Spurious ambiguity shows up as several proofs with the same
normal form.

## A raised subject

*Jo likes Mo* has three proofs in a grammar with application, forward and
backward composition of degree one, and a lexical entry that lets *Jo*
raise: two applications, the raised subject applied to the verb phrase, and
the raised subject composed with the verb. The constants are typed: *Jo* and
*Mo* are entities and *likes* is a relation between them.

```qvr
import categorial as C
import ccg.raising as G
import ccg.readings as R
import ccg.skeletons as K
import ccg.dependencies as T
import std.data as D
import std.semiring
import std.syntax.lambda as L

object Token : FinSet 6
object Result : Real 1

deduction Raised[W = std.semiring.LogProb] : Token -> Token [start=S]
    extends C.Application, C.HarmonicComposition[n <= 1], G.TypeRaising
    atoms NP
    lexicon
        "jo" : NP #[entry=jo]
        "jo" : RaiseRight(NP, S) #[entry=jo_raised]
        "likes" : Fwd(Bwd(S, NP), NP) #[entry=likes]
        "mo" : NP #[entry=mo]

index map RaisedTypes : Raised.Term -> R.Ty
    NP => R.Entity
    S => R.Truth
    Fwd(x, y) => R.Arrow(y, x)
    Bwd(x, y) => R.Arrow(y, x)
    RaiseRight(x, t) => R.Raising(x, t)
    RaiseLeft(x, t) => R.Raising(x, t)

define e() : L.Lambda.Type !{} =
    return L.Base("e")

define relation() : L.Lambda.Type !{} =
    return L.Arrow(L.Base("e"), L.Arrow(L.Base("e"), L.Base("t")))

define jo_meaning() : R.Reading(R.Entity) !{} =
    let t <- e()
    return R.Read(L.Const("jo", t))

define jo_raisable() : R.Reading(R.Raising(R.Entity, R.Truth)) !{} =
    let t <- e()
    return R.Read(L.Const("jo", t))

define mo_meaning() : R.Reading(R.Entity) !{} =
    let t <- e()
    return R.Read(L.Const("mo", t))

define likes_meaning() : R.Reading(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))) !{} =
    let t <- relation()
    return R.Read(L.Const("likes", t))

interpret meaning [reindex=RaisedTypes, mapped=t] : Raised -> R.Reading(t)
    rule forward_application = R.forward_apply
    rule backward_application = R.backward_apply
    rule forward_harmonic_1_Fwd = R.forward_compose_1
    rule backward_harmonic_1_Bwd = R.backward_compose_1
    rule raise_forward = R.raise
    rule raise_backward = R.raise
    axiom jo = jo_meaning
    axiom jo_raised = jo_raisable
    axiom likes = likes_meaning
    axiom mo = mo_meaning

define agreeing(rows : meaning.Proofs, want : L.Lambda.Term) : Real !{} =
    case rows
        meaning.proof_end =>
            return 0.0
        meaning.proof_entry[i, j, cat, t](proof, w, tail) =>
            let value <- meaning[i, j, cat, t](proof)
            let m <- R.term[t](value)
            let normal <- L.Lambda.Term.normalize(m)
            let same <- L.Lambda.Term.eq(normal, want)
            let rest <- agreeing(tail, want)
            if same then
                return rest + 1.0
            else
                return rest

program likes_reading : Token -> Result
    let rows = parse_proofs(Raised, sentence, 8, meaning)
    let relation_type <- relation()
    let entity <- e()
    let want = L.App(L.App(L.Const("likes", relation_type), L.Const("mo", entity)), L.Const("jo", entity))
    let n <- agreeing(rows, want)
    return n

test "every proof of jo likes mo means likes mo jo" [numbers=float64] =
    expect likes_reading(sentence=["jo", "likes", "mo"]) == 3.0 within 1e-9
    expect likes_reading(sentence=["likes", "jo", "mo"]) == 0.0 within 1e-9
```

## Dependencies of every proof

The skeleton interpretation of the same grammar gives each word the
variable for its position. Every proof of *Jo likes Mo* then has the
dependencies $\langle 1, 0, 2 \rangle$ and $\langle 1, 1, 0 \rangle$: *Mo*
fills the first argument position of *likes* and *Jo* the second.

```qvr
define entity_word() : K.Skeleton(R.Entity) !{} =
    K.word[R.Entity](K.EntityShape)

define raisable_word() : K.Skeleton(R.Raising(R.Entity, R.Truth)) !{} =
    K.word[R.Raising(R.Entity, R.Truth)](K.RaisingShape(K.EntityShape, K.TruthShape))

define transitive_word() : K.Skeleton(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))) !{} =
    K.word[R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))](K.ArrowShape(K.EntityShape, K.ArrowShape(K.EntityShape, K.TruthShape)))

interpret skeleton [reindex=RaisedTypes, mapped=t] : Raised -> K.Skeleton(t)
    rule forward_application = K.forward_apply
    rule backward_application = K.backward_apply
    rule forward_harmonic_1_Fwd = K.forward_compose_1
    rule backward_harmonic_1_Bwd = K.backward_compose_1
    rule raise_forward = K.raise
    rule raise_backward = K.raise
    axiom jo = entity_word
    axiom jo_raised = raisable_word
    axiom likes = transitive_word
    axiom mo = entity_word

define with_dependencies(rows : skeleton.Proofs, want : D.List[T.Dependency]) : Real !{} =
    case rows
        skeleton.proof_end =>
            return 0.0
        skeleton.proof_entry[i, j, cat, t](proof, w, tail) =>
            let value <- skeleton[i, j, cat, t](proof)
            let m <- K.skeleton_term[t](value)
            let found <- T.dependencies(m)
            let rest <- with_dependencies(tail, want)
            if found == want then
                return rest + 1.0
            else
                return rest

program likes_dependencies : Token -> Result
    let rows = parse_proofs(Raised, sentence, 8, skeleton)
    let want = D.Cons(T.Depends(1, 0, 2), D.Cons(T.Depends(1, 1, 0), D.Nil))
    let n <- with_dependencies(rows, want)
    return n

test "every proof of jo likes mo has the same dependencies" [numbers=float64] =
    expect likes_dependencies(sentence=["jo", "likes", "mo"]) == 3.0 within 1e-9
```

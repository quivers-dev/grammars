---
title: "Readings and dependencies of every proof"
description: "Attaches typed readings and skeletons to small grammars and checks the meaning and the dependencies of the proofs that the chart finds."
---

Do the proofs of a sentence agree on what it means and on which word fills which argument? The [typed readings](../readings.qvr.md) and the [skeletons](../skeletons.qvr.md) are interpretations of proofs, and so a grammar obtains them by declaring an index map and an `interpret` block. Each example below parses one sentence with `parse_proofs`, which returns every proof up to a limit together with its interpretation, and counts the proofs whose interpretation equals an expected value. When a grammar is spuriously ambiguous, several proofs have the same normal form.

## A raised subject

The first grammar has application, forward and backward composition of degree one, and two lexical entries for *Jo*, one of which bears a raising marker. *Jo likes Mo* then has three proofs: (i) two applications; (ii) the raised subject applied to the verb phrase; and (iii) the raised subject composed with the verb and the result applied to the object. The constants are typed, with *Jo* and *Mo* entities and *likes* a relation between entities.

The fence below declares the grammar `Raised`, its index map `RaisedTypes`, and the interpretation `meaning`. The function `agreeing` counts the proofs whose reading normalizes to an expected term, and the program `likes_reading` applies it to the term $\mathit{likes}\ \mathit{mo}\ \mathit{jo}$.

```qvr
import categorial as C
import ccg as H
import ccg.raising as G
import ccg.readings as R
import ccg.skeletons as K
import ccg.dependencies as T
import std.data as D
import std.semiring
import std.syntax.lambda as L

object Token : FinSet 8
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

define expected_reading(relation_type : L.Lambda.Type, entity : L.Lambda.Type) : L.Lambda.Term !{} =
    return L.App(L.App(L.Const("likes", relation_type), L.Const("mo", entity)), L.Const("jo", entity))

program likes_reading : Token -> Result
    let rows = parse_proofs(Raised, sentence, 8, meaning)
    let relation_type <- relation()
    let entity <- e()
    let want <- expected_reading(relation_type, entity)
    let n <- agreeing(rows, want)
    return n

test "every proof of jo likes mo means likes mo jo" [numbers=float64] =
    expect likes_reading(sentence=["jo", "likes", "mo"]) == 3.0 within 1e-9
    expect likes_reading(sentence=["likes", "jo", "mo"]) == 0.0 within 1e-9
```

The test checks that exactly three proofs of *Jo likes Mo* have the expected reading and that the verb-initial order *likes Jo Mo* has none. Since `agreeing` ignores a proof with a different reading, the count shows that the three proofs enumerated above agree, but the test alone would not detect a fourth proof with another reading.

## Dependencies of every proof

The skeleton interpretation of the same grammar gives each word the variable for its position. A [dependency](../dependencies.qvr.md#the-skeleton-of-a-derivation) $\langle i, k, d \rangle$ states that the word at position $d$ heads the argument filling position $k$ of the word at position $i$, with both kinds of position counted from zero. The expected dependencies of *Jo likes Mo* are $\langle 1, 0, 2 \rangle$ and $\langle 1, 1, 0 \rangle$, that is, *Mo* fills the first argument position of *likes* and *Jo* the second.

The fence below declares the interpretation `skeleton`, whose lexical entries state the arity of each word, and a function `with_dependencies` that counts the proofs whose skeleton has a given list of dependencies.

```qvr
define entity_word() : K.Skeleton(R.Entity) !{} =
    K.word[R.Entity](0)

define raisable_word() : K.Skeleton(R.Raising(R.Entity, R.Truth)) !{} =
    K.word[R.Raising(R.Entity, R.Truth)](0)

define transitive_word() : K.Skeleton(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))) !{} =
    K.word[R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))](2)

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
            let same <- D.List.eq[T.Dependency](T.Dependency.eq, found, want)
            let rest <- with_dependencies(tail, want)
            if same then
                return rest + 1.0
            else
                return rest

define expected_dependencies() : D.List[T.Dependency] !{} =
    return D.Cons(T.Depends(1, 0, 2), D.Cons(T.Depends(1, 1, 0), D.Nil))

program likes_dependencies : Token -> Result
    let rows = parse_proofs(Raised, sentence, 8, skeleton)
    let want <- expected_dependencies()
    let n <- with_dependencies(rows, want)
    return n

test "every proof of jo likes mo has the same dependencies" [numbers=float64] =
    expect likes_dependencies(sentence=["jo", "likes", "mo"]) == 3.0 within 1e-9
```

The test checks that three proofs of *Jo likes Mo* have exactly the expected dependencies, under the same limitation as the test of the readings.

## Arguments shared under coordination

In *Jo likes and Mo hates beans*, the two raised subjects compose with their verbs, the coordinator conjoins the two results of category $S/NP$, and *beans* is the argument of the coordinate structure. The skeleton gives the coordinator its pointwise interpretation at arity one, so *beans* fills the object position of both verbs. The expected list also contains the two dependencies of the coordinator on the verbs it conjoins. These are the dependencies that the [analysis of the supplied proof](dependencies.qvr.md#arguments-shared-under-coordination) returns for the same sentence.

The fence below declares the grammar `Shared`, in which both subjects have only the raised entry, and its skeleton interpretation `coordinated`. Unlike the two functions above, `shared_dependencies` subtracts 100 for each proof whose dependencies differ from the expected list.

```qvr
deduction Shared[W = std.semiring.LogProb] : Token -> Token [start=S]
    extends C.Application, C.HarmonicComposition[n <= 1], G.TypeRaising, H.Coordination
    atoms NP
    lexicon
        "jo" : RaiseRight(NP, S) #[entry=jo]
        "mo" : RaiseRight(NP, S) #[entry=mo]
        "likes" : Fwd(Bwd(S, NP), NP) #[entry=likes]
        "hates" : Fwd(Bwd(S, NP), NP) #[entry=hates]
        "and" : Conj #[entry=and]
        "beans" : NP #[entry=beans]

index map SharedTypes : Shared.Term -> R.Ty
    NP => R.Entity
    S => R.Truth
    Conj => R.Conjunction
    Fwd(x, y) => R.Arrow(y, x)
    Bwd(x, y) => R.Arrow(y, x)
    RaiseRight(x, t) => R.Raising(x, t)
    RaiseLeft(x, t) => R.Raising(x, t)

define coordinator_word() : K.Skeleton(R.Conjunction) !{} =
    K.word[R.Conjunction](0)

interpret coordinated [reindex=SharedTypes, mapped=t] : Shared -> K.Skeleton(t)
    rule forward_application = K.forward_apply
    rule backward_application = K.backward_apply
    rule forward_harmonic_1_Fwd = K.forward_compose_1
    rule backward_harmonic_1_Bwd = K.backward_compose_1
    rule raise_forward = K.raise
    rule raise_backward = K.raise
    rule coordinate = K.coordinate
    axiom jo = raisable_word
    axiom mo = raisable_word
    axiom likes = transitive_word
    axiom hates = transitive_word
    axiom and = coordinator_word
    axiom beans = entity_word

define shared_dependencies(rows : coordinated.Proofs, want : D.List[T.Dependency]) : Real !{} =
    case rows
        coordinated.proof_end =>
            return 0.0
        coordinated.proof_entry[i, j, cat, t](proof, w, tail) =>
            let value <- coordinated[i, j, cat, t](proof)
            let m <- K.skeleton_term[t](value)
            let found <- T.dependencies(m)
            let same <- D.List.eq[T.Dependency](T.Dependency.eq, found, want)
            let rest <- shared_dependencies(tail, want)
            if same then
                return rest + 1.0
            else
                return rest - 100.0

define expected_shared_dependencies() : D.List[T.Dependency] !{} =
    let verbs = D.Cons(T.Depends(4, 0, 5), D.Cons(T.Depends(4, 1, 3), D.Nil))
    let coordinator = D.Cons(T.Depends(2, 0, 1), D.Cons(T.Depends(2, 1, 4), verbs))
    return D.Cons(T.Depends(1, 0, 5), D.Cons(T.Depends(1, 1, 0), coordinator))

program right_node_raising : Token -> Result
    let rows = parse_proofs(Shared, sentence, 8, coordinated)
    let want <- expected_shared_dependencies()
    let n <- shared_dependencies(rows, want)
    return n

test "the shared object fills the object position of both verbs" [numbers=float64] =
    expect right_node_raising(sentence=["jo", "likes", "and", "mo", "hates", "beans"]) == 1.0 within 1e-9
```

The test thus checks that the sentence has exactly one proof within the limit and that this proof has the expected dependencies, since any further proof would change the total.

---
title: "The word that fills each argument"
description: "Checks the dependency analysis on raising, coordination, substitution, and ambiguous phrases against dependencies expected on linguistic grounds."
---

The [proof analysis](../analysis.qvr.md) should return the dependencies that are expected on linguistic grounds. The analysis lists, for each word of a derivation, the argument positions that other words fill. Each test below builds the skeleton of a proof with the operations of the [skeleton interpretation](../skeletons.qvr.md), which is the value that interpretation assigns to the proof, states the expected dependencies, and compares them with the ones the analysis returns. Several tests also vary the proof while holding the words fixed, since two proofs of the same string should agree in their dependencies when they differ only in the order in which the same functors receive the same arguments.

In each test, the positions of the words follow their order in the string, beginning at zero. The semantic types follow the index maps of the [reading examples](readings.qvr.md): a noun phrase or noun has type `Entity`, a sentence or verb phrase type `Truth`, and a functor category the arrow from its argument to its result.

```qvr
import ccg.analysis as A
import ccg.dependencies as T
import ccg.readings as R
import ccg.skeletons as K
import std.data as D
import std.syntax.lambda as L

define listed(found : D.List[T.Dependency]) : D.List[T.Dependency] !{} =
    return found

define x(position : Int) : L.Lambda.Term !{} =
    return L.Lambda.Term.var(position)

define entity(position : Int) : K.Skeleton(R.Entity) !{} =
    K.word[R.Entity](position, K.EntityArity)

define raisable(position : Int) : K.Skeleton(R.Raising(R.Entity, R.Truth)) !{} =
    K.word[R.Raising(R.Entity, R.Truth)](position, K.RaisingArity(K.TruthArity))

define intransitive(position : Int) : K.Skeleton(R.Arrow(R.Entity, R.Truth)) !{} =
    K.word[R.Arrow(R.Entity, R.Truth)](position, K.ArrowArity(K.TruthArity))

define transitive(position : Int) : K.Skeleton(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))) !{} =
    K.word[R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))](position, K.ArrowArity(K.ArrowArity(K.TruthArity)))

define coordinator(position : Int) : K.Skeleton(R.Conjunction) !{} =
    K.word[R.Conjunction](position, K.ConjunctionArity)

# A raised subject composed with a transitive verb, of category S/NP.
define raised_clause(position : Int) : K.Skeleton(R.Arrow(R.Entity, R.Truth)) !{} =
    let subject <- raisable(position)
    let raised <- K.raise[R.Entity, R.Truth](subject)
    let verb <- transitive(position + 1)
    K.forward_compose_1[R.Entity, R.Arrow(R.Entity, R.Truth), R.Truth](raised, verb)

define analyzed[t : R.Ty](s : K.Skeleton(t)) : A.Analysis !{} =
    let m <- K.skeleton_term[t](s)
    A.analyze(m)
```

## One reading, two derivations

*Jo likes Mo* has a derivation by two applications and a derivation in which the subject is raised and composed with the verb before the object arrives. In both, *Mo* fills the first argument position of *likes*, which corresponds to the outer slash of $(S\backslash NP)/NP$, and *Jo* fills the second. The two analyses are thus equivalent, and their common skeleton is $x_1\ x_2\ x_0$. The [`NormalForm`](../normal_form.qvr.md#the-directional-restriction) chart keeps only the first derivation.

In the second test, stopping the second derivation before the object arrives yields a constituent of category $S/NP$ in which only the subject position is filled.

```qvr
define plain_likes() : K.Skeleton(R.Truth) !{} =
    let jo <- entity(0)
    let likes <- transitive(1)
    let mo <- entity(2)
    let predicate <- K.forward_apply[R.Entity, R.Arrow(R.Entity, R.Truth)](likes, mo)
    K.backward_apply[R.Entity, R.Truth](jo, predicate)

define raised_likes() : K.Skeleton(R.Truth) !{} =
    let prefix <- raised_clause(0)
    let mo <- entity(2)
    K.forward_apply[R.Entity, R.Truth](prefix, mo)

test "application and raising with composition yield one skeleton" =
    let expected = listed(D.Cons(T.Depends(1, 0, 2), D.Cons(T.Depends(1, 1, 0), D.Nil)))
    let first = analyzed[R.Truth](plain_likes())
    let second = analyzed[R.Truth](raised_likes())
    expect L.Lambda.Term.eq(A.normal_skeleton(first), L.App(L.App(x(1), x(2)), x(0)))
    expect A.dependencies_of(first) == expected
    expect A.dependencies_of(second) == expected
    expect A.equivalent(first, second)

test "an incomplete constituent leaves the open position without a dependency" =
    let prefix = analyzed[R.Arrow(R.Entity, R.Truth)](raised_clause(0))
    let skeleton = L.Lam(L.App(L.App(x(2), x(0)), x(1)))
    expect L.Lambda.Term.eq(A.normal_skeleton(prefix), skeleton)
    expect A.dependencies_of(prefix) == listed(D.Cons(T.Depends(1, 1, 0), D.Nil))
```

## Arguments shared under coordination

In *Jo likes and Mo hates beans*, each conjunct has the category $S/NP$, and the object combines with the coordinate structure as a whole. Since the coordinator is interpreted [pointwise](../dependencies.qvr.md#coordination), *beans* fills the object position of both verbs. The coordinator itself takes the two conjuncts as its arguments, each headed by its verb.

In *Jo cooked and ate beans*, the conjuncts are transitive verbs, so the coordinate structure passes on two arguments. Both the object and the subject are shared, and the second test checks the skeleton as well as the six dependencies.

```qvr
define right_node_raising() : K.Skeleton(R.Truth) !{} =
    let left <- raised_clause(0)
    let c <- coordinator(2)
    let right <- raised_clause(3)
    let both <- K.coordinate[R.Arrow(R.Entity, R.Truth)](left, c, right)
    let beans <- entity(5)
    K.forward_apply[R.Entity, R.Truth](both, beans)

define cooked_and_ate() : K.Skeleton(R.Truth) !{} =
    let jo <- entity(0)
    let cooked <- transitive(1)
    let c <- coordinator(2)
    let ate <- transitive(3)
    let verbs <- K.coordinate[R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))](cooked, c, ate)
    let beans <- entity(4)
    let predicate <- K.forward_apply[R.Entity, R.Arrow(R.Entity, R.Truth)](verbs, beans)
    K.backward_apply[R.Entity, R.Truth](jo, predicate)

test "right-node raising relates the object to both verbs" =
    let verbs = listed(D.Cons(T.Depends(4, 0, 5), D.Cons(T.Depends(4, 1, 3), D.Nil)))
    let coordinated = listed(D.Cons(T.Depends(2, 0, 1), D.Cons(T.Depends(2, 1, 4), verbs)))
    let expected = listed(D.Cons(T.Depends(1, 0, 5), D.Cons(T.Depends(1, 1, 0), coordinated)))
    expect A.dependencies_of(analyzed[R.Truth](right_node_raising())) == expected

test "coordinated transitive verbs share both of their arguments" =
    let second = listed(D.Cons(T.Depends(3, 0, 4), D.Cons(T.Depends(3, 1, 0), D.Nil)))
    let coordinated = listed(D.Cons(T.Depends(2, 0, 1), D.Cons(T.Depends(2, 1, 3), second)))
    let expected = listed(D.Cons(T.Depends(1, 0, 4), D.Cons(T.Depends(1, 1, 0), coordinated)))
    let both = L.App(L.App(x(2), L.App(L.App(x(1), x(4)), x(0))), L.App(L.App(x(3), x(4)), x(0)))
    let analysis = analyzed[R.Truth](cooked_and_ate())
    expect L.Lambda.Term.eq(A.normal_skeleton(analysis), both)
    expect A.dependencies_of(analysis) == expected
```

## One word in two positions

Backward crossed substitution combines *filed*, of category $VP/NP$, with *without reading*, of category $(VP\backslash VP)/NP$, into a constituent that seeks a single object ([Steedman, 1987](https://doi.org/10.1007/BF00134555)). The test treats *without reading* as one word. Its meaning receives the object and then the verb phrase it modifies, and the verb receives the same object. *Articles* at position two thus fills an argument position of both of the other words.

```qvr
define filed_without_reading() : K.Skeleton(R.Truth) !{} =
    let filed <- intransitive(0)
    let without <- K.word[R.Arrow(R.Entity, R.Arrow(R.Truth, R.Truth))](1, K.ArrowArity(K.ArrowArity(K.TruthArity)))
    let shared <- K.backward_substitute[R.Entity, R.Truth, R.Truth](filed, without)
    let articles <- entity(2)
    K.forward_apply[R.Entity, R.Truth](shared, articles)

test "substitution gives the shared object two dependencies" =
    let modifier = listed(D.Cons(T.Depends(1, 0, 2), D.Cons(T.Depends(1, 1, 0), D.Nil)))
    let expected = listed(D.Cons(T.Depends(0, 0, 2), modifier))
    let skeleton = L.App(L.App(x(1), x(2)), L.App(x(0), x(2)))
    let analysis = analyzed[R.Truth](filed_without_reading())
    expect L.Lambda.Term.eq(A.normal_skeleton(analysis), skeleton)
    expect A.dependencies_of(analysis) == expected
```

## Two readings

The two derivations of *old men and women* differ in what the adjective modifies. When *old* applies to *men* alone, its argument is headed by *men*, and the first conjunct is headed by *old*, the functor of *old men*. When *old* applies to the coordinate structure, its argument is headed by the coordinator. The two analyses share the dependency of the coordinator on the second conjunct and are not equivalent.

```qvr
define adjective(position : Int) : K.Skeleton(R.Arrow(R.Entity, R.Entity)) !{} =
    K.word[R.Arrow(R.Entity, R.Entity)](position, K.ArrowArity(K.EntityArity))

define narrow_old() : K.Skeleton(R.Entity) !{} =
    let old <- adjective(0)
    let men <- entity(1)
    let left <- K.forward_apply[R.Entity, R.Entity](old, men)
    let c <- coordinator(2)
    let women <- entity(3)
    K.coordinate[R.Entity](left, c, women)

define wide_old() : K.Skeleton(R.Entity) !{} =
    let old <- adjective(0)
    let men <- entity(1)
    let c <- coordinator(2)
    let women <- entity(3)
    let both <- K.coordinate[R.Entity](men, c, women)
    K.forward_apply[R.Entity, R.Entity](old, both)

test "an attachment ambiguity yields distinct dependencies" =
    let first = analyzed[R.Entity](narrow_old())
    let second = analyzed[R.Entity](wide_old())
    let right = listed(D.Cons(T.Depends(2, 1, 3), D.Nil))
    expect A.dependencies_of(first) == listed(D.Cons(T.Depends(0, 0, 1), D.Cons(T.Depends(2, 0, 0), right)))
    expect A.dependencies_of(second) == listed(D.Cons(T.Depends(0, 0, 2), D.Cons(T.Depends(2, 0, 1), right)))
    expect not A.equivalent(first, second)
    expect A.equivalent(first, first)
```

## Raising in the lexicon and in the grammar

A noun phrase that the grammar raises is recorded as an argument of the verb it combines with. A quantifier whose lexical category is already $S/(S\backslash NP)$ instead takes the verb as its argument, as its category states. The analysis reflects the lexical assignment in both cases, and so the direction of the dependency distinguishes them.

A type change contributes a constant that is not a word. The bare noun in *dogs bark* thus fills the subject position even though the argument of the verb is the result of applying the conversion's operator to the noun. The function `changed` gives the skeleton of a type change, which applies the operator to the skeleton of the converted constituent and keeps its arity.

```qvr
define raised_subject() : K.Skeleton(R.Truth) !{} =
    let jo <- raisable(0)
    let raised <- K.raise[R.Entity, R.Truth](jo)
    let verb <- intransitive(1)
    K.forward_apply[R.Arrow(R.Entity, R.Truth), R.Truth](raised, verb)

define lexical_quantifier() : K.Skeleton(R.Truth) !{} =
    let quantifier <- K.word[R.Arrow(R.Arrow(R.Entity, R.Truth), R.Truth)](0, K.ArrowArity(K.TruthArity))
    let verb <- intransitive(1)
    K.forward_apply[R.Arrow(R.Entity, R.Truth), R.Truth](quantifier, verb)

define changed(op : L.Lambda.Term, s : K.Skeleton(R.Entity)) : K.Skeleton(R.Entity) !{} =
    let K.Skeletal(R.Read(m), k) = s
    return K.Skeletal(R.Read(L.App(op, m)), k)

define dogs_bark(op : L.Lambda.Term) : K.Skeleton(R.Truth) !{} =
    let dogs <- entity(0)
    let kind <- changed(op, dogs)
    let bark <- intransitive(1)
    K.backward_apply[R.Entity, R.Truth](kind, bark)

test "the direction of a dependency follows the lexical category" =
    expect A.dependencies_of(analyzed[R.Truth](raised_subject())) == listed(D.Cons(T.Depends(1, 0, 0), D.Nil))
    expect A.dependencies_of(analyzed[R.Truth](lexical_quantifier())) == listed(D.Cons(T.Depends(0, 0, 1), D.Nil))

test "a type change is transparent to the dependency it mediates" =
    let op = L.Const("kind", L.Unknown("kind"))
    let analysis = analyzed[R.Truth](dogs_bark(op))
    expect L.Lambda.Term.eq(A.normal_skeleton(analysis), L.App(x(1), L.App(op, x(0))))
    expect A.dependencies_of(analysis) == listed(D.Cons(T.Depends(1, 0, 0), D.Nil))
```

The [derivation tests](derivations.qvr.md) check which proofs of strings like these a chart accepts, and the [reading examples](readings.qvr.md#dependencies-of-every-proof) attach the skeleton interpretation to a chart and read the dependencies of every proof it finds.

## References

- Steedman, M. (1987). Combinatory grammars and parasitic gaps. *Natural Language and Linguistic Theory*, 5(3), 403–439. [doi:10.1007/BF00134555](https://doi.org/10.1007/BF00134555)


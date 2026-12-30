---
title: "Readings and dependencies of every proof"
description: "Attaches typed readings and skeletons to small grammars and checks the meaning and the dependencies of the proofs that the chart finds."
---

The proofs of a sentence may or may not agree on what it means and on which word fills which argument. The [typed readings](../readings.qvr.md) and the [skeletons](../skeletons.qvr.md) are interpretations of proofs, and so a grammar obtains them by declaring an index map and an `interpret` block. Each example below parses one sentence with `parse_proofs`, which lists proofs up to a given limit. We fold over the listing, interpreting each proof at its own indices and comparing the result with an expected value. When a grammar is spuriously ambiguous, several proofs have the same normal form. In the first grammar, the three proofs that the chart finds for *jo likes mo* agree in meaning and in dependencies, and under coordination a shared object fills the object position of both verbs.

## A raised subject

The first grammar has application, forward and backward composition of degree one, and two lexical entries for *Jo*, one of which bears a raising marker. *Jo likes Mo* then has three proofs: (i) two applications; (ii) the raised subject applied to the verb phrase; and (iii) the raised subject composed with the verb and the result applied to the object. The constants are typed, with *Jo* and *Mo* entities and *likes* a relation between entities.

We interpret proofs of `Raised` by `meaning` using the index map `RaisedTypes`. In the derived fold of `meaning.Proofs`, the pattern `meaning.proof_entry.fields[i, j, cat, t](proof, w, rest)` binds the span, its category and the semantic type to which `RaisedTypes` maps that category. We can thus apply `meaning[i, j, cat, t]` to this particular proof. The function `agreeing` adds one for each proof whose reading normalizes to an expected term and subtracts 100 for each proof whose reading does not, and the program `likes_reading` applies it to the term $\mathit{likes}\ \mathit{mo}\ \mathit{jo}$.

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

object Token : FinSet 24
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
    rule forward_harmonic = R.forward_compose_1
    rule backward_harmonic = R.backward_compose_1
    rule raise_forward = R.raise
    rule raise_backward = R.raise
    axiom jo = jo_meaning
    axiom jo_raised = jo_raisable
    axiom likes = likes_meaning
    axiom mo = mo_meaning

deriving (Fold) for meaning.Proofs

define agreeing(rows : meaning.Proofs, want : L.Lambda.Term) : Real !{} =
    meaning.Proofs.fold[Real](empty, step, rows)
where
    define empty(u : Unit) : Real !{} =
        return 0.0
    define step(row : meaning.proof_entry.Fields[Real]) : Real !{} =
        let meaning.proof_entry.fields[i, j, cat, t](proof, w, rest) = row
        let value <- meaning[i, j, cat, t](proof)
        let m <- R.term[t](value)
        let normal <- L.Lambda.Term.normalize(m)
        let same <- L.Lambda.Term.eq(normal, want)
        if same then
            return rest + 1.0
        else
            return rest - 100.0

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

The test checks that exactly three proofs of *Jo likes Mo* have the expected reading and that the verb-initial order *likes Jo Mo* has none. Since a proof with a different reading would lower the total by 100, a total of three shows that the sentence has exactly three proofs within the limit and that all of them have the expected reading.

The grammar `Reversed` below confirms that the total detects a disagreeing proof. It adds a second entry for *likes* whose relation has its arguments exchanged. *Jo likes Mo* then has six proofs, three with each entry, and the expected total is $3 - 300 = -297$.

```qvr
deduction Reversed[W = std.semiring.LogProb] : Token -> Token [start=S]
    extends C.Application, C.HarmonicComposition[n <= 1], G.TypeRaising
    atoms NP
    lexicon
        "jo" : NP #[entry=jo]
        "jo" : RaiseRight(NP, S) #[entry=jo_raised]
        "likes" : Fwd(Bwd(S, NP), NP) #[entry=likes]
        "likes" : Fwd(Bwd(S, NP), NP) #[entry=likes_reversed]
        "mo" : NP #[entry=mo]

index map ReversedTypes : Reversed.Term -> R.Ty
    NP => R.Entity
    S => R.Truth
    Fwd(x, y) => R.Arrow(y, x)
    Bwd(x, y) => R.Arrow(y, x)
    RaiseRight(x, t) => R.Raising(x, t)
    RaiseLeft(x, t) => R.Raising(x, t)

# λx y. likes y x: the relation with its arguments exchanged.
define reversed_likes_meaning() : R.Reading(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))) !{} =
    let t <- relation()
    let likes = L.Const("likes", t)
    return R.Read(L.Lam(L.Lam(L.App(L.App(likes, L.Lambda.Term.var(0)), L.Lambda.Term.var(1)))))

interpret reversed_meaning [reindex=ReversedTypes, mapped=t] : Reversed -> R.Reading(t)
    rule forward_application = R.forward_apply
    rule backward_application = R.backward_apply
    rule forward_harmonic = R.forward_compose_1
    rule backward_harmonic = R.backward_compose_1
    rule raise_forward = R.raise
    rule raise_backward = R.raise
    axiom jo = jo_meaning
    axiom jo_raised = jo_raisable
    axiom likes = likes_meaning
    axiom likes_reversed = reversed_likes_meaning
    axiom mo = mo_meaning

deriving (Fold) for reversed_meaning.Proofs

define reversed_agreeing(rows : reversed_meaning.Proofs, want : L.Lambda.Term) : Real !{} =
    reversed_meaning.Proofs.fold[Real](empty, step, rows)
where
    define empty(u : Unit) : Real !{} =
        return 0.0
    define step(row : reversed_meaning.proof_entry.Fields[Real]) : Real !{} =
        let reversed_meaning.proof_entry.fields[i, j, cat, t](proof, w, rest) = row
        let value <- reversed_meaning[i, j, cat, t](proof)
        let m <- R.term[t](value)
        let normal <- L.Lambda.Term.normalize(m)
        let same <- L.Lambda.Term.eq(normal, want)
        if same then
            return rest + 1.0
        else
            return rest - 100.0

program reversed_reading : Token -> Result
    let rows = parse_proofs(Reversed, sentence, 8, reversed_meaning)
    let relation_type <- relation()
    let entity <- e()
    let want <- expected_reading(relation_type, entity)
    let n <- reversed_agreeing(rows, want)
    return n

test "three proofs with the exchanged relation lower the total" [numbers=float64] =
    expect reversed_reading(sentence=["jo", "likes", "mo"]) == -297.0 within 1e-9
```

## Dependencies of every proof

The skeleton interpretation of the same grammar gives each word the variable for its position. A [dependency](../dependencies.qvr.md#the-skeleton-of-a-derivation) $\langle i, k, d \rangle$ states that the word at position $d$ heads the argument filling position $k$ of the word at position $i$, with both kinds of position counted from zero. The expected dependencies of *Jo likes Mo* are $\langle 1, 0, 2 \rangle$ and $\langle 1, 1, 0 \rangle$, that is, *Mo* fills the first argument position of *likes* and *Jo* the second.

In the interpretation `skeleton`, the operation for a lexical entry has the static arguments `[i : Nat, j : Nat]`, the endpoints of the word's span, and it passes `i` and the arity of the word's type to `K.word`. The function `with_dependencies` scores the proofs as `agreeing` does, by whether the skeleton has a given list of dependencies.

```qvr
define entity_word[i : Nat, j : Nat]() : K.Skeleton(R.Entity) !{} =
    K.word[R.Entity](i, K.EntityArity)

define raisable_word[i : Nat, j : Nat]() : K.Skeleton(R.Raising(R.Entity, R.Truth)) !{} =
    K.word[R.Raising(R.Entity, R.Truth)](i, K.RaisingArity(K.TruthArity))

define transitive_word[i : Nat, j : Nat]() : K.Skeleton(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))) !{} =
    K.word[R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))](i, K.ArrowArity(K.ArrowArity(K.TruthArity)))

interpret skeleton [reindex=RaisedTypes, mapped=t] : Raised -> K.Skeleton(t)
    rule forward_application = K.forward_apply
    rule backward_application = K.backward_apply
    rule forward_harmonic = K.forward_compose_1
    rule backward_harmonic = K.backward_compose_1
    rule raise_forward = K.raise
    rule raise_backward = K.raise
    axiom jo = entity_word
    axiom jo_raised = raisable_word
    axiom likes = transitive_word
    axiom mo = entity_word

deriving (Fold) for skeleton.Proofs

define with_dependencies(rows : skeleton.Proofs, want : D.List[T.Dependency]) : Real !{} =
    skeleton.Proofs.fold[Real](empty, step, rows)
where
    define empty(u : Unit) : Real !{} =
        return 0.0
    define step(row : skeleton.proof_entry.Fields[Real]) : Real !{} =
        let skeleton.proof_entry.fields[i, j, cat, t](proof, w, rest) = row
        let value <- skeleton[i, j, cat, t](proof)
        let m <- K.skeleton_term[t](value)
        let found <- T.dependencies(m)
        let same <- D.List.eq[T.Dependency](T.Dependency.eq, found, want)
        if same then
            return rest + 1.0
        else
            return rest - 100.0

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

The test checks that *Jo likes Mo* has exactly three proofs within the limit and that each has exactly the expected dependencies.

## Arguments shared under coordination

In *Jo likes and Mo hates beans*, the two raised subjects compose with their verbs, the coordinator conjoins the two results of category $S/NP$, and *beans* is the argument of the coordinate structure. The skeleton gives the coordinator its pointwise interpretation at arity one, so *beans* fills the object position of both verbs. The expected list also contains the two dependencies of the coordinator on the verbs it conjoins. These are the dependencies that the [analysis of the given proof](dependencies.qvr.md#arguments-shared-under-coordination) returns for the same sentence.

In `Shared`, both subjects have only the raised entry. The interpretation `coordinated` assigns each proof a skeleton. Like the two functions above, `shared_dependencies` subtracts 100 for each proof whose dependencies differ from the expected list.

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

define coordinator_word[i : Nat, j : Nat]() : K.Skeleton(R.Conjunction) !{} =
    K.word[R.Conjunction](i, K.ConjunctionArity)

interpret coordinated [reindex=SharedTypes, mapped=t] : Shared -> K.Skeleton(t)
    rule forward_application = K.forward_apply
    rule backward_application = K.backward_apply
    rule forward_harmonic = K.forward_compose_1
    rule backward_harmonic = K.backward_compose_1
    rule raise_forward = K.raise
    rule raise_backward = K.raise
    rule coordinate = K.coordinate
    axiom jo = raisable_word
    axiom mo = raisable_word
    axiom likes = transitive_word
    axiom hates = transitive_word
    axiom and = coordinator_word
    axiom beans = entity_word

deriving (Fold) for coordinated.Proofs

define shared_dependencies(rows : coordinated.Proofs, want : D.List[T.Dependency]) : Real !{} =
    coordinated.Proofs.fold[Real](empty, step, rows)
where
    define empty(u : Unit) : Real !{} =
        return 0.0
    define step(row : coordinated.proof_entry.Fields[Real]) : Real !{} =
        let coordinated.proof_entry.fields[i, j, cat, t](proof, w, rest) = row
        let value <- coordinated[i, j, cat, t](proof)
        let m <- K.skeleton_term[t](value)
        let found <- T.dependencies(m)
        let same <- D.List.eq[T.Dependency](T.Dependency.eq, found, want)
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

## Substitution, D, punctuation and binary coordination

The grammars above use application, composition of degree one, raising and ternary coordination. The grammar `Extended` below attaches readings and skeletons to substitution, D and punctuation, with one string for each. In *f g b*, substitution combines `f` of category $(S/A)/B$ with `g` of category $A/B$, and the expected reading is $f\ b\ (g\ b)$. In *d e h*, D combines `d` of category $S/(A/B)$ with `e` of category $A/Z$, the result applies to `h`, and the expected reading is $d\ (\lambda z.\ e\ (h\ z))$. In *open jo sleeps stop*, a punctuation mark stands at each edge of *Jo sleeps*, and the expected reading is $\mathit{sleeps}\ \mathit{jo}$. The test expects one proof of each of the first two strings and five proofs of the third, and it expects every proof to have the reading and the dependencies that the test lists for its string.

```qvr
deduction Extended[W = std.semiring.LogProb] : Token -> Token [start=S]
    extends C.Application, H.Substitution, H.Distribution, G.Punctuation
    atoms NP, A, B, Z
    lexicon
        "f" : Fwd(Fwd(S, A), B) #[entry=f_word]
        "g" : Fwd(A, B) #[entry=g_word]
        "b" : B #[entry=b_word]
        "d" : Fwd(S, Fwd(A, B)) #[entry=d_word]
        "e" : Fwd(A, Z) #[entry=e_word]
        "h" : Fwd(Z, B) #[entry=h_word]
        "open" : Initial #[entry=open_mark]
        "jo" : NP #[entry=jo]
        "sleeps" : Bwd(S, NP) #[entry=sleeps]
        "stop" : Final #[entry=stop_mark]

index map ExtendedTypes : Extended.Term -> R.Ty
    NP => R.Entity
    A => R.Entity
    B => R.Entity
    Z => R.Entity
    S => R.Truth
    Initial => R.Mark
    Final => R.Mark
    Fwd(x, y) => R.Arrow(y, x)
    Bwd(x, y) => R.Arrow(y, x)

define constant(name : String) : L.Lambda.Term !{} =
    return L.Const(name, L.Unknown(name))

define f_meaning() : R.Reading(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))) !{} =
    let t <- constant("f")
    return R.Read(t)

define g_meaning() : R.Reading(R.Arrow(R.Entity, R.Entity)) !{} =
    let t <- constant("g")
    return R.Read(t)

define b_meaning() : R.Reading(R.Entity) !{} =
    let t <- constant("b")
    return R.Read(t)

define d_meaning() : R.Reading(R.Arrow(R.Arrow(R.Entity, R.Entity), R.Truth)) !{} =
    let t <- constant("d")
    return R.Read(t)

define e_meaning() : R.Reading(R.Arrow(R.Entity, R.Entity)) !{} =
    let t <- constant("e")
    return R.Read(t)

define h_meaning() : R.Reading(R.Arrow(R.Entity, R.Entity)) !{} =
    let t <- constant("h")
    return R.Read(t)

define mark_meaning() : R.Reading(R.Mark) !{} =
    let t <- constant("mark")
    return R.Read(t)

define sleeps_meaning() : R.Reading(R.Arrow(R.Entity, R.Truth)) !{} =
    let t <- constant("sleeps")
    return R.Read(t)

define jo_constant() : R.Reading(R.Entity) !{} =
    let t <- constant("jo")
    return R.Read(t)

interpret extended_meaning [reindex=ExtendedTypes, mapped=t] : Extended -> R.Reading(t)
    rule forward_application = R.forward_apply
    rule backward_application = R.backward_apply
    rule forward_substitution = R.forward_substitute
    rule backward_substitution = R.backward_substitute
    rule forward_distribution = R.forward_distribute_1
    rule backward_distribution = R.backward_distribute_1
    rule initial = R.initial
    rule final = R.final
    axiom f_word = f_meaning
    axiom g_word = g_meaning
    axiom b_word = b_meaning
    axiom d_word = d_meaning
    axiom e_word = e_meaning
    axiom h_word = h_meaning
    axiom open_mark = mark_meaning
    axiom jo = jo_constant
    axiom sleeps = sleeps_meaning
    axiom stop_mark = mark_meaning

deriving (Fold) for extended_meaning.Proofs

define extended_agreeing(rows : extended_meaning.Proofs, want : L.Lambda.Term) : Real !{} =
    extended_meaning.Proofs.fold[Real](empty, step, rows)
where
    define empty(u : Unit) : Real !{} =
        return 0.0
    define step(row : extended_meaning.proof_entry.Fields[Real]) : Real !{} =
        let extended_meaning.proof_entry.fields[i, j, cat, t](proof, w, rest) = row
        let value <- extended_meaning[i, j, cat, t](proof)
        let m <- R.term[t](value)
        let normal <- L.Lambda.Term.normalize(m)
        let same <- L.Lambda.Term.eq(normal, want)
        if same then
            return rest + 1.0
        else
            return rest - 100.0

# f b (g b)
define substituted_reading() : L.Lambda.Term !{} =
    let f <- constant("f")
    let g <- constant("g")
    let b <- constant("b")
    return L.App(L.App(f, b), L.App(g, b))

# d (λz. e (h z))
define distributed_reading() : L.Lambda.Term !{} =
    let d <- constant("d")
    let e <- constant("e")
    let h <- constant("h")
    return L.App(d, L.Lam(L.App(e, L.App(h, L.Lambda.Term.var(0)))))

# sleeps jo
define punctuated_reading() : L.Lambda.Term !{} =
    let sleeps <- constant("sleeps")
    let jo <- constant("jo")
    return L.App(sleeps, jo)

program substitution_reading : Token -> Result
    let rows = parse_proofs(Extended, sentence, 8, extended_meaning)
    let want <- substituted_reading()
    let n <- extended_agreeing(rows, want)
    return n

program distribution_reading : Token -> Result
    let rows = parse_proofs(Extended, sentence, 8, extended_meaning)
    let want <- distributed_reading()
    let n <- extended_agreeing(rows, want)
    return n

program punctuation_reading : Token -> Result
    let rows = parse_proofs(Extended, sentence, 8, extended_meaning)
    let want <- punctuated_reading()
    let n <- extended_agreeing(rows, want)
    return n

define mark_word[i : Nat, j : Nat]() : K.Skeleton(R.Mark) !{} =
    K.word[R.Mark](i, K.MarkArity)

define entity_function_word[i : Nat, j : Nat]() : K.Skeleton(R.Arrow(R.Entity, R.Entity)) !{} =
    K.word[R.Arrow(R.Entity, R.Entity)](i, K.ArrowArity(K.EntityArity))

define higher_word[i : Nat, j : Nat]() : K.Skeleton(R.Arrow(R.Arrow(R.Entity, R.Entity), R.Truth)) !{} =
    K.word[R.Arrow(R.Arrow(R.Entity, R.Entity), R.Truth)](i, K.ArrowArity(K.TruthArity))

define intransitive_word[i : Nat, j : Nat]() : K.Skeleton(R.Arrow(R.Entity, R.Truth)) !{} =
    K.word[R.Arrow(R.Entity, R.Truth)](i, K.ArrowArity(K.TruthArity))

interpret extended_skeleton [reindex=ExtendedTypes, mapped=t] : Extended -> K.Skeleton(t)
    rule forward_application = K.forward_apply
    rule backward_application = K.backward_apply
    rule forward_substitution = K.forward_substitute
    rule backward_substitution = K.backward_substitute
    rule forward_distribution = K.forward_distribute_1
    rule backward_distribution = K.backward_distribute_1
    rule initial = K.initial
    rule final = K.final
    axiom f_word = transitive_word
    axiom g_word = entity_function_word
    axiom b_word = entity_word
    axiom d_word = higher_word
    axiom e_word = entity_function_word
    axiom h_word = entity_function_word
    axiom open_mark = mark_word
    axiom jo = entity_word
    axiom sleeps = intransitive_word
    axiom stop_mark = mark_word

deriving (Fold) for extended_skeleton.Proofs

define extended_dependencies(rows : extended_skeleton.Proofs, want : D.List[T.Dependency]) : Real !{} =
    extended_skeleton.Proofs.fold[Real](empty, step, rows)
where
    define empty(u : Unit) : Real !{} =
        return 0.0
    define step(row : extended_skeleton.proof_entry.Fields[Real]) : Real !{} =
        let extended_skeleton.proof_entry.fields[i, j, cat, t](proof, w, rest) = row
        let value <- extended_skeleton[i, j, cat, t](proof)
        let m <- K.skeleton_term[t](value)
        let found <- T.dependencies(m)
        let same <- D.List.eq[T.Dependency](T.Dependency.eq, found, want)
        if same then
            return rest + 1.0
        else
            return rest - 100.0

define substituted_dependencies() : D.List[T.Dependency] !{} =
    return D.Cons(T.Depends(0, 0, 2), D.Cons(T.Depends(0, 1, 1), D.Cons(T.Depends(1, 0, 2), D.Nil)))

define distributed_dependencies() : D.List[T.Dependency] !{} =
    return D.Cons(T.Depends(0, 0, 1), D.Cons(T.Depends(1, 0, 2), D.Nil))

define punctuated_dependencies() : D.List[T.Dependency] !{} =
    return D.Cons(T.Depends(2, 0, 1), D.Nil)

program substitution_dependencies : Token -> Result
    let rows = parse_proofs(Extended, sentence, 8, extended_skeleton)
    let want <- substituted_dependencies()
    let n <- extended_dependencies(rows, want)
    return n

program distribution_dependencies : Token -> Result
    let rows = parse_proofs(Extended, sentence, 8, extended_skeleton)
    let want <- distributed_dependencies()
    let n <- extended_dependencies(rows, want)
    return n

program punctuation_dependencies : Token -> Result
    let rows = parse_proofs(Extended, sentence, 8, extended_skeleton)
    let want <- punctuated_dependencies()
    let n <- extended_dependencies(rows, want)
    return n

test "substitution, D and punctuation read and relate their words" [numbers=float64] =
    expect substitution_reading(sentence=["f", "g", "b"]) == 1.0 within 1e-9
    expect substitution_dependencies(sentence=["f", "g", "b"]) == 1.0 within 1e-9
    expect distribution_reading(sentence=["d", "e", "h"]) == 1.0 within 1e-9
    expect distribution_dependencies(sentence=["d", "e", "h"]) == 1.0 within 1e-9
    expect punctuation_reading(sentence=["open", "jo", "sleeps", "stop"]) == 5.0 within 1e-9
    expect punctuation_dependencies(sentence=["open", "jo", "sleeps", "stop"]) == 5.0 within 1e-9
```

The grammar `Binary` below replaces the ternary coordination rule of `Shared` with binary coordination, in which the coordinator combines with its conjuncts one at a time. The test expects one proof of *Jo likes and Mo hates beans*, whose reading is $\mathit{and}\ (\lambda z.\ \mathit{likes}\ z\ \mathit{jo})\ (\lambda z.\ \mathit{hates}\ z\ \mathit{mo})\ \mathit{beans}$ and whose dependencies are those of the ternary analysis.

```qvr
deduction Binary[W = std.semiring.LogProb] : Token -> Token [start=S]
    extends C.Application, C.HarmonicComposition[n <= 1], G.TypeRaising, G.BinaryCoordination
    atoms NP
    lexicon
        "jo" : RaiseRight(NP, S) #[entry=jo]
        "mo" : RaiseRight(NP, S) #[entry=mo]
        "likes" : Fwd(Bwd(S, NP), NP) #[entry=likes]
        "hates" : Fwd(Bwd(S, NP), NP) #[entry=hates]
        "and" : Conj #[entry=and]
        "beans" : NP #[entry=beans]

index map BinaryTypes : Binary.Term -> R.Ty
    NP => R.Entity
    S => R.Truth
    Conj => R.Conjunction
    Pending(x) => R.Arrow(x, x)
    Fwd(x, y) => R.Arrow(y, x)
    Bwd(x, y) => R.Arrow(y, x)
    RaiseRight(x, t) => R.Raising(x, t)
    RaiseLeft(x, t) => R.Raising(x, t)

define mo_raisable() : R.Reading(R.Raising(R.Entity, R.Truth)) !{} =
    let t <- constant("mo")
    return R.Read(t)

define hates_meaning() : R.Reading(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))) !{} =
    let t <- constant("hates")
    return R.Read(t)

define and_meaning() : R.Reading(R.Conjunction) !{} =
    let t <- constant("and")
    return R.Read(t)

define beans_meaning() : R.Reading(R.Entity) !{} =
    let t <- constant("beans")
    return R.Read(t)

define jo_raisable_constant() : R.Reading(R.Raising(R.Entity, R.Truth)) !{} =
    let t <- constant("jo")
    return R.Read(t)

define likes_constant() : R.Reading(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Truth))) !{} =
    let t <- constant("likes")
    return R.Read(t)

interpret binary_meaning [reindex=BinaryTypes, mapped=t] : Binary -> R.Reading(t)
    rule forward_application = R.forward_apply
    rule backward_application = R.backward_apply
    rule forward_harmonic = R.forward_compose_1
    rule backward_harmonic = R.backward_compose_1
    rule raise_forward = R.raise
    rule raise_backward = R.raise
    rule mark_conjunct = R.mark_conjunct
    rule finish_conjunction = R.finish_conjunction
    axiom jo = jo_raisable_constant
    axiom mo = mo_raisable
    axiom likes = likes_constant
    axiom hates = hates_meaning
    axiom and = and_meaning
    axiom beans = beans_meaning

deriving (Fold) for binary_meaning.Proofs

define binary_agreeing(rows : binary_meaning.Proofs, want : L.Lambda.Term) : Real !{} =
    binary_meaning.Proofs.fold[Real](empty, step, rows)
where
    define empty(u : Unit) : Real !{} =
        return 0.0
    define step(row : binary_meaning.proof_entry.Fields[Real]) : Real !{} =
        let binary_meaning.proof_entry.fields[i, j, cat, t](proof, w, rest) = row
        let value <- binary_meaning[i, j, cat, t](proof)
        let m <- R.term[t](value)
        let normal <- L.Lambda.Term.normalize(m)
        let same <- L.Lambda.Term.eq(normal, want)
        if same then
            return rest + 1.0
        else
            return rest - 100.0

# and (λz. likes z jo) (λz. hates z mo) beans
define coordinated_reading() : L.Lambda.Term !{} =
    let conjunction <- constant("and")
    let likes <- constant("likes")
    let hates <- constant("hates")
    let jo <- constant("jo")
    let mo <- constant("mo")
    let beans <- constant("beans")
    let left = L.Lam(L.App(L.App(likes, L.Lambda.Term.var(0)), jo))
    let right = L.Lam(L.App(L.App(hates, L.Lambda.Term.var(0)), mo))
    return L.App(L.App(L.App(conjunction, left), right), beans)

program binary_reading : Token -> Result
    let rows = parse_proofs(Binary, sentence, 8, binary_meaning)
    let want <- coordinated_reading()
    let n <- binary_agreeing(rows, want)
    return n

interpret binary_skeleton [reindex=BinaryTypes, mapped=t] : Binary -> K.Skeleton(t)
    rule forward_application = K.forward_apply
    rule backward_application = K.backward_apply
    rule forward_harmonic = K.forward_compose_1
    rule backward_harmonic = K.backward_compose_1
    rule raise_forward = K.raise
    rule raise_backward = K.raise
    rule mark_conjunct = K.mark_conjunct
    rule finish_conjunction = K.finish_conjunction
    axiom jo = raisable_word
    axiom mo = raisable_word
    axiom likes = transitive_word
    axiom hates = transitive_word
    axiom and = coordinator_word
    axiom beans = entity_word

deriving (Fold) for binary_skeleton.Proofs

define binary_dependencies(rows : binary_skeleton.Proofs, want : D.List[T.Dependency]) : Real !{} =
    binary_skeleton.Proofs.fold[Real](empty, step, rows)
where
    define empty(u : Unit) : Real !{} =
        return 0.0
    define step(row : binary_skeleton.proof_entry.Fields[Real]) : Real !{} =
        let binary_skeleton.proof_entry.fields[i, j, cat, t](proof, w, rest) = row
        let value <- binary_skeleton[i, j, cat, t](proof)
        let m <- K.skeleton_term[t](value)
        let found <- T.dependencies(m)
        let same <- D.List.eq[T.Dependency](T.Dependency.eq, found, want)
        if same then
            return rest + 1.0
        else
            return rest - 100.0

program binary_right_node_raising : Token -> Result
    let rows = parse_proofs(Binary, sentence, 8, binary_skeleton)
    let want <- expected_shared_dependencies()
    let n <- binary_dependencies(rows, want)
    return n

test "binary coordination shares the object as ternary coordination does" [numbers=float64] =
    expect binary_reading(sentence=["jo", "likes", "and", "mo", "hates", "beans"]) == 1.0 within 1e-9
    expect binary_right_node_raising(sentence=["jo", "likes", "and", "mo", "hates", "beans"]) == 1.0 within 1e-9
```

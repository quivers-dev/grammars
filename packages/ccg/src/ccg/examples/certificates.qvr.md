---
title: "Finding and checking a proof"
description: "Uses the finite Boolean certificates of a CCG chart to find a proof of a sentence, check an offered proof against its input, and check one rule step."
---

A chart can find one proof of a sentence and check a proof that it is offered. A Boolean chart provides these operations for its own rules through [finite Boolean witnesses](https://quivers.dev/reference/qvr/composable-deductions/#finite-boolean-witnesses): it can return a *certificate*, which is a finite proof whose leaves are lexical occurrences and whose nodes are labeled with rule instances, and it can check a certificate that a caller constructed. Since Quivers generates these operations from the rules of the chart, a certificate is checked against exactly the rules that the chart uses to parse. The examples below apply them to the first grammar of the [reading examples](readings.qvr.md), weighted in the Boolean semiring. The tests check that the chart proves *jo likes mo* and refutes the verb-initial order, and that a certificate replays only against its own tokens.

## A proof of a sentence

`Certificate.search` looks for a proof of a ground item, which here is the sentence category over the whole input. Its arguments are the tokens, a list of further facts (empty here), the goal, a limit on the number of items, a limit on the work and the order in which the search takes its open items, which here is `Earliest`, the item that arrived earliest first. It returns `Proved` with a certificate at the first derivation of the item, and `Refuted` once the closure under the rules is complete without it.

`Certificate.check` replays an offered certificate against the input. A certificate found for one sentence is thus rejected for another, since its leaves refer to lexical entries at token positions and the entry for *Jo* is not an entry for *Mo*.

Two functions query the grammar `Checked`. `proved` returns 1 if search finds a proof that replays against the same tokens, 0 if search refutes the sentence and a negative code otherwise. `transferred` finds a proof for one sentence and reports whether it replays against another.

```qvr
import categorial as C
import ccg.proof as P
import ccg.readings as R
import std.syntax.lambda as L
import ccg.raising as G
import std.data as D
import std.semiring

object Token : FinSet 3

deduction Checked[W = std.semiring.Boolean] : Token -> Token [start=S]
    extends C.Application, C.HarmonicComposition[n <= 1], G.TypeRaising
    atoms NP
    lexicon
        "jo" : NP #[entry=jo]
        "jo" : RaiseRight(NP, S) #[entry=jo_raised]
        "likes" : Fwd(Bwd(S, NP), NP) #[entry=likes]
        "mo" : NP #[entry=mo]

#! 1 if search finds a proof that replays against the same tokens, 0 if
#! search refutes the sentence, and a negative code otherwise.
define proved(tokens : String[Fin 3]) : Int !{} =
    let goal = Checked.span(0, 3, Checked.S)
    let found <- Checked.Certificate.search(tokens, Checked.weighted_nil, goal, 1000, 100000, Checked.SearchOrder.Earliest)
    case found
        Checked.WitnessResult.Proved(proof) =>
            let replayed <- Checked.Certificate.check(tokens, Checked.weighted_nil, goal, proof)
            case replayed
                Checked.WitnessResult.Valid =>
                    return 1
                _ =>
                    return -1
        Checked.WitnessResult.Refuted =>
            return 0
        _ =>
            return -2

#! Find a proof for one sentence and replay it against another.
define transferred(found_for : String[Fin 3], offered_to : String[Fin 3]) : Bool !{} =
    let goal = Checked.span(0, 3, Checked.S)
    let found <- Checked.Certificate.search(found_for, Checked.weighted_nil, goal, 1000, 100000, Checked.SearchOrder.Earliest)
    case found
        Checked.WitnessResult.Proved(proof) =>
            let replayed <- Checked.Certificate.check(offered_to, Checked.weighted_nil, goal, proof)
            case replayed
                Checked.WitnessResult.Valid =>
                    return true
                _ =>
                    return false
        _ =>
            return false

test "search proves the sentence and refutes the verb-initial order" =
    expect proved(tokens=["jo", "likes", "mo"]) == 1
    expect proved(tokens=["likes", "jo", "mo"]) == 0

test "a certificate replays only against its own tokens" =
    expect transferred(found_for=["jo", "likes", "mo"], offered_to=["jo", "likes", "mo"])
    expect not transferred(found_for=["jo", "likes", "mo"], offered_to=["mo", "likes", "jo"])
```

The first test checks that search proves *Jo likes Mo*, that the certificate it returns replays, and that search refutes the verb-initial order *likes Jo Mo*. The second checks that the certificate found for *Jo likes Mo* replays against that sentence and is rejected for *Mo likes Jo*, in which a noun phrase again occupies each argument position.

## Reading the proof that search found

The certificate that search returns also determines which word fills which argument position of *likes*. A [skeleton](../skeletons.qvr.md) replaces the meaning of each word with a variable. Since a lexical leaf of a certificate records the position $i$ of its word, the interpretation `skeleton` below reads the leaf as $x_i$ and interprets each rule by the [operation on terms](../readings.qvr.md#application-and-composition) for it.

In *Jo likes Mo*, *likes* at position 1 takes *Mo* at position 2 as its first argument and *Jo* at position 0 as its second. Thus the skeleton should normalize to $x_1\ x_2\ x_0$, and the test expects that term and rejects the term with the two arguments exchanged.

This interpretation reads the particular certificate that search returns. The [dependency examples](dependencies.qvr.md#one-reading-two-derivations) compare two ways of deriving the sentence, and the [derivation examples](derivations.qvr.md#reading-each-accepted-proof) interpret certificates with lexical meanings in place of the variables.

```qvr
define word(item : Checked.Item, position : Int) : L.Lambda.Term !{} =
    return L.Lambda.Term.var(position)

# A fact has no lexical position. Search here starts with no facts.
define fact() : L.Lambda.Term !{} =
    return L.Const("fact", L.Unknown("_"))

interpret skeleton : Checked -> L.Lambda.Term
    axiom lexical = word
    axiom fact = fact
    rule forward_application = R.right_apply
    rule backward_application = R.left_apply
    rule forward_harmonic_1_Fwd = R.right_compose
    rule backward_harmonic_1_Bwd = R.left_compose
    rule raise_forward = R.raised
    rule raise_backward = R.raised

define reads(tokens : String[Fin 3], expected : L.Lambda.Term) : Bool !{} =
    let goal = Checked.span(0, 3, Checked.S)
    let found <- Checked.Certificate.search(tokens, Checked.weighted_nil, goal, 1000, 100000, Checked.SearchOrder.Earliest)
    case found
        Checked.WitnessResult.Proved(proof) =>
            let t <- skeleton(proof)
            let normal <- L.Lambda.Term.normalize(t)
            L.Lambda.Term.eq(normal, expected)
        _ =>
            return false

test "the object fills the first argument of the verb" =
    let jo = L.Lambda.Term.var(0)
    let likes = L.Lambda.Term.var(1)
    let mo = L.Lambda.Term.var(2)
    expect reads(["jo", "likes", "mo"], L.App(L.App(likes, mo), jo))
    expect not reads(["jo", "likes", "mo"], L.App(L.App(likes, jo), mo))
```

## One rule step

`Certificate.check_step` checks a single rule application against premises that it takes as hypotheses, without searching for their proofs. The premises must match the premises of the rule in order, with one substitution for the shared variables, and the conclusion must be the one the rule derives.

The test below applies `check_step` to the verb and object of the sentence above. It accepts forward application of the verb to the object with the verb phrase as conclusion, and it rejects three variants: the premises in the opposite order, the conclusion $S$, and the rule `backward_application` on the same premises.

```qvr
define step_holds(goal : Checked.Item, rule : String, first : Checked.Item, second : Checked.Item) : Bool !{} =
    let verdict <- Checked.Certificate.check_step(goal, rule, [first, second])
    case verdict
        Checked.WitnessResult.Valid =>
            return true
        _ =>
            return false

test "forward application licenses exactly its own conclusion" =
    let verb = Checked.span(1, 2, Checked.Fwd(Checked.Bwd(Checked.S, Checked.NP), Checked.NP))
    let object = Checked.span(2, 3, Checked.NP)
    let phrase = Checked.span(1, 3, Checked.Bwd(Checked.S, Checked.NP))
    expect step_holds(phrase, "forward_application", verb, object)
    expect not step_holds(phrase, "forward_application", object, verb)
    expect not step_holds(Checked.span(1, 3, Checked.S), "forward_application", verb, object)
    expect not step_holds(phrase, "backward_application", verb, object)
```

## Reading the result as a verdict

[`ccg.proof.verdict`](../proof.qvr.md#verdicts) reads the result of each of these operations as a `Verdict`, and a rejected certificate becomes `Rejected` with the child indices from the root to the refused step. In the certificate below, the root applies the verb phrase backward to the subject, its child 1 applies the verb forward to the object, and the leaf for the verb, child 0 of that step, cites the verb at the object's position. The reader thus reports the path $[1, 0]$.

The test reads one result of each kind: the replayed certificate is `Valid`, a search that finds a proof is `Proved` and one that exhausts the closure is `Refuted`, a search cut off by its item limit is `Incomplete`, a search with a limit of zero is `Malformed`, and the certificate with the misplaced verb is `Rejected` at $[1, 0]$. `accepts` holds of the first two only.

```qvr
define verdicts() : D.List[P.Verdict] !{} =
    let tokens = ["jo", "likes", "mo"]
    let goal = Checked.span(0, 3, Checked.S)
    let phrase = Checked.span(1, 3, Checked.Bwd(Checked.S, Checked.NP))
    let verb = Checked.span(1, 2, Checked.Fwd(Checked.Bwd(Checked.S, Checked.NP), Checked.NP))
    let subject = Checked.Certificate.lexical(Checked.span(0, 1, Checked.NP), 0, 0)
    let object = Checked.Certificate.lexical(Checked.span(2, 3, Checked.NP), 2, 3)
    let applied = Checked.Certificate.rule.forward_application(phrase, 1, 2, Checked.Bwd(Checked.S, Checked.NP), Checked.NP, 3, Checked.Certificate.lexical(verb, 1, 2), object)
    let proof = Checked.Certificate.rule.backward_application(goal, 0, 1, Checked.NP, 3, Checked.S, subject, applied)
    let misplaced = Checked.Certificate.rule.forward_application(phrase, 1, 2, Checked.Bwd(Checked.S, Checked.NP), Checked.NP, 3, Checked.Certificate.lexical(verb, 2, 2), object)
    let wrong = Checked.Certificate.rule.backward_application(goal, 0, 1, Checked.NP, 3, Checked.S, subject, misplaced)
    let valid <- Checked.Certificate.check(tokens, Checked.weighted_nil, goal, proof)
    let proved <- Checked.Certificate.search(tokens, Checked.weighted_nil, goal, 1000, 100000, Checked.SearchOrder.Earliest)
    let refuted <- Checked.Certificate.search(["likes", "jo", "mo"], Checked.weighted_nil, goal, 1000, 100000, Checked.SearchOrder.Earliest)
    let cut <- Checked.Certificate.search(tokens, Checked.weighted_nil, goal, 1, 100000, Checked.SearchOrder.Earliest)
    let malformed <- Checked.Certificate.search(tokens, Checked.weighted_nil, goal, 0, 100000, Checked.SearchOrder.Earliest)
    let rejected <- Checked.Certificate.check(tokens, Checked.weighted_nil, goal, wrong)
    let v1 <- P.verdict(Checked, valid)
    let v2 <- P.verdict(Checked, proved)
    let v3 <- P.verdict(Checked, refuted)
    let v4 <- P.verdict(Checked, cut)
    let v5 <- P.verdict(Checked, malformed)
    let v6 <- P.verdict(Checked, rejected)
    return D.Cons(v1, D.Cons(v2, D.Cons(v3, D.Cons(v4, D.Cons(v5, D.Cons(v6, D.Nil))))))

define expected() : D.List[P.Verdict] !{} =
    let path = D.Cons(1, D.Cons(0, D.Nil))
    let rejected = P.Rejected(path, "missing or different lexical occurrence")
    return D.Cons(P.Valid, D.Cons(P.Proved, D.Cons(P.Refuted, D.Cons(P.Incomplete("item limit"), D.Cons(P.Malformed("witness limits must be positive"), D.Cons(rejected, D.Nil))))))

define accepted(vs : D.List[P.Verdict]) : D.List[P.Verdict] !{} =
    D.filter[P.Verdict](P.accepts, vs)

test "each result of a chart reads as its verdict" =
    expect verdicts() == expected()
    expect accepted(verdicts()) == D.Cons(P.Valid, D.Cons(P.Proved, D.Nil))
```

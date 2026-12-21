---
title: "Finding and checking a proof"
description: "Uses the finite Boolean certificates of a CCG chart to find a proof of a sentence, check an offered proof against its input, and check one rule step."
---

How does a chart find one proof of a sentence, and how does it check a proof that it is offered? The [proof checker](../proof.qvr.md) replays a derivation written as a `Proof` term against a lexical assignment. A Boolean chart provides the corresponding operations for its own rules through [finite Boolean witnesses](https://quivers.dev/reference/qvr/composable-deductions/#finite-boolean-witnesses): it can return a *certificate*, which is a finite proof whose leaves are lexical occurrences and whose nodes are labeled with rule instances, and it can check a certificate supplied from elsewhere. Since Quivers generates these operations from the rules of the chart, a certificate is checked against exactly the rules that the chart uses to parse. The examples below apply them to the first grammar of the [reading examples](readings.qvr.md), weighted in the Boolean semiring.

## A proof of a sentence

`Certificate.search` looks for a proof of a ground item, which here is the sentence category over the whole input. Its arguments are the tokens, a list of further facts (empty here), the goal, a limit on the number of items and a limit on the work. It returns `Proved` with a certificate at the first derivation of the item, and `Refuted` once the closure under the rules is complete without it.

`Certificate.check` replays an offered certificate against the input. A certificate found for one sentence is thus rejected for another, since its leaves refer to lexical entries at token positions and the entry for *Jo* is not an entry for *Mo*.

The fence below declares the grammar `Checked` and two functions. `proved` returns 1 if search finds a proof that replays against the same tokens, 0 if search refutes the sentence and a negative code otherwise. `transferred` finds a proof for one sentence and reports whether it replays against another.

```qvr
import categorial as C
import ccg.raising as G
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
    let found <- Checked.Certificate.search(tokens, Checked.weighted_nil, goal, 1000, 100000)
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
    let found <- Checked.Certificate.search(found_for, Checked.weighted_nil, goal, 1000, 100000)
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

## One rule step

`Certificate.check_step` checks a single rule application against premises that it takes as hypotheses, without searching for their proofs. It is the chart's counterpart of [licensing a binary step](../licensing.qvr.md). The premises must match the premises of the rule in order, with one substitution for the shared variables, and the conclusion must be the one the rule derives.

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

A certificate check and the proof checker differ in which failure they report. Replay of a certificate checks the edge from a node to its premises before it descends into the premises, so the path it reports leads to the highest step that fails. The proof checker reports the first failure in the order in which it consumes the words, which is the leftmost failing subproof. No test on this page compares the two reports.

The two also differ in scope. A certificate concerns the rules of one chart, while the proof checker also takes a run-time permission function, a normal-form policy and a list of type changes, none of which is a rule of a chart.

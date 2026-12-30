---
title: "Checking a derivation"
description: "Reads the result of checking or searching for a certificate of a Boolean CCG chart as a verdict, with the path to the refused step."
---

A CCG grammar in this package is a chart deduction composed from the signatures of the [root module](../ccg.qvr.md), and a derivation by that grammar is a *certificate* of the chart: a finite tree whose leaves are lexical occurrences and whose nodes are rule instances of the chart. Quivers generates three operations on certificates for every chart weighted in the Boolean semiring ([finite Boolean witnesses](https://quivers.dev/reference/qvr/composable-deductions/#finite-boolean-witnesses)). `Certificate.check` replays a certificate against the tokens and a goal item, `Certificate.search` looks for one, and `Certificate.check_step` checks a single rule step. Each returns a value of the chart's `WitnessResult`.

This module reads that result as a `Verdict`, a family shared by every chart, so that a test or a client can state an expected outcome once for all grammars. A refusal names the step that fails by its *path*, the list of child indices from the root of the certificate to that step, and keeps the reason that the runtime gives. The [certificates example](examples/certificates.qvr.md) applies the reader to an offered derivation, a search and a single step, and the [derivation tests](examples/derivations.qvr.md) apply it to each rule of the package.

## Verdicts

A `Verdict` has six constructors:

- `Valid`: the offered certificate derives the goal from the tokens.
- `Proved`: search found a certificate of the goal.
- `Refuted`: search closed the chart without deriving the goal.
- `Incomplete(r)`: search stopped at a limit on items or work before it could decide.
- `Malformed(r)`: the runtime refuses the query itself.
- `Rejected(p, r)`: the certificate is refused at path `p` for reason `r`.

The reasons are the runtime's. A step whose rule does not apply to its premises is refused as `"'<rule>' rejects premise <k>"`, a rule that the chart lacks as `"unknown deduction rule '<rule>'"`, a leaf that names another entry or another word as `"missing or different lexical occurrence"`, and a certificate whose root is not the goal as `"certificate concludes a different query"`. A certificate cannot cite a position past the given tokens, and each rule constructor of `Certificate.rule` takes exactly the premises of its rule, so a step with the wrong number of premises cannot be written.

```qvr
import std.semiring
import categorial as C
import std.data as D

#! The outcome of checking or searching for a certificate of a Boolean
#! chart. A rejection carries the path from the root to the refused step and
#! the runtime's reason.
export family Verdict : Type deriving (Eq, Show)
    constructor Valid : Verdict
    constructor Proved : Verdict
    constructor Refuted : Verdict
    constructor Incomplete : String -> Verdict
    constructor Malformed : String -> Verdict
    constructor Rejected : D.List[Int], String -> Verdict

#! The child indices from the root of a certificate to the step that a path
#! names.
export define path_of(module K : Deduction[W = std.semiring.Boolean] extends C.Categorial, p : K.CertificatePath) : D.List[Int] !{} =
    case p
        K.CertificatePath.root =>
            return D.Nil
        K.CertificatePath.child(i, tail) =>
            let rest <- path_of(K, tail)
            return D.Cons(i, rest)

#! Read the result of `Certificate.check`, `Certificate.search` or
#! `Certificate.check_step` of a chart as a verdict.
export define verdict(module K : Deduction[W = std.semiring.Boolean] extends C.Categorial, result : K.WitnessResult) : Verdict !{} =
    case result
        K.WitnessResult.Valid =>
            return Valid
        K.WitnessResult.Proved(_) =>
            return Proved
        K.WitnessResult.Refuted =>
            return Refuted
        K.WitnessResult.Incomplete(reason) =>
            return Incomplete(reason)
        K.WitnessResult.Invalid_query(reason) =>
            return Malformed(reason)
        K.WitnessResult.Invalid_certificate(p, reason) =>
            let at <- path_of(K, p)
            return Rejected(at, reason)

#! Whether a verdict accepts: a valid certificate or a successful search.
export define accepts(v : Verdict) : Bool !{} =
    case v
        Valid =>
            return true
        Proved =>
            return true
        _ =>
            return false
```

## Reading a certificate

A certificate records categories, and the reading of a derivation comes from an interpretation of the certificates of its chart. In the [derivation tests](examples/derivations.qvr.md#reading-each-accepted-proof), `certificate_term` is such an interpretation, and `read_checked` applies it to the certificate it receives when the verdict is `Valid`. For any other verdict, `read_checked` returns the verdict unchanged, so a refusal still gives the path to the step that failed.

A verdict concerns one derivation, and it does not say how many other proofs have the same reading. The [reading examples](examples/readings.qvr.md) use `parse_proofs` to list the proofs of a chart in the `LogProb` semiring up to a given limit. A test can then compare the terms of those proofs or, by [interpreting each as a skeleton](examples/readings.qvr.md#dependencies-of-every-proof), check whether they agree on which word fills each argument.

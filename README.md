# Grammars

The packages in this workspace define grammars, check derivations, and compute with
the structures those derivations return. The shared packages define signs, features,
categories, and derivation trees. The formalism-specific packages add the rules and
operations that act on those representations.

[`grammar.interpretation`](packages/grammar/grammar/interpretation.qvr.md)
lets a grammar choose the evidence for an interpretation and lets a
consumer choose how to use its meaning. CCG and type-logical grammars
produce categorial signs. Minimalist grammars can interpret a native
proof and its checked expression using a caller-defined semantics.

| Package | Provides |
| --- | --- |
| [grammar](packages/grammar/README.md) | Chart items, feature structures, signs, derivation trees, and addresses |
| [categorial](packages/categorial/README.md) | Categories, feature unification, and category notation |
| [ccg](packages/ccg/README.md) | Combinatory Categorial Grammar rules, proofs, and semantic composition |
| [mg](packages/mg/README.md) | Minimalist Grammar derivations, recognition, and dependencies |
| [tlg](packages/tlg/README.md) | Type-logical grammars, structural rules, and proof search |

## Use a package

Install [Quivers](https://quivers.dev), then run `qvr add` with the member name in
the project that uses it. To depend on the five members together, use the
[`grammars` workspace](https://quivers.dev/packages/). Each workspace release
pins the member versions tested together.

## Check the source

With Quivers 0.90.0 installed, run `qvr ci layout`, then run
`qvr ci source --member grammar` or substitute another member name. The source
check links siblings by path and runs the member's literate tests.

[Releasing](RELEASING.md) describes the publication checks. The
[changelog](CHANGELOG.md) lists the member versions for each workspace release.

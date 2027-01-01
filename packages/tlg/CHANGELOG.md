# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.4.0] - 2027-01-01

### Added

- The example `agreement` poses 62 generated sequents per calculus to the chart signatures and to backward search under NL, L, NLP, and LP, and requires the two verdicts to coincide.
- `tlg.semantics.interpretation` interprets a checked sequent, proof, and assignment of hypothesis meanings as a categorial sign. It returns the sign, or the reason that the reading is undefined.
- `tlg.grishin.Phrases` holds the lexical rules of the Lambek–Grishin chart without a goal.
- `tlg.structure.laws` lists the laws of a calculus, and `hypotheses` lists the hypotheses of an antecedent.
- `tlg.rules` exports the deduction signatures `Positions`, `LeftRules`, `StructuralRules`, `RightRules`, and `Rules`, which state the cut-free rules. `licensed` checks one step by applying the rule that the step names, and `normal` gives a step in the normal form of the identity equations.

### Changed

- The proof search of `tlg.proof` is a deduction that extends `tlg.rules.Rules`. A sequent asked for at a given contraction budget is one item of the deduction, so two sequences of inferences that reach it share one answer. The search takes the latest item first, and the proof that `search` or `prove` returns need not be the shortest. The recognizer check compares all 51 sequents in LP at the same step budget as in NL, NLP, and L.
- `tlg.rules.steps` reads the rule instances at a sequent off the closure of `Rules`, in the order of that closure.
- `check` and `inspect` read each step of a certificate in the normal form of the identity equations, so they accept a step written with an empty structure that those equations remove.
- `tlg.chart` derives association and exchange through views of `substructural_logic.algebra`. A grammar can extend `L`, `NLP`, or `LP` or take the corresponding view directly.
- `tlg.structure` declares patterns, laws, and calculi as the syntax `Calculi`, structures and sequents as the syntax `Structures`, whose equations state the identities of the plain fork, and frames as the syntax `Frames`, whose equations remove an empty sister at a plain fork.
- `tlg.count.occurrences` is an algebra for `categorial.structure.measure`, and `tlg.count.order` is the order of `categorial.structure`. `tlg.postulate` and `tlg.semantics` traverse patterns and frames with the derived folds of `Calculi` and `Frames`.
- **Breaking.** `tlg.hypersequent` defines the syntax `Displacement` and the deduction `Checker`. Use `Left` and `Right` of this syntax for division. Replace `sort` with `sort_is` or `well_sorted`, `flatten` with a query for `Checker.flattened`, and `infer` with `accepts` or `check`. The four queries `sort_is`, `well_sorted`, `accepts`, and `check` return a `Verdict`.
- **Breaking.** In `tlg.discontinuity`, write types, labels, and derivations in the syntax `Labelled`. Use `Implication(Extraction, a, b)` and `Implication(Infixation, a, b)` in place of the reserved mode `"tlg.gap"`. The deduction `Hepple` checks a proposed reading with `reads(p, a, l)` or the existence of a reading with `accepts(p)`. These queries return a `Verdict` in place of the optional `Reading` returned by `infer`.
- The equations of `Labelled` identify adjacent halves of the same sequence. `Splice` inserts that sequence before the rest of a label. Since the same equations govern both the query and its proof, `reads` accepts a proposed label with the same normal form as the derived label.
- `tlg.first_order` uses the position translation and the proof checker of the Logics workspace, which it re-exports.
- **Breaking.** `Goals` replaces `tlg.chart.Sentences` and `tlg.grishin.Sentences`. It proves each category that a grammar declares with a `goal_category` fact.
- **Breaking.** `tlg.displacement.PermutationClosure` completes at the categories declared by `goal_category` facts in place of `S`.
- `tlg.first_order.boundary` is the definition `Positions.boundary` of `linear_logic.lambek`.
- **Breaking.** The three rules of `tlg.multimodal.Control` carry no weight of their own. A deduction that extends `Control` weighs them with the `shared` or `per instance` mode on its `extends` line.

### Fixed

- `search` and `prove` examine the second premise of a two-premise step when the first premise exhausts the contraction budget, and they refute the step if the second premise is refuted. The search thus returns `Refuted` when every alternative has such a premise, as for $\epsilon \vdash (a/b) \bullet c$ at budget zero in a calculus with contraction and empty antecedents.

## [0.3.0] - 2026-12-13

### Added

- `tlg.count` gives the polarity occurrences, the count, and the order of a category.
- `balance` reports whether each atom has the same count on both sides of a sequent, and names the atom and the two counts when it does not.
- `count.search` and `count.prove` refute an unbalanced sequent without search, and report when weakening, contraction, expansion, or an additive formula makes the count inapplicable.
- A statement in mathematical notation of the inference rules, residuation laws, and translations of every module.

### Changed

- Each citation links to its DOI, and the references are collected in `REFERENCES.md`.

## [0.2.0] - 2026-12-12

### Added

- An inspector for explicit proofs, which recovers a shared derivation tree labelled with sequents and inferences.
- A report of the first rejected inference, with its sequent and child path. Lexical locations are left to the analysis that aligns the proof.
- Package overviews, and links from the literate modules to related operations and examples.

## [0.1.0] - 2026-12-11

### Added

- Initial release.

## Lineage

Two packages in Logics 0.1.0 develop parts of `tlg` 0.3.0. The structural
rules belong to [`substructural_logic`](https://github.com/quivers-dev/logics/tree/v0.1.0/packages/substructural_logic).
The translation into first-order linear logic and its proof checker belong
to [`linear_logic`](https://github.com/quivers-dev/logics/tree/v0.1.0/packages/linear_logic).
In `tlg` 0.4.0, `tlg.first_order` re-exports the latter operations. The claim
that records the split is pending and unreleased, and no record exists yet.

# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.4.0] - Unreleased

### Added

- The example `agreement` poses 62 generated sequents per calculus to the chart signatures and to backward search under NL, L, NLP, and LP, and requires the two verdicts to coincide.
- `tlg.semantics.interpretation` interprets a checked sequent, proof, and assignment of hypothesis meanings as a categorial sign. It returns the sign, or the reason that the reading is undefined.
- `tlg.grishin.Phrases` holds the lexical rules of the Lambek–Grishin chart without a goal.

### Changed

- `tlg.first_order` uses the position translation and the proof checker of the Logics workspace, which it re-exports.
- **Breaking.** `Goals` replaces `tlg.chart.Sentences` and `tlg.grishin.Sentences`. It proves each category that a grammar declares with a `goal_category` fact.
- **Breaking.** `tlg.displacement.PermutationClosure` completes at the categories declared by `goal_category` facts in place of `S`.
- `tlg.first_order.boundary` is the definition `Positions.boundary` of `linear_logic.lambek`. Its values are unchanged.

### Fixed

- `search` and `prove` examine the second premise of a two-premise step when the first premise exhausts the contraction budget, and they refute the step if the second premise is refuted. A goal whose only alternatives are such steps is thus `Refuted` where it was `Incomplete`, as for $\epsilon \vdash (a/b) \bullet c$ at budget zero in a calculus with contraction and empty antecedents.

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

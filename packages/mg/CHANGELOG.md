# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.4.0] - Unreleased

### Added

- Interpret a checked Merge and Move proof through `mg.derivations.interpretation`, which passes the proof and its derived expression to a semantics that the caller supplies and rejects an unlicensed proof with `InvalidProof`.
- Recognize with the chart rules in `mg.recognizer`. The lexicon and the rules become input facts of a Boolean deduction in `mg.recognizer.facts`, a checked certificate of the goal is folded into a `Tree`, and `recognize_within` takes bounds on items and work. `Recognition` adds `Incomplete` for a search stopped by those bounds and `Invalid` for a certificate that fails its check. Head movement, subcategories, and hypotheses in the lexicon are reported as unsupported.

### Changed

- Use the generated `Tree.fold` to check and project explicit Merge and Move proofs in the order of their premises.
- Complete a chart item as a goal only at a category that a `goal_category` fact declares. The `complete` rule of `mg` and the `accept` rule of `mg.chart` take this premise in place of a fixed start category, and a grammar adds the fact itself.
- Take a `Rules` record as the first argument of `mg.third.combine`, `mg.third.reconnect`, and `mg.third.raise_chain`, so that Third Merge uses the same Merge and Move settings as the rest of a grammar.
- State Merge and Move in `mg.chart` over a store that holds any number of movers. A `state` item records its head interval, its status, its remaining features, and its store, and every store is built through one combination that enforces the Shortest Move Constraint, with the bound supplied by a `capacity` fact. The signature `Shortest` supplies the bound of one.
- Supply the order of selection and the extraction policy as `direction` and `specifiers` facts, which the signatures `Structural`, `HeadInitial`, `Directional`, `Flexible`, `Transparent`, and `SpecifierIsland` provide. Add the selector `RightSel`, so that `Directional` and `Flexible` state both sides explicitly while `Sel` takes the side that the status of its head determines.
- Move covert, rightward, and successive-cyclic movement to `mg.chart.spellout`, and adjunction, coordination, incorporation, and hypotheses to `mg.chart.attachment`. Covert and rightward movement are enabled by `enabled` facts, which `Covert` and `Rightward` supply.
- Split `mg.chains` into `mg.chains`, which keeps features, expressions, and rules, `mg.locality`, which states the conditions on stores, and `mg.operations`, which states `merge`, `move_at`, `move`, and `link`.
- Split `mg.memory` into `mg.memory`, `mg.memory.leaves`, which provides `ranks` and `locate`, and `mg.memory.movement`, which provides `displacements`. Split the conformance and memory examples into `mg.examples.conformance` and `mg.examples.conformance_extensions`, and into `mg.examples.memory` and `mg.examples.memory_variants`.
- Accept a `Cycle` licensor with selectional marks in `mg.operations.move_at`. Its requirements are tested against the attracted chain, and a marked `Cycle` licensor with no matching chain is removed together with its marks.
- Accept selectional marks in `mg.hypotheses.assume` and `mg.hypotheses.discharge` on the selector, the licensor, the filler, and the initial licensee of the hypothesis. Merge and Move test the marks.
- Derive `Fold` for `mg.chains.Stack` and `mg.chains.Tail`.

### Removed

- Remove the bundled signatures `mg.chart.Standard` and `mg.chart.DirectionalMG`, so that a grammar extends the selection and extraction signatures it needs.
- Remove `mg.chains.standard()`, `mg.chains.head_initial()`, and `mg.chains.directional()`. A caller constructs the `Rules` record directly, and the worked profiles are in the example module `mg.examples.rule_profiles`.
- Remove the one-mover `Merge` and `Move` signatures from the root module `mg`, whose `Features` signature the chart extends.

### Fixed

- Pair the stores of two conjuncts in `mg.chart.attachment` when they hold the same movers in different orders under a capacity above one.
- Percolate checked information in `mg.chains.carry` to coindexed positions that follow a persistent, deferred, or Third Merge feature or a record of earlier checking.
- List in `mg.recognizer.facts.names_of` the feature names that follow a `Checked` or `Dotted` record, so that each receives its own code.

## [0.3.0] - 2026-12-13

- Add `mg.memory`, which locates the leaves of a proof in its derived string, orders its nodes as a top-down parser visits them, and reports tenure and size measures of memory usage.
- Check that `locate` reproduces a hand-written alignment of repeated and silent leaves.
- State the Merge, Move, chart, adjunction, coordination, and Third Merge rules as inference rules beside the code that implements them.
- Give every citing module a reference list with DOI links and collect the entries in `REFERENCES.md`.
- Link modules, examples, operations, and mathematical terms to the pages that define them.

## [0.2.0] - 2026-12-12

- Project explicit Merge and Move proofs to a shared derivation tree that retains choices about pronunciation and movement.
- Use the shared location mapping to distinguish repeated uses of a lexical entry and track silent heads.
- Add package overviews and link the literate modules to related operations and examples.

## [0.1.0] - 2026-12-11

### Added

- Initial release.

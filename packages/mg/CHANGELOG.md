# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.4.0] - 2026-12-30

### Added

- Interpret a checked Merge and Move proof through `mg.derivations.interpretation`, which passes the proof and its derived expression to a semantics that the caller provides and rejects an unlicensed proof with `InvalidProof`.
- Recognize with the chart rules in `mg.recognizer`. The lexicon and the rules become input facts of a Boolean deduction in `mg.recognizer.facts`, a checked certificate of the goal is folded into a `Tree`, and `recognize_within` takes bounds on items and work. `Recognition` adds `Incomplete` for a search stopped by those bounds and `Invalid` for a certificate that fails its check. `Unrestricted` locality, `Shared` extraction, an empty token, covert movement over a lexicon with selectional marks, and a hypothesis in the lexicon are reported as unsupported.
- `mg.chart.attachment` pairs the stores of two conjuncts when they hold the same movers in different orders.
- `mg.chart.attachment.CovertCoordination` derives right node raising in which the shared phrase is pronounced in the second conjunct and moves covertly.
- `mg.chart.attachment.HeadMovement` states head movement over a head that the chart keeps apart from the rest of its phrase. `open_bare`, `open_beside`, and `open_moving` open such a head, which can then take any number of arguments, check licensors, host adjuncts, and hold hypotheses before `prefix` or `suffix` joins it to the head that selects its phrase. A head that has incorporated a head can be incorporated in turn, and a coordinator can be incorporated out of its coordination. Without the fact `enabled(heads)` the rules derive no incorporated string.
- `mg.chart.attachment.CovertHeadMovement` extends `HeadMovement` and `mg.chart.spellout.EarlySpellout` with `open_fixed`, for a first argument of the lower head that is pronounced in place and moves covertly, and with `strand_fixed` and `strand_silent_fixed`, for what a head with a licensee leaves behind when it is pronounced in place and moves covertly.
- `mg.chart.attachment.Incorporation` extends `HeadMovement` with the fact `enabled(heads)`, and `mg.chart.attachment.CovertIncorporation` extends `Incorporation` and `CovertHeadMovement`. A chart grammar with head movement extends one of the two.
- `mg.chart.subcategories.MarkedHeadMovement` states head movement for an incorporating selector that bears selectional marks. The selector tests the marks of the head that it incorporates and copies them to its variables, and a chart that uses the signature also extends `Incorporation` for the fact.
- `mg.recognizer.recognize` searches for proofs with head movement, with and without selectional marks, when the `heads` field of its `Rules` record is true and the lexicon has an incorporating selector.
- The example `mg.examples.heads` counts the derivations of strings in which a head is incorporated after further steps of Merge and Move.
- `mg.chart.subcategories` states Torr's subcategorized features over the chart. `Requirements` tests each requirement of a checking feature against the marks of the feature that it checks at Merge and Move, and `Percolation`, which a grammar extends, passes checked marks to the later positions of the checking head that share a variable with it. The example `mg.examples.subcategories` counts the derivations of *he helps him* and of the strings in which one requirement fails.
- `mg.chart.ordered` states Fowlie's minimalist grammars with adjunction over the chart. In `Ordered`, a category is a pair whose second element records the last comparable modifier, and a partial order on categories decides which modifier may attach next. `EmptyHead` adds the case in which both the modifier and the host move. The example `mg.examples.ordered` counts the derivations of strictly ordered prenominal adjectives and of an unordered prepositional phrase.
- `mg.chart.persistence` states Graf and Kostyszyn's persistent licensors and licensees over the chart, in the signatures `Occurrences`, `Counting`, and `Checking`. A licensor counts the ordinary and extended occurrences in its store, and a persistent mover is pronounced at its last landing. The example `mg.examples.occurrences` counts the derivations of multiple fronting with a persistent licensor and of successive cyclic movement with a persistent licensee.
- `mg.chart.secondary` states Schneider's Third Merge over the chart, in the signatures `ThirdMerge`, `Hiding`, `Connection`, and `Reintroduction`. Merge4 hides a pivot in a secondary root, Third Merge connects a selector with a bare pivot, a completed amalgam, or a pivot that must move, and a pivot that moves is released when its host is reintroduced. The example `mg.examples.amalgams` counts the derivations of bare pivots, a Horn amalgam on either side of its selector, extraction out of a pivot, and a parasitic gap.
- The example `mg.examples.readings` pins, each with a test and a control, two places where the chart signatures refuse a derivation that a reading of their sources admits.
- The example `mg.examples.rule_profiles` defines the standard, head-initial, and directional `Rules` records that the other examples share, each following a published formulation.

### Changed

- State explicit proofs as the syntax `mg.derivations.Derivation`, which records lexical and mover indices as integers and pronunciation choices as `Pronunciation` values. `mg.derivations.Tree` is its object sort, with the operations `Tree.eq` and `Tree.fold`.
- Complete a chart item as a goal only at a category that a `goal_category` fact declares. The `complete` rule of `mg` and the `accept` rule of `mg.chart` take this premise in place of a fixed start category, and a grammar adds the fact itself.
- Take a `Rules` record as the first argument of `mg.third.combine`, `mg.third.reconnect`, and `mg.third.raise_chain`, so that Third Merge uses the same Merge and Move settings as the rest of a grammar.
- State Merge and Move in `mg.chart` over a store that holds any number of movers. A `state` item records its head interval, its status, its remaining features, and its store, and every store is built through one combination that enforces the Shortest Move Constraint, with the bound given by a `capacity` fact. The signature `Shortest` sets the bound of one.
- Declare the order of selection and the extraction policy as `direction` and `specifiers` facts, which the signatures `Structural`, `HeadInitial`, `Directional`, `Flexible`, `Transparent`, and `SpecifierIsland` provide. Add the selector `RightSel`, so that `Directional` and `Flexible` state both sides explicitly while `Sel` takes the side that the status of its head determines.
- Move covert, rightward, and successive-cyclic movement to `mg.chart.spellout`, and adjunction, coordination, incorporation, and hypotheses to `mg.chart.attachment`. Covert and rightward movement are enabled by `enabled` facts, which `Covert` and `Rightward` provide.
- Split `mg.chains` into `mg.chains`, which keeps features, expressions, and rules, `mg.locality`, which states the conditions on stores, and `mg.operations`, which states `merge`, `move_at`, `move`, and `link`.
- Split `mg.memory` into `mg.memory`, `mg.memory.leaves`, which provides `ranks` and `locate`, and `mg.memory.movement`, which provides `displacements`. The names `ranks` and `locate` remain available from `mg.memory`. Split the conformance and memory examples into `mg.examples.conformance` and `mg.examples.conformance_extensions`, and into `mg.examples.memory` and `mg.examples.memory_variants`.
- Accept a `Cycle` licensor with selectional marks in `mg.operations.move_at`. Its requirements are tested against the attracted chain, and a marked `Cycle` licensor with no matching chain is removed together with its marks.
- Accept selectional marks in `mg.hypotheses.assume` and `mg.hypotheses.discharge` on the selector, the licensor, the filler, and the initial licensee of the hypothesis. Merge and Move test the marks.
- Derive `Fold` for `mg.chains.Stack` and `mg.chains.Tail`.
- Write an incorporating selector of the chart as a selector around an affix: `Sel(Prefix(g))`, `LeftSel(Prefix(g))`, or `RightSel(Prefix(g))`, and the same with `Suffix`. The affix gives the place of the incorporated head in the union of the two heads, and the selector gives the side on which the rest of the lower phrase stands.
- Give a coordinated state of `mg.chart.attachment.Coordination` the store of its second conjunct, in the order of that store.

### Removed

- Remove the bundled signatures `mg.chart.Standard` and `mg.chart.DirectionalMG`, so that a grammar extends the selection and extraction signatures it needs.
- Remove `mg.chart.LexicalRight`. `Structural` and `Directional` extend `Selection` and state the side of a first argument as a `direction` fact.
- Remove `mg.chains.standard()`, `mg.chains.head_initial()`, and `mg.chains.directional()`. A caller constructs the `Rules` record directly, and the worked profiles are in the example module `mg.examples.rule_profiles`.
- Remove the one-mover `Merge` and `Move` signatures from the root module `mg`, whose `Features` signature the chart extends.

### Fixed

- Percolate checked information in `mg.chains.carry` to coindexed positions that follow a persistent, deferred, or Third Merge feature or a record of earlier checking.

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

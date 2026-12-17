# Changelog

## 0.4.0

- Interpret a checked Merge and Move proof through `mg.derivations.interpretation`, which passes the proof and its derived expression to a semantics that the caller supplies and rejects an unlicensed proof with `InvalidProof`.
- Complete a chart item as a goal only at a category that a `goal_category` fact declares. The `complete` rule of `mg` and the `accept` rule of `mg.chart` take this premise in place of a fixed start category, and a grammar adds the fact itself.
- Remove the bundled signatures `mg.chart.Standard` and `mg.chart.DirectionalMG`, so that a grammar extends the selection and extraction signatures it needs.
- Remove `mg.chains.standard()`, `mg.chains.head_initial()`, and `mg.chains.directional()`. A caller constructs the `Rules` record directly, and the worked profiles are in the example module `mg.examples.rule_profiles`.
- Take a `Rules` record as the first argument of `mg.third.combine`, `mg.third.reconnect`, and `mg.third.raise_chain`, so that Third Merge uses the same Merge and Move settings as the rest of a grammar.
- See the [migration notes](https://github.com/quivers-dev/grammars/blob/main/MIGRATION.md) for the changes a grammar written against 0.3 needs.

The Grammars workspace publishes this version.

## 0.3.0

- Add `mg.memory`, which locates the leaves of a proof in its derived string, orders its nodes as a top-down parser visits them, and reports tenure and size measures of memory usage.
- Check that `locate` reproduces a hand-written alignment of repeated and silent leaves.
- State the Merge, Move, chart, adjunction, coordination, and Third Merge rules as inference rules beside the code that implements them.
- Give every citing module a reference list with DOI links and collect the entries in `REFERENCES.md`.
- Link modules, examples, operations, and mathematical terms to the pages that define them.

## 0.2.0

- Project explicit Merge and Move proofs to a shared derivation tree that retains choices about pronunciation and movement.
- Use the shared location mapping to distinguish repeated uses of a lexical entry and track silent heads.
- Add package overviews and link the literate modules to related operations and examples.

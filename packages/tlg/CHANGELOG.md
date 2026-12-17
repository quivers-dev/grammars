# Changelog

## 0.4.0

- Interpret a checked sequent, proof, and assignment of hypothesis meanings as a categorial sign through `tlg.semantics.interpretation`, which reports why a reading is undefined.
- Replace `tlg.chart.Sentences` and `tlg.grishin.Sentences` with `Goals`, which proves each category that a grammar declares with a `goal_category` fact. `tlg.grishin.Phrases` holds the lexical rules of the Lambek–Grishin chart without a goal.
- Complete `tlg.displacement.PermutationClosure` at the categories declared by `goal_category` facts in place of `S`.
- See the [migration notes](https://github.com/quivers-dev/grammars/blob/main/MIGRATION.md) for the changes a grammar written against 0.3 needs.

The Grammars workspace publishes this version.

## 0.3.0

- Add `tlg.count` with the polarity occurrences, count, and order of a category.
- Report with `balance` whether each atom has the same count on both sides of a sequent, naming the atom and the two counts when it does not.
- Refute an unbalanced sequent without search through `count.search` and `count.prove`, and report when weakening, contraction, expansion, or an additive formula makes the count inapplicable.
- State the inference rules, residuation laws, and translations of every module in mathematical notation.
- Link each citation to its DOI and collect the references in `REFERENCES.md`.

## 0.2.0

- Inspect an explicit proof to recover a shared derivation tree labelled with sequents and inferences.
- Report the first rejected inference with its sequent and child path. Leave lexical locations to the analysis that aligns the proof.
- Add package overviews and link the literate modules to related operations and examples.

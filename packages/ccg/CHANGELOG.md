# Changelog

## 0.4.0

- Interpret a checked CCG proof and its lexical assignment through `ccg.proof.interpretation`, which returns the derived sign or the problem that the proof inspector reports.
- Replace `PredictiveInventory` and `PredictiveSubject` with `SubjectPrediction`, which takes the sentence and subject categories from a `subject_categories` fact. It no longer includes `PredictiveComposition` or declares `NP`, so a grammar extends both signatures and declares its own atoms.
- Remove `ccg.openccg.Composition`. For finite O-CCG composition, extend `ccg.openccg.Schema` and instantiate `rules transfer[n <= k] where n > 0`.
- See the [migration notes](https://github.com/quivers-dev/grammars/blob/main/MIGRATION.md) for the changes a grammar written against 0.3 needs.

The Grammars workspace publishes this version.

## 0.3.0

- Analyze an explicit derivation with `ccg.dependencies` to list which word fills which argument position of which other word, resolving composition, type raising, substitution, and coordination.
- Test whether two derivations of the same words are spuriously ambiguous by comparing their normalized skeletons.
- State each combinatory rule, normal-form policy, and slash-mode condition as a displayed inference or definition beside the code that implements it.
- Relate the choice of rules, degree bounds, and rule restrictions to the generative capacity and parsing complexity of the resulting grammar.
- Cite every source in one format with DOI links, and collect the references of all modules in `REFERENCES.md`.

## 0.2.0

- Inspect an explicit derivation to recover its sign and a shared derivation tree labelled with rule histories and derived signs.
- Report the first rejected step with the relevant input position or span, using the same replay as the proof checker.
- Add package overviews and link the literate modules to related operations and examples.

# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.4.0] - Unreleased

### Added

- `ccg.proof.interpretation` interprets a checked CCG proof and its lexical assignment. It returns the derived sign, or the problem that the proof inspector reports.
- `ccg.proof.trace` replays a proof and builds a value at each node, and `Proof` derives a fold.
- `ccg.skeletons.Arity` is evidence for the arity of a semantic type, and `ccg.skeletons.count` converts it to an integer.
- `ccg.dependencies.pointwise` returns `None` for a negative arity.
- `ccg.normal_form.InertForm` states the policy `Inert` as a chart signature, and `ccg.normal_form.RaisingForm` states the policy `BoundedRaising` as one at degree one, with type raising, coordination and punctuation.
- `ccg.SpineSchema` and its six extensions `InnermostHarmonic`, `InnermostCrossed`, `UniformHarmonic`, `UniformCrossed`, `AnyOppositeHarmonic` and `AnyOppositeCrossed` state the three readings of a mixed spine at degree two as chart signatures.
- `ccg.bounded_normal_form.BoundedThree` states the policy `Bounded` as a chart signature at bound three, and `ccg.bounded_normal_form.Degree` indexes its marks.

### Changed

- **Breaking.** `ccg.dependencies.conjunction(n, c)` is now `conjunction[A](arguments, c)`, which takes the list of the conjuncts' arguments. A client that holds an integer arity calls `pointwise`.
- **Breaking.** `ccg.skeletons.word[a](n)` is now `word[a](arity)`, which takes a value of `Arity(a)`, for instance `ArrowArity(ArrowArity(TruthArity))` for a transitive verb.
- **Breaking.** `inspect`, `inspect_with_changes`, `Judgment`, `Judged`, `Inspection`, `Accepted` and `Rejected` move from `ccg.proof` to the new module `ccg.inspection`.
- **Breaking.** `SubjectPrediction` replaces `PredictiveInventory` and `PredictiveSubject` in `ccg.prediction`. It takes the sentence and subject categories from a `subject_categories` fact. Unlike the signatures it replaces, it neither includes `PredictiveComposition` nor declares `NP`, so a grammar extends both `SubjectPrediction` and `PredictiveComposition` and declares its own atoms.

### Removed

- **Breaking.** `ccg.openccg.Composition` is removed. For finite O-CCG composition, extend `ccg.openccg.Schema` and instantiate `rules transfer[n <= k] where n > 0`.

### Fixed

- A lexical skeleton can no longer state an arity that disagrees with its semantic type, which previously selected the wrong pointwise coordination without an error.

### Fixed

- A lexical skeleton can no longer state an arity that disagrees with its semantic type, which previously selected the wrong pointwise coordination without an error.

## [0.3.0] - 2026-12-13

### Added

- `ccg.dependencies` analyzes an explicit derivation and lists which word fills which argument position of which other word. It resolves composition, type raising, substitution, and coordination.
- A test of whether two derivations of the same words are spuriously ambiguous, which compares their normalized skeletons.
- A displayed inference or definition for each combinatory rule, normal-form policy, and slash-mode condition, beside the code that implements it.
- A section of the root module that relates the choice of rules, degree bounds, and rule restrictions to the generative capacity and parsing complexity of the resulting grammar.
- One citation format with DOI links for every source, and a `REFERENCES.md` that collects the references of all modules.

## [0.2.0] - 2026-12-12

### Added

- An inspector for an explicit derivation, which recovers its sign and a shared derivation tree labelled with rule histories and derived signs.
- A report of the first rejected step with the relevant input position or span, computed by the same replay as the proof checker.
- Package overviews, and links from the literate modules to related operations and examples.

## [0.1.0] - 2026-12-11

### Added

- Initial release.

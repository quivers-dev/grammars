# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.4.0] - 2027-01-01

### Added

- `ccg.modal.ModalReified` quotes a chart item as a category and a slash mode as a restriction. In grammars extending `Inventory`, declare additional modes with `atoms Name : Mode`.
- `ccg.raising.LexicalRaising` raises marked lexical entries. Extend `TypeRaising` instead to allow a coordinated expression bearing the same marker to raise.
- `ccg.readings` assigns each proof that a chart finds a lambda term indexed by the semantic type of its category. It defines the index `Ty`, the family `Reading` and one operation for each rule, which a grammar attaches to its chart in an `interpret` declaration. `ccg.prediction` defines the operations for the predictive rules.
- `ccg.readings.right_apply`, `left_apply`, `right_compose` and `left_compose` interpret application and composition of degree one in a certificate. `ccg.examples.certificates` and `ccg.examples.derivations` read the skeleton and the meaning of a checked certificate with them.
- `ccg.proof.verdict` reads the result of `Certificate.check` or `Certificate.search` on a Boolean chart as a `Verdict`: `Valid`, `Proved`, `Refuted`, `Incomplete`, `Malformed`, or `Rejected` with the path to the refused step and the reason. `ccg.proof.path_of` and `ccg.proof.accepts` read a verdict.
- `ccg.SameTargetCrossed` admits crossed composition only between functors that share their target, with the target derived by rules.
- `ccg.analysis.normal_skeleton` and `ccg.analysis.dependencies_of` read an analysis.
- `ccg.skeletons` interprets each proof that a chart finds with one variable per word. A `Skeleton` holds a reading and an arity, `ccg.skeletons.word(position, arity)` builds the skeleton of a word, and each rule has an operation. In an `interpret` declaration, the operation for a lexical entry reads the position from its static arguments `[i : Nat, j : Nat]`.
- `ccg.skeletons.Arity` is evidence for the arity of a semantic type, and `ccg.skeletons.count` converts it to an integer.
- `ccg.dependencies.pointwise` returns `None` for a negative arity.
- `ccg.normal_form.InertForm` is a chart signature in which the result of a composition of positive degree is the primary premise of no rule, and `ccg.normal_form.RaisingForm` states the restrictions on raised, coordinated and punctuated premises as one at degree one, with type raising, coordination and punctuation.
- `ccg.SpineSchema` and its six extensions `InnermostHarmonic`, `InnermostCrossed`, `UniformHarmonic`, `UniformCrossed`, `AnyOppositeHarmonic` and `AnyOppositeCrossed` state the three readings of a mixed spine at degree two as chart signatures.
- `ccg.bounded_normal_form.BoundedThree` states constraints 1-3 of Hockenmaier and Bisk (2010, §4.1) as a chart signature at bound three, and `ccg.bounded_normal_form.Degree` indexes its marks.
- `ccg.dependencies.conjunction` forms a pointwise conjunction over the list of arguments. Use `pointwise` when only the arity is known.
- `ccg.readings.Combinators` is a notation for the lambda terms of the rules: `f ∘₁ g` for composition, `f ▷₁ g` for D and `f ▶₁ g` for prediction, each at degrees one through three, `f ⊛ g` for substitution, `↑ a` for raising, `f ⋉ a` for subject prediction and `c ⋊ g` for a pending conjunct.
- `ccg.dependencies.Relation` is the deduction that derives the dependencies of a normal skeleton.
- `ccg.prediction.SubjectPrediction` reads the categories of the sentence and subject from a `subject_categories` fact. It neither includes `PredictiveComposition` nor declares `NP`, so a grammar extends both signatures and declares its own atoms.
- `ccg.permissions` derives the test on a pair of slash modes from the rule instances of `ccg.modal.ModalComposition`. `Modality` states the four permissions as values, `entry` gives the name of each in the signatures, and `intersection` gives the permission that the test grants to a pair.
- The example `ccg.examples.readings` attaches typed readings and skeletons to small grammars and checks the meaning and the dependencies of the proofs that the chart finds.

### Changed

- `ccg.examples.readings` and `ccg.examples.derivations` interpret each listed proof through the fold derived for the proof listing of an interpretation, and the test of `ccg.permissions` counts the proofs of its chart in the same way.
- **Breaking.** `BinaryCoordination`, `TypeRaising` and `Punctuation` move from `ccg` to `ccg.raising`.
- **Breaking.** `PredictionSchema`, `PredictiveComposition` and `GeneralizedPrediction` move from `ccg` to `ccg.prediction`.
- **Breaking.** `known`, `licenses` and `result_mode` move from `ccg.modal` to `ccg.permissions`.
- **Breaking.** `Tag`, `DegreeTwo`, `GeneralizedNormalForm` and `BoundedTwo` move from `ccg.normal_form` to `ccg.bounded_normal_form`.
- **Breaking.** `analyze`, `Analysis` and `equivalent` move from `ccg.dependencies` to the new module `ccg.analysis`. `analyze(skeleton)` takes the skeleton term of one proof, which the skeleton interpretation of a chart assigns, and `Analysis` has the single constructor `Analyzed(normal, dependencies)`. `equivalent` compares the normal skeletons.

### Removed

- **Breaking.** `ccg.PredictiveInventory` and `ccg.PredictiveSubject` are removed. Extend `ccg.prediction.SubjectPrediction` and state the sentence and subject categories as a `subject_categories` fact.
- **Breaking.** `ccg.semantics.HarmonicComposition`, `CrossedComposition` and `Composition` are removed. For chart composition use `ccg.Composition` or `ccg.CrossedComposition` and interpret proofs with `interpret`. The signatures for four-place spans with application, binding and quotation remain available from `ccg.semantics`, which re-exports them from `std.grammar.ccg.semantics`.
- **Breaking.** `ccg.semantics.sign_category` is removed. `ccg.semantics` re-exports `Sign`, `meaning`, and `normal_meaning` from `std.grammar.ccg.semantics`. For a category from the standard library, use its `sign_category` directly.
- **Breaking.** The proof checker is removed: `ccg.proof.check`, `check_with_changes`, `inspect`, `inspect_with_changes`, `Proof`, `Problem`, `Conversion`, `Judgment` and `Inspection`; `ccg.normal_form.History`, `Policy` and `allows`; `ccg.rules.compose`, `substitute`, `Spine` and `Crossing`; and `ccg.dependencies.analyze_with_changes`. A grammar states its restrictions in its chart, as rule instances, modes, normal-form signatures and unary rules for type changes, checks a derivation as a certificate of that chart with `Certificate.check`, and reads the result with `ccg.proof.verdict`. The signs of the accepted proofs come from an interpretation of the chart through `parse_proofs`.
- **Breaking.** `ccg.openccg.Composition` is removed. For finite O-CCG composition, extend `ccg.openccg.Schema` and instantiate `rules transfer[n <= k] where n > 0`.
- The example `ccg.examples.inspection` is removed with the proof checker. `ccg.examples.certificates` finds a proof of a sentence, checks an offered proof against its input, and checks one rule step, each as a certificate of a chart.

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

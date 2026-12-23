# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.4.0] - Unreleased

The Grammars workspace publishes this version.

### Added

- Add `categorial.interpretation.map_sign` to interpret a categorial sign using its category and term.
- Add `featured`, which builds an atom from its name and a bundle of `grammar.features` and writes an atom without features as `Atom`.

### Changed

- **Breaking.** A feature bundle of `Categories` is nonempty: `Last(k, v)` ends it in place of `Empty`, so `Atom(p)` is the only representation of an atom without features. `bundle` returns `D.None` for the empty bundle of `grammar.features`, and `FeatureConflict` holds the two bundles as bundles of `grammar.features`.

## [0.3.0] - 2026-12-13

### Added

- Add `categorial.structure` with the shape, target, argument spine, arity, and order of a category.
- List the occurrences of atomic categories with their polarities, and compute the count of each.
- Check whether a sequence of categories balances against a succedent, and whether a category lies in the multiplicative fragment for which balance is necessary for derivability.
- State the categories, unification, and deduction rules mathematically in each literate module, with cross-links between modules and examples.
- Collect the cited works, with DOI links, in `REFERENCES.md`.

## [0.2.0] - 2026-12-12

### Added

- Explain category unification failures with a path and the incompatible connective, direction, mode, atom, or feature bundle.
- Add package overviews and link the literate modules to related operations and examples.

### Changed

- Use the same unification rules for the diagnostic and optional-result interfaces.

## [0.1.0] - 2026-12-11

### Added

- Initial release.

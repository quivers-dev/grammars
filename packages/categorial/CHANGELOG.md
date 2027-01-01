# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.4.0] - 2027-01-01

### Added

- `SortedModalities` distinguishes categories from modes in the chart. Extend `SortedReified` and use `modes` to quote each mode in your grammar, or call `sorted_quote` to quote all constructors of a new signature.
- Add `categorial.interpretation.map_sign` to interpret a categorial sign using its category and term.
- Add `featured`, which builds an atom from its name and a bundle of `grammar.features` and writes an atom without features as `Atom`.
- `categorial.rules` provides the application, composition, product, and modality signatures that grammars can extend. `Reified` quotes chart items as categories.
- `categorial.structure.measure` folds a category with an algebra on shapes, and `subcategories` lists a category and its proper subcategories.
- `categorial.category` defines the categories and the operations that build, decompose, and rebuild them. `categorial.compatibility` defines unification, the diagnostic for a failed unification, and the tests of compatibility. `categorial` exports both modules together with `categorial.rules`.
- The example `laws` checks the inverse laws of the category operations, the laws of unification, and the balance of the rules as properties over drawn categories.

### Changed

- **Breaking.** `Featured` takes a nonempty `categorial.category.Bundle`. End its list of features with `Last(k, v)`. To start from a `grammar.features.Bundle`, call `featured`, which returns `Atom` for an empty bundle.
- **Breaking.** `categorial.structure.Shape` takes the type of its operands, and `shape` returns a `Shape[Category]`. Write `Shape[Category]` for the shape of a category.

### Removed

- **Breaking.** Replace `Over(X, Y)`, `Under(X, Y)`, and `Times(X, Y)` in expressions and patterns with `Forward(Plain, X, Y)`, `Backward(Plain, X, Y)`, and `Tensor(Plain, X, Y)`, respectively.
- **Breaking.** The notations in `categorial.notation` quote a `Category` directly. Use the quotation in place of applying `category` to a term of `Formula`.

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

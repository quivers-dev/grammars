# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.4.0] - 2026-12-30

### Added

- Add `grammar.interpretation`, whose interpreters take a grammar's evidence for a reading to a meaning or a typed diagnostic, with operations that transform and compose interpreters while keeping the original diagnostics.
- Add `grammar.Goals` so a chart can declare the categories it seeks.
- Add three Boolean deductions. `grammar.sorts.Subtypes` derives the order on the sorts of a hierarchy, `grammar.structures.closure.Congruence` identifies the nodes that a description requires to coincide, and `grammar.structures.closure.Reach` derives the nodes accessible from a root.

### Changed

- `grammar.Chart` is `std.grammar.Chart`, which this package re-exports. A deduction that extends both `grammar.yield.Concatenate` and `std.grammar.ccg.Application` has one `span` and one `S`.
- `grammar.derivation.fold` computes the address of each node through the derived `Tree.fold`. Each daughter extends its mother's address by its position among its siblings.
- `grammar.features.Bundle` is the sort `Features.Bundle` of the syntax `grammar.features.Features`. Use `Features.Bundle.fold` to fold over the fields of a bundle.
- `grammar.address` re-exports two modules. `grammar.address.trees` provides `label`, `children`, `subtree`, `label_at`, `replace`, `equal`, `size`, `depth`, and `domain`, and `grammar.address.relations` provides `common_ancestor`, `dominates`, `properly_dominates`, `precedes`, `parent`, `branching_ancestor`, and `c_commands`.
- `grammar.structures` re-exports `grammar.structures.graphs`, which declares `Fact`, `Graph`, and `Cycles` and provides `rooted`, `label`, `follow`, `walk`, `at`, `shared`, and `outgoing`. `grammar.structures` itself provides `solve`, `unify_at`, `unify_path`, `unify`, `project`, and `nodes`.

### Removed

- **Breaking.** `grammar.notation.Attributes` quotes a `Bundle` directly. Use the quotation itself wherever you called `grammar.notation.bundle` on a term of `grammar.notation.Description`.
- **Breaking.** A deduction that binds variables in a meaning declares `binders Lam` in place of extending `grammar.sign.Binding`.

## [0.3.0] - 2026-12-13

### Added

- Add `grammar.address`, which names the nodes of a derivation tree by Gorn address: select or replace the subtree at an address, compare two trees, and compute a tree's size, depth, and domain.
- Test dominance, precedence, and c-command between two addresses, and find their lowest common ancestor and lowest branching ancestor.
- Add a binding example that uses c-command to separate a subject from a possessor as the antecedent of a reflexive.
- State the mathematics behind each module in LaTeX: inference rules for chart items, the order-theoretic definitions of unification, subsumption, and generalization, and the semantics of regular path expressions.
- Cite sources in one author-year format with DOI links, and collect them in `REFERENCES.md`.

## [0.2.0] - 2026-12-12

### Added

- Add parameterized derivation trees, with input token indices and silent boundaries separate from proof addresses.
- Inspect leaves, remap locations, validate alignment, or fold over a derivation with user-defined computations.
- Add package overviews and link the literate modules to related operations and examples.

## [0.1.0] - 2026-12-11

### Added

- Initial release.

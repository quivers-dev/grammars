# Grammars

Grammar formalisms differ in what they take a derivation to be. In
[combinatory categorial grammar](https://en.wikipedia.org/wiki/Combinatory_categorial_grammar)
(CCG; [Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001)), it is a
tree of combinator applications; in type-logical grammar
([Moortgat, 1997](https://doi.org/10.1016/B978-044481714-3/50005-9)), a proof in
a substructural logic; and in
[minimalist grammar](https://en.wikipedia.org/wiki/Minimalist_grammar)
([Stabler, 1997](https://doi.org/10.1007/BFb0052152)), a sequence of Merge and
Move steps that check features. But a parser, a semantics, or a measure of
processing difficulty asks similar questions of all three: which strings are
derived and with what weight, whether a given derivation is well formed, and
what structure it has.

This workspace contains [QVR](https://quivers.dev) packages for these three
formalisms, together with the two packages they share. `grammar` defines chart
items, feature structures, signs, and derivation trees without reference to any
formalism, and `categorial` defines the slash categories that CCG and
type-logical grammar have in common. Each formalism's package then adds its own
rules, a checker for explicit derivations, and an interpretation of the
derivations that the checker accepts.

| Package | Provides |
| --- | --- |
| [grammar](packages/grammar/README.md) | Chart items, goal categories, feature structures, signs, derivation trees, and an interface for interpretation |
| [categorial](packages/categorial/README.md) | Categories, feature unification, category notation, and interpretation of categorial signs |
| [ccg](packages/ccg/README.md) | CCG rules, proofs, and semantic composition |
| [mg](packages/mg/README.md) | Minimalist grammar derivations, recognition, and dependencies |
| [tlg](packages/tlg/README.md) | Type-logical grammars, structural rules, and proof search |

## Use a package

Install [Quivers](https://quivers.dev), then run `qvr add` with the member name in
the project that uses it. To depend on the five members together, use the
[`grammars` workspace](https://quivers.dev/packages/). Each workspace release
pins the member versions tested together.

The [migration notes](MIGRATION.md) list the changes that a grammar written
against the separately released 0.3 packages needs.

## Check the source

With Quivers 0.90.0 installed, run `qvr ci layout`, then run
`qvr ci source --member grammar` or substitute another member name. The source
check links siblings by path and runs the member's literate tests.

[Releasing](RELEASING.md) describes the publication checks. The
[changelog](CHANGELOG.md) lists the member versions for each workspace release.

## References

- Moortgat, M. (1997). Categorial type logics. In J. van Benthem & A. ter Meulen (Eds.), *Handbook of logic and language* (pp. 93–177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)
- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
- Steedman, M. (2000). *The syntactic process*. MIT Press. [doi:10.7551/mitpress/6591.001.0001](https://doi.org/10.7551/mitpress/6591.001.0001)

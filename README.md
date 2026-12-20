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

## Getting started

Use Python 3.14 and Quivers 0.92.0 with its `layers` extra. In this checkout, `qvr ci layout` lists the members. The [A shared first-order proof](examples/linear_proof/src/linear_proof.qvr.md) gives the expected result of its calculation.

## Packages

| Member | Purpose | Direct siblings |
| --- | --- | --- |
| [`grammar`](packages/grammar/README.md) | Declares the span item and goal category that grammar formalisms share, and quotes signature atoms so computations can inspect categories. | None |
| [`categorial`](packages/categorial/README.md) | Defines categories with slashes, products, and modalities, their unification with diagnostics, and deduction signatures for grammars to extend. | `grammar` |
| [`ccg`](packages/ccg/README.md) | Offers the combinatory rules of CCG as chart signatures that a grammar selects and bounds independently of its lexicon. | `categorial`, `grammar` |
| [`mg`](packages/mg/README.md) | The formalism, the feature notation shared by the chart signatures, and a generator of typed slots for licensees. | `grammar` |
| [`tlg`](packages/tlg/README.md) | Weighted forward rules for application, composition, currying, and products, for counting derivations under any semiring. | `categorial`, `grammar` |

## Examples

- [A shared first-order proof](examples/linear_proof/src/linear_proof.qvr.md) uses `examples/linear_proof`. Run `qvr ci source --member linear_proof` to check the client.

## Development

Run `qvr ci layout` at the workspace root and `qvr ci source --member MEMBER` for each member and registered application. The source check stages sibling dependencies by path and runs the literate examples. Reusable libraries resolve their dependencies afresh.

### Use a package

Install [Quivers](https://quivers.dev), then run `qvr add` with the member name in
the project that uses it. To depend on the five members together, use the
[`grammars` workspace](https://quivers.dev/packages/). Each workspace release
pins the member versions tested together.

### Check the source

With Quivers 0.90.0 installed, run `qvr ci layout`, then run
`qvr ci source --member grammar` or substitute another member name. The source
check links siblings by path and runs the member's literate tests.

[Releasing](README.md) describes the publication checks. The
[changelog](CHANGELOG.md) lists the member versions for each workspace release.

### References

- Moortgat, M. (1997). Categorial type logics. In J. van Benthem & A. ter Meulen (Eds.), *Handbook of logic and language* (pp. 93–177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)
- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
- Steedman, M. (2000). *The syntactic process*. MIT Press. [doi:10.7551/mitpress/6591.001.0001](https://doi.org/10.7551/mitpress/6591.001.0001)

## Releases

A workspace release records its Git commit and the selected version of each
member. Set member versions in their `qvr.toml` files and the workspace
version in `.github/qvr-ci.toml`.

### What runs before a release?

On pull requests and pushes to `main`, the layout job checks the member
manifests. The source job builds each member against its path-linked
siblings and runs its literate checks on Linux and macOS. The setup action
names the released Quivers version.

### What happens when I publish a GitHub release?

1. Set each changed member's version and changelog, raise dependency
   minimums where required, and set the workspace version in
   `.github/qvr-ci.toml`.
2. Merge to `main` and wait for the layout job and every member's source job
   to pass on the merge commit.
3. Tag that commit `vMAJOR.MINOR.PATCH` and publish a stable GitHub
   release. For the initial release, save the notes as `release-notes.md`
   and use these commands.

   ```sh
   git tag -a v0.1.0 -m "Grammars 0.1.0"
   git push origin v0.1.0
   gh release create v0.1.0 --verify-tag --title "Grammars 0.1.0" --notes-file release-notes.md
   ```

4. The verified-tag job writes a publication plan, and the publisher then
   writes the member records before the workspace record. Publication starts
   without an approval step, so publish the GitHub release only when the
   members are ready.
5. The public verification job installs the published workspace and its
   members in a fresh consumer.

A publication resumed after an interruption reuses records that already
match the plan's source and versions.

### Which tags identify members?

The imported `<member>/vMAJOR.MINOR.PATCH` tags point to the original
publication commits. The two `tlg` recovery tags retain their original
commits as well. For a new member version, tag the workspace release commit
that first publishes it. Use only the workspace's `vMAJOR.MINOR.PATCH` tag
to create a GitHub release.

### Which credential does GitHub need?

Set `QVR_ATPROTO_APP_PASSWORD` as a secret in the `package-index`
environment using a dedicated app password for `quivers.dev`. Configure the
environment to permit only version tags.
Only the publishing step receives the password. [Package publication and grants](https://quivers.dev/reference/qvr/packages/#publish-and-grant-a-name)

### How do I record where the packages come from?

[Workspace provenance](https://quivers.dev/reference/qvr/packages/#workspace-provenance) records that the workspace gathers packages that were first published separately. The claim names published releases, so write it after the first workspace release is verified. Check it with `--dry-run`, then run the command again without that option.

```sh
qvr provenance workspace --kind gathered \
  --from @quivers.dev/grammar@0.3.0 --from @quivers.dev/categorial@0.3.0 \
  --from @quivers.dev/ccg@0.3.0 --from @quivers.dev/mg@0.3.0 --from @quivers.dev/tlg@0.3.0 \
  --to @quivers.dev/grammars@0.1.0 --dry-run
```

See the [workspace changelog](CHANGELOG.md) for changes shared by its members.

## License

[Workspace license](LICENSE). Member READMEs identify their applicable licenses.

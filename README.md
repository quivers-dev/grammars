# Grammars

[![Check](https://github.com/quivers-dev/grammars/actions/workflows/check.yml/badge.svg?branch=main)](https://github.com/quivers-dev/grammars/actions/workflows/check.yml)

Grammar formalisms differ in what they take a derivation to be. In
[combinatory categorial grammar](https://en.wikipedia.org/wiki/Combinatory_categorial_grammar)
(CCG; [Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001)), a derivation is a tree of combinator applications. In
type-logical grammar ([Moortgat, 1997](https://doi.org/10.1016/B978-044481714-3/50005-9)), it is a proof in a substructural logic. In
[minimalist grammar](https://en.wikipedia.org/wiki/Minimalist_grammar)
([Stabler, 1997](https://doi.org/10.1007/BFb0052152)), it is a sequence of Merge
and Move steps that check features. But a parser, a semantics, or a measure of
processing difficulty asks similar questions of all three: which strings are
derived and with what weight, whether a given derivation is well formed, and
what structure it has.

This workspace contains [QVR](https://quivers.dev) packages for selected
variants of these three formalisms, together with the two packages they share.
`grammar` defines chart items, feature structures, signs, and derivation trees
without reference to any formalism, and `categorial` defines the slash
categories that CCG and type-logical grammar have in common. Each formalism's
package then adds its own rules, a checker for explicit derivations, and an
interpretation of the derivations that the checker accepts.

The collection covers CCG, minimalist grammar, and type-logical grammar. It
contains no parser for context-free or probabilistic context-free grammars and
no implementation of dependency grammar, tree-adjoining grammar, HPSG, or LFG,
though `grammar` does provide the typed feature structures on which
unification-based formalisms are built. The packages implement formalisms, and
the lexicons in their examples are small fragments, so none of them is a
broad-coverage grammar of a language.

## Getting started

Use Python 3.14 and Quivers 0.100.0 with its `layers` extra, installed for
instance by `python -m pip install 'quivers[layers]>=0.100'`. From the root of
a checkout, `qvr ci layout` checks the manifests and lists the five members
and the `linear_proof` client. Then run `qvr ci source --member linear_proof`, which stages the
dependencies of [A shared first-order proof](examples/linear_proof/src/linear_proof.qvr.md)
by path and runs it. The expected result is that both of its tests pass.

### Use a package

Install [Quivers](https://quivers.dev) with the `layers` extra using Python
3.14 or later, and run `qvr add` from the directory that contains the
project's `qvr.toml`, with the name of one package, as `grammars/ccg` below,
or with `--workspace` for every member.

```sh
python -m pip install 'quivers[layers]>=0.100'
qvr add grammars/ccg
qvr add --workspace grammars
```

The [`grammars` workspace](https://quivers.dev/packages/) holds the five
members together, and each workspace release pins the member versions tested
together.

## Packages

The table gives each member's purpose and the sibling packages on which it
depends directly. No member is optional, and `tlg` also depends on the
`logics/linear_logic` and `logics/substructural_logic` packages of the
[Logics workspace](https://github.com/quivers-dev/logics).

| Member | Purpose | Direct siblings |
| --- | --- | --- |
| [`grammar`](packages/grammar/README.md) | Chart items, goal categories, quotation of signature atoms, feature structures, signs, derivation trees, and a type for interpreters. | None |
| [`categorial`](packages/categorial/README.md) | Categories with slashes, products, and modalities, their unification with diagnostics, category notation, interpretation of categorial signs, and deduction signatures for grammars to extend. | `grammar` |
| [`ccg`](packages/ccg/README.md) | The combinatory rules of CCG as chart signatures that a grammar selects and bounds independently of its lexicon, with proofs and semantic composition. | `categorial`, `grammar` |
| [`mg`](packages/mg/README.md) | Minimalist grammar derivations, recognition, and dependencies, with the feature notation that the chart signatures share and a generator of typed slots for licensees. | `grammar` |
| [`tlg`](packages/tlg/README.md) | Type-logical grammars with structural rules and proof search, including weighted forward rules for application, composition, currying, and products that count derivations under any semiring. | `categorial`, `grammar` |

## Examples

- [A shared first-order proof](examples/linear_proof/src/linear_proof.qvr.md)
  asks whether a proof term that `tlg` accepts as the analysis of a sentence is
  also accepted, unchanged, by the first-order linear logic checker of
  `linear_logic`. It uses `categorial`, `tlg`, and `linear_logic`. Run it with
  `qvr ci source --member linear_proof`.

## Development

Members are in `packages/<name>`, and the clients that use them from outside
are in `examples/<name>`. Each module is a literate `.qvr.md` file under the
member's `src` directory, and Quivers reads these files directly. The
`qvr.toml` of a member names each sibling by publisher, workspace and member,
as in `@did:plc:f5ikyd5ukm7tugfwrqb5mbpq/grammars/grammar`, with its version. The
source check instead stages those siblings by path, so a change to one member
is tested against the working copies of the others. Reusable libraries track
no lockfile and resolve their dependencies afresh.

Run `qvr ci layout` at the workspace root and `qvr ci source --member MEMBER`
for each member and each registered client. The source check locks and builds
the member, runs the literate tests and examples, and runs the Python tests
in `checks/` when the package defines them.

### Check the source

With Quivers 0.100.0 installed, run `qvr ci layout`, then run
`qvr ci source --member grammar` or substitute another member name. The checks
need no data beyond the repository, and continuous integration runs them on
Linux.

## Releases

A workspace release records its Git commit and the selected version of each
member. Set member versions in their `qvr.toml` files and the workspace
version in `.github/qvr-ci.toml`. The [changelog](CHANGELOG.md) lists the
member versions for each workspace release, and each member's own changelog
records the changes its users can observe.

### Checks before a release

On pull requests and pushes to `main`, the layout job runs `qvr ci layout`,
which checks the manifests and lists the five members and the `linear_proof`
client. One source job for each of the six then runs `qvr ci source` on
Linux, with the siblings of the member staged by path. Every job installs the
Quivers release named in
[the setup action](.github/actions/setup-qvr/action.yml), and the source
check reads the Logics packages at the release commit pinned in
[the CI configuration](.github/qvr-ci.toml).

On pull requests, a further job runs four clients from the gallery of that
Quivers release against the packages of the checkout. Two jobs run only when
started by hand. The first makes six changes, one at a time, to the modules
that the
[MG recognition examples](packages/mg/src/mg/examples/recognition.qvr.md)
import, and it requires each change to falsify the assertion predicted for
it. The second runs five counting tests of the MG charts, each in a fresh
process, and reports the peak memory of each.

### Publishing a GitHub release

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

### Member tags

The imported `<member>/vMAJOR.MINOR.PATCH` tags point to the original
publication commits. The two `tlg` recovery tags retain their original
commits as well. For a member version that the workspace is the first to
publish, tag the workspace release commit. Use only the workspace's
`vMAJOR.MINOR.PATCH` tag to create a GitHub release.

### Publishing credential

Set `QVR_ATPROTO_APP_PASSWORD` as a secret in the `package-index`
environment using a dedicated app password for `quivers.dev`. Configure the
environment to permit only version tags. Only the publishing step receives
the password. See
[Package publication and grants](https://quivers.dev/reference/qvr/packages/#publish-and-grant-a-name).

### Workspace provenance

Grammars 0.1.0 gathers the five packages listed in the
[workspace changelog](CHANGELOG.md#lineage). The
[provenance declaration](.github/provenance/gather-grammars.json) names
the last standalone release of each. Review the declaration with the
publication plan. `qvr ci publish` records the claim after publishing the
workspace release, and `qvr ci verify` checks it.

## License

The workspace is released under the MIT License, copyright Aaron Steven White
([LICENSE](LICENSE)). Each member directory contains its own copy of the
license, and its README links to that copy.

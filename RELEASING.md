# Releasing a version

A workspace release records its Git commit and the selected version of each
member. Set member versions in their `qvr.toml` files and the workspace
version in `.github/qvr-ci.toml`.

## What runs before a release?

On pull requests and pushes to `main`, the layout job checks the member
manifests. The source job builds each member against its path-linked
siblings and runs its literate checks on Linux and macOS. The setup action
names the released Quivers version.

## What happens when I publish a GitHub release?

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

## Which tags identify members?

The imported `<member>/vMAJOR.MINOR.PATCH` tags point to the original
publication commits. The two `tlg` recovery tags retain their original
commits as well. For a new member version, tag the workspace release commit
that first publishes it. Use only the workspace's `vMAJOR.MINOR.PATCH` tag
to create a GitHub release.

## Which credential does GitHub need?

Set `QVR_ATPROTO_APP_PASSWORD` as a secret in the `package-index`
environment using a dedicated app password for `quivers.dev`. Configure the
environment to permit only version tags.
Only the publishing step receives the password. [Package publication and grants](https://quivers.dev/reference/qvr/packages/#publish-and-grant-a-name)

## How do I record where the packages come from?

[Workspace provenance](https://quivers.dev/reference/qvr/packages/#workspace-provenance) records that the workspace gathers packages that were first published separately. The claim names published releases, so write it after the first workspace release is verified. Check it with `--dry-run`, then run the command again without that option.

```sh
qvr provenance workspace --kind gathered \
  --from @quivers.dev/grammar@0.3.0 --from @quivers.dev/categorial@0.3.0 \
  --from @quivers.dev/ccg@0.3.0 --from @quivers.dev/mg@0.3.0 --from @quivers.dev/tlg@0.3.0 \
  --to @quivers.dev/grammars@0.1.0 --dry-run
```

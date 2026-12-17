# Migrating from the 0.3 packages

The packages `grammar`, `categorial`, `ccg`, `mg`, and `tlg` were released
separately up to version 0.3.0. From version 0.4.0 they are members of this
workspace, and the five members depend on each other at 0.4.0. A project that
uses more than one of them thus moves all of them to 0.4.0 together: we update
the version requirement of each member in the project's `qvr.toml` and run
`qvr lock` again.

The changes below are the ones that can stop a 0.3 grammar from building or
change what it derives. Additions that leave existing code valid are listed in
each member's changelog.

## Goal categories

In 0.3, several chart signatures completed a derivation only at the category
$S$. In 0.4, they complete it at any category that a `goal_category` fact
declares, through the signature `grammar.Goals`. A grammar that extends one of
these signatures thus declares its goal itself, most simply with a rule that
has no premises:

```qvr
rule requested_goal : |- goal_category(S)
```

A grammar can declare several goal categories in this way, or supply the fact
at query time instead. Without any `goal_category` fact, the affected
signatures derive no goal item. The signatures concerned are the following.

| Package | 0.3 | 0.4 |
| --- | --- | --- |
| `mg` | `Merge` and `Move` complete at $S$ | `complete` requires `goal_category` |
| `mg` | `mg.chart` accepts a state of category $S$ | `accept` requires `goal_category` |
| `tlg` | `tlg.chart.Sentences` | `tlg.chart.Goals` |
| `tlg` | `tlg.grishin.Sentences` | `tlg.grishin.Phrases` and `tlg.grishin.Goals` |
| `tlg` | `tlg.displacement.PermutationClosure` finishes at $S$ | `finish` requires `goal_category` |

In `tlg.grishin`, the 0.3 signature `Sentences` combined the phrase rules with
the request for a sentence. In 0.4, `Phrases` holds the phrase rules and
`Goals` extends it with the request for a declared goal. A grammar that
extended `Sentences` extends `Goals` and declares its goal; the signature `LG`
already extends `Goals`.

## `ccg`

The signatures `PredictiveInventory` and `PredictiveSubject` are replaced by
`SubjectPrediction`. The 0.3 signatures fixed the sentence category as $S$ and
the subject category as $NP$, and `PredictiveSubject` included
`PredictiveComposition`. `SubjectPrediction` reads both categories from a
`subject_categories(Sentence, Subject)` fact, extends only
`categorial.Categorial`, and declares no category atoms. A grammar that
extended `PredictiveSubject` thus extends `PredictiveComposition` and
`SubjectPrediction`, declares `NP` among its atoms, and supplies the fact. The
[prediction example](packages/ccg/ccg/examples/prediction.qvr.md) does so as
follows, where `Inventory` is its own signature that extends
`PredictiveComposition` and declares `NP`.

```qvr
deduction Subject[W = std.semiring.Counting] : Token -> Token [start=S, depth=8]
    extends Inventory, C.SubjectPrediction
    atoms requested_subject
    rule configure_subject : requested_subject(Sentence, SubjectCat) |- subject_categories(Sentence, SubjectCat)
    lexicon Entries
```

The example then passes the fact `requested_subject(S, NP)` to
`Subject.goals` with the sentence, so that the two categories are chosen at
query time.

The signature `ccg.openccg.Composition` is removed. It was
`ccg.openccg.Schema` instantiated at degrees 1 to 3, and a grammar obtains the
same rules, or a different bound $k$, by extending `Schema` with
`rules transfer[n <= k] where n > 0`.

## `mg`

The bundled chart signatures `mg.chart.Standard` and `mg.chart.DirectionalMG`
are removed. A grammar extends the selection, extraction, and movement
signatures they combined:

| 0.3 | 0.4 |
| --- | --- |
| `extends C.Standard` | `extends C.Structural, C.Transparent, C.Movement` |
| `extends C.DirectionalMG` | `extends C.Directional, C.SpecifierIsland, C.Movement` |

The functions `mg.chains.standard()`, `mg.chains.head_initial()`, and
`mg.chains.directional()` are removed. A caller constructs the `Rules` record
directly. The three records they returned are the following, and the example
module [`mg.examples.rule_profiles`](packages/mg/mg/examples/rule_profiles.qvr.md)
defines them for the examples.

```qvr
{order = Structural, locality = UniqueAtMove, specifiers = Transparent, heads = false, covert = false, rightward = false}
{order = HeadInitial, locality = Capacity(1), specifiers = Transparent, heads = false, covert = false, rightward = false}
{order = Directional, locality = Capacity(1), specifiers = Island, heads = false, covert = false, rightward = false}
```

The Third Merge operations `mg.third.combine`, `mg.third.reconnect`, and
`mg.third.raise_chain` take a `Rules` record as their first argument. In 0.3,
they applied the rules of `standard()`, and passing the first record above
reproduces that behavior.

## Interpretation

Each formalism now interprets a checked derivation through the interface of
[`grammar.interpretation`](packages/grammar/grammar/interpretation.qvr.md).
The functions are `ccg.proof.interpretation`,
`mg.derivations.interpretation`, and `tlg.semantics.interpretation`, and
`categorial.interpretation.map_sign` maps the meaning of a sign. These are
additions, and code written against the 0.3 proof checkers continues to work.

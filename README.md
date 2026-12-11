# Minimalist grammars

What determines where a phrase is pronounced if it moves more than once? In [a
one-mover grammar](mg/examples/movement.qvr.md), the answer depends on which
licensees the phrase still has to check. By extending one of the signatures in
[`mg.chart`](mg/chart.qvr.md), we can admit a second mover, add a rule, or
change the semiring. The [chart examples](mg/examples/charts.qvr.md) use these
possibilities to count derivations involving remnant movement, license pronouns
by a local rule, and compare two sites of case checking.

To specify the features of a lexical item, import
[`mg.notation`](mg/notation.qvr.md) as `N` and write `open notation N.Features`.
In [the notation examples](mg/examples/notation.qvr.md), for instance,
`[| ="d" +"wh" "c" |]` characterizes a head that selects a `d` and attracts a wh
phrase before projecting `c`. The stack that results can be passed directly to
[Merge and Move](mg/chains.qvr.md). To check an entire derivation against a
particular lexicon and set of rules, use the [proof
interpreter](mg/derivations.qvr.md).

## Which variants can I compare?

Each row pairs a set of rules with a contrast that depends on those rules. In
the first comparison, for instance, we hold the pronounced roots fixed and vary
the order in which the subject, verb, and object surface.

| Operations | Formal definition | Executable contrast |
| --- | --- | --- |
| [Selection, head movement and spell-out](mg/chains.qvr.md) | [Stabler 1997, §§1–2 and appendix](https://doi.org/10.1007/BFb0052152) | [SVO, SOV and VSO with the same pronounced roots](mg/examples/conformance.qvr.md#overt-and-covert-checking) |
| [Head-initial Merge and disjoint mover stores](mg/chart.qvr.md) | [Fowlie and Koller 2017, §2.1](https://aclanthology.org/W17-6202/) | [A wh question and incomplete proofs](mg/examples/conformance.qvr.md#proof-checking) |
| [Recognition and proof recovery](mg/recognizer.qvr.md) | [Harkema 2000, §§2–5](https://aclanthology.org/2000.iwpt-1.13/) | [Remnant movement, silent cycles, repeated features and three simultaneous movers](mg/examples/recognition.qvr.md) |
| [Ordered and asymmetric adjunction](mg/adjunction.qvr.md) | [Fowlie 2013, definitions 5.1–5.4](https://aclanthology.org/W13-3002/) | [Changing the order of attachment and moving both phrases](mg/examples/conformance.qvr.md#requirements-on-an-adjunct) |
| [Across-the-board extraction, excorporation and lexical coordination](mg/coordination.qvr.md) | [Torr and Stabler 2016, figures 2–10 and 13–14, footnote 33](https://aclanthology.org/W16-3301/) | [Matching complete stores or a subset](mg/examples/conformance.qvr.md#across-the-board-extraction) and [temporary case valuation at an intermediate landing site](mg/examples/agreement.qvr.md#temporary-case-valuation) |
| [Slash features](mg/hypotheses.qvr.md) | [Kobele 2008, §§2–4](https://aclanthology.org/W08-2315/) | [Two hypotheses, a silent mover and a missing filler](mg/examples/conformance.qvr.md#identifying-hypotheses-at-ordinary-merge) |
| [Agreement and lexical selection](mg/selection.qvr.md) | [Torr 2018, §3](https://aclanthology.org/P18-1055/) | [Syncretism, percolation and competition for a single case slot](mg/examples/agreement.qvr.md) |
| [Persistent features on dependency trees](mg/dependencies.qvr.md) | [Graf and Kostyszyn 2021, §§2 and 4](https://aclanthology.org/2021.scil-1.25/) | [Tree order and morphological rank for multiple wh phrases](mg/examples/persistence.qvr.md#choosing-an-order-for-jointly-attracted-phrases) |
| [Third Merge](mg/third.qvr.md) | [Schneider 2023, figures 1–2](https://aclanthology.org/2023.scil-1.1/) | [Amalgams, parasitic gaps and movement out of a pivot](mg/examples/secondary.qvr.md) |

## Scope

The [compact chart](mg.qvr.md) admits one mover and the extended chart two.
These bounds are independent of when the grammar checks uniqueness. For
instance, the extended chart’s `Standard` signature requires distinct exposed
licensees at each step, while the chain interpreter’s `standard()` checks
uniqueness at Move. Thus a partial proof in which two movers compete can survive
Merge in the latter. To exclude such a proof at Merge, specify `Capacity(1)` in
the interpreter.

In the extended chart, the head that incorporates can be a word or the head of a
phrase with one complement to its right. The rules for slash features introduce
a hypothesis on a lexical selector and can identify one hypothesis in each
daughter. For more movers or incorporation out of a more deeply embedded phrase,
the [recognizer](mg/recognizer.qvr.md#what-guarantees-a-finite-chart) returns
one proof per accepted input, provided the grammar falls within the bounded,
nondeleting Merge/Move fragment.

When a single licensor attracts several phrases, their relative order might
reflect either their order in the dependency tree or their morphological case.
Which of these hypotheses is correct is left open in [Graf and Kostyszyn (2021),
§4](https://aclanthology.org/2021.scil-1.25/). The [dependency
interpreter](mg/dependencies.qvr.md) implements both possibilities, resolving
ties by tree order and pronouncing each phrase at its highest landing site.

An intermediate landing site, written `+"wh"?`, allows us to distinguish two
hypotheses about [case valuation](mg/chains.qvr.md#case-valuation). Under
`Valued`, a mover retains its case value throughout the derivation, while under
`Temporary`, the next Move clears that value.

An expression built using Third Merge can contain one hidden pivot and one
linked pair. The package leaves open how to handle arbitrarily many linked
pairs, derive a phrase structure tree, or parse grammars combining all of these
operations.

## Verification

From the package directory, run the literate modules and the [independent
checks](checks/test_mg_formalisms.py). The latter compare (i)
every pair of binary words of equal length through length two in the copy
grammar, (ii) the predictions of the chart and the recognizer for all 24 orders
of the four terminals in the remnant-movement grammar, and (iii) all 27
assignments of three case ranks to three jointly attracted phrases.

Use Python 3.14 or later with the `layers` extra, which allows Quivers to
resolve `grammar` on atproto.

```sh
python -m pip install 'quivers[layers]>=0.87' pytest
qvr lock
qvr fetch
qvr build --offline
qvr test .
python -m pytest -q checks/test_mg_formalisms.py
```

"""Count derivations with persistent features independently and compare the chart.

The recognizer below states the conditions of Graf & Kostyszyn (2021, §2.2
and Figure 4) over items with an interval, a status, a feature sequence, and a
store. A licensor ``f+`` is an occurrence of a mover whose next licensee is
``f`` and an extended occurrence of a mover that has checked a persistent
``f-`` and has met neither (I) its next occurrence nor (II) an occurrence of
another mover's ``f-`` at a lower licensor. Being an extended occurrence is a
matter of definition, not a choice, and so the licensor counts every mover
that meets these conditions: a non-persistent licensor must be an occurrence or
an extended occurrence of exactly one mover (the non-persistent licensor SMC)
and a persistent licensor of at least one (the persistent licensor SMC). A
licensor at which another mover has an ordinary occurrence is the upper bound
(II) for every mover that is active for ``f``. A mover is pronounced at its
last occurrence, and the movers that land at one licensor may land in any
order.
It shares no code with ``chart/persistence.qvr.md``: it saturates the items
reachable from the lexical items of a sentence, records every rule instance as
a hyperedge, and counts the derivation trees of the goal. The tests pin its
counts on the strings of ``examples/occurrences.qvr.md`` and compare them with
the goal weights of the Counting charts declared there.
"""

from __future__ import annotations

from collections.abc import Iterator
from functools import cache
from itertools import permutations, product
from pathlib import Path
from typing import cast

import didactic.api as dx
import pytest

from quivers.dsl import load
from quivers.stochastic import DeductionSystem

from ._grammar_roots import module_roots


class Feature(dx.Model):
    """One feature.

    Attributes
    ----------
    kind
        ``sel``, ``cat``, ``lic`` (ordinary licensor), ``every`` (persistent
        licensor), ``lce`` (ordinary licensee), or ``again`` (persistent
        licensee).
    name
        The category or licensee name.
    """

    kind: str
    name: str


class Mover(dx.Model):
    """A store entry.

    Attributes
    ----------
    start, end
        The mover's interval.
    features
        Its remaining licensees.
    active
        The licensee name for which it is still active after a persistent
        licensee, or the empty string.
    landed
        Whether it has been pronounced while still active.
    """

    start: int
    end: int
    features: tuple[Feature, ...]
    active: str
    landed: bool


class Item(dx.Model):
    """A chart item.

    Attributes
    ----------
    start, end
        The head's interval.
    lexical
        Whether the item is lexical.
    features
        The head's remaining features.
    movers
        The store, in a canonical order.
    """

    start: int
    end: int
    lexical: bool
    features: tuple[Feature, ...]
    movers: tuple[Mover, ...]


_KINDS = {"=": "sel", "+": "lic", "*": "every", "-": "lce", "~": "again"}


def parse_features(text: str) -> tuple[Feature, ...]:
    """Read a feature sequence.

    Parameters
    ----------
    text
        Space-separated features: ``=f``, ``+f``, ``*f`` (persistent licensor),
        ``-f``, ``~f`` (persistent licensee), or a bare category ``f``.

    Returns
    -------
    tuple of Feature
        The features in order.
    """
    out: list[Feature] = []
    for token in text.split():
        kind = _KINDS.get(token[0])
        out.append(Feature(kind="cat", name=token) if kind is None else Feature(kind=kind, name=token[1:]))
    return tuple(out)


def canonical(movers: list[Mover]) -> tuple[Mover, ...]:
    """Put a store in a canonical order.

    Parameters
    ----------
    movers
        The entries.

    Returns
    -------
    tuple of Mover
        The entries sorted by interval and features.
    """
    return tuple(sorted(movers, key=lambda m: (m.start, m.end, repr(m.features), m.active, m.landed)))


def merge(head: Item, arg: Item) -> Iterator[Item]:
    """Apply Merge: attach a saturated argument or store a moving one.

    Parameters
    ----------
    head
        The selector.
    arg
        The selected item.

    Yields
    ------
    Item
        Each result.
    """
    if not head.features or head.features[0].kind != "sel":
        return
    if not arg.features or arg.features[0] != Feature(kind="cat", name=head.features[0].name):
        return
    rest = arg.features[1:]
    if not rest:
        if head.lexical and head.end == arg.start:
            span = (head.start, arg.end)
        elif not head.lexical and arg.end == head.start:
            span = (arg.start, head.end)
        else:
            return
        movers = canonical([*head.movers, *arg.movers])
    elif rest[0].kind in ("lce", "again"):
        span = (head.start, head.end)
        stored = Mover(start=arg.start, end=arg.end, features=rest, active="", landed=False)
        movers = canonical([stored, *head.movers, *arg.movers])
    else:
        return
    yield Item(start=span[0], end=span[1], lexical=False, features=head.features[1:], movers=movers)


def options(entry: Mover, name: str, ordinary_here: bool) -> list[tuple[Mover | None, bool]] | None:
    """List what an occurrence can do to one store entry.

    Parameters
    ----------
    entry
        A store entry.
    name
        The licensor's name.
    ordinary_here
        Whether some entry has an ordinary occurrence at this licensor.

    Returns
    -------
    list of (Mover or None, bool) or None
        Each alternative as the entry that stays in the store (``None`` when it
        leaves) and whether the mover lands here; ``None`` when the entry is not
        an occurrence of this licensor.
    """
    if entry.features and entry.features[0].name == name:
        head, rest = entry.features[0], entry.features[1:]
        if head.kind == "lce":
            if not rest:
                return [(None, True)]
            return [(Mover(start=entry.start, end=entry.end, features=rest, active="", landed=False), False)]
        if not rest:
            marked = Mover(start=entry.start, end=entry.end, features=(), active=name, landed=True)
            waiting = Mover(start=entry.start, end=entry.end, features=(), active=name, landed=False)
            return [(marked, True), (waiting, False)]
        return [(Mover(start=entry.start, end=entry.end, features=rest, active=name, landed=False), False)]
    if entry.active == name and not entry.landed:
        if ordinary_here:
            if not entry.features:
                return [(None, True)]
            return [(Mover(start=entry.start, end=entry.end, features=entry.features, active="", landed=False), False)]
        if not entry.features:
            marked = Mover(start=entry.start, end=entry.end, features=(), active=name, landed=True)
            return [(marked, True), (entry, False)]
        return [(entry, False)]
    return None


def move(item: Item) -> Iterator[Item]:
    """Apply a licensor to every occurrence in the store.

    Parameters
    ----------
    item
        A derived item whose first feature is a licensor.

    Yields
    ------
    Item
        Each result: every occurrence checked, and the movers that land placed
        one after another in front of the head, in every order that keeps each
        adjacent to what has been built.
    """
    if item.lexical or not item.features or item.features[0].kind not in ("lic", "every"):
        return
    name = item.features[0].name
    if any(entry.landed and entry.active == name for entry in item.movers):
        return
    ordinary_here = any(entry.features and entry.features[0].name == name for entry in item.movers)
    choices: list[list[tuple[Mover | None, bool, Mover]]] = []
    unchanged: list[Mover] = []
    for entry in item.movers:
        found = options(entry, name, ordinary_here)
        if found is None:
            unchanged.append(entry)
        else:
            choices.append([(kept, lands, entry) for kept, lands in found])
    count = len(choices)
    if item.features[0].kind == "lic" and count != 1:
        return
    if count == 0:
        return
    for picked in product(*choices):
        kept = [k for k, _, _ in picked if k is not None]
        landers = [entry for _, lands, entry in picked if lands]
        for order in permutations(landers):
            start = item.start
            placed = True
            for lander in order:
                if lander.end != start:
                    placed = False
                    break
                start = lander.start
            if placed:
                yield Item(
                    start=start,
                    end=item.end,
                    lexical=False,
                    features=item.features[1:],
                    movers=canonical([*unchanged, *kept]),
                )


def count_derivations(lexicon: dict[str, str], goal: str, sentence: tuple[str, ...]) -> int:
    """Count the derivations of a sentence.

    Parameters
    ----------
    lexicon
        Each word's feature sequence, written for ``parse_features``.
    goal
        The goal category.
    sentence
        The words.

    Returns
    -------
    int
        The number of derivation trees of a complete sentence.

    Raises
    ------
    ValueError
        If a word has no entry.
    """
    for word in sentence:
        if word not in lexicon:
            raise ValueError(f"no entry for {word!r}")
    leaves = {
        Item(start=i, end=i + 1, lexical=True, features=parse_features(lexicon[w]), movers=()): 1
        for i, w in enumerate(sentence)
    }
    edges: dict[Item, set[tuple[Item, ...]]] = {}
    chart: list[Item] = list(leaves)
    seen = set(chart)
    frontier = list(chart)
    while frontier:
        current = frontier.pop()
        found: list[tuple[Item, tuple[Item, ...]]] = [(made, (current,)) for made in move(current)]
        for other in list(chart):
            for head, arg in ((current, other), (other, current)):
                found.extend((made, (head, arg)) for made in merge(head, arg))
        for made, premises in found:
            edges.setdefault(made, set()).add(premises)
            if made not in seen:
                seen.add(made)
                chart.append(made)
                frontier.append(made)

    @cache
    def derivations(item: Item) -> int:
        """Count the derivation trees of one item.

        Parameters
        ----------
        item
            A reachable item.

        Returns
        -------
        int
            Its lexical multiplicity plus, for each rule instance concluding it,
            the product of the counts of its premises.
        """
        total = leaves.get(item, 0)
        for premises in edges.get(item, ()):
            prod = 1
            for premise in premises:
                prod *= derivations(premise)
            total += prod
        return total

    def complete(item: Item) -> bool:
        """Test whether an item is a complete sentence.

        Parameters
        ----------
        item
            A reachable item.

        Returns
        -------
        bool
            Whether it spans the sentence at the goal category and its store
            holds only landed entries.
        """
        return (
            item.start == 0
            and item.end == len(sentence)
            and item.features == (Feature(kind="cat", name=goal),)
            and all(entry.landed for entry in item.movers)
        )

    return sum(derivations(item) for item in seen if complete(item))


_FRONTING = {
    "who": "D -Wh",
    "whom": "O -Wh",
    "mary": "D",
    "him": "O",
    "sees": "=O =D V",
    "Q": "=V *Wh S",
    "q": "=V +Wh S",
}
_CYCLIC = {
    "whom": "O -Wh",
    "whoever": "O ~Wh",
    "mary": "D",
    "saw": "=O =D V",
    "that": "=V +Wh E",
    "think": "=E =D V",
    "do": "=V +Wh S",
    "you": "D",
}
_BOUNDS = {
    "x": "O ~Wh",
    "xt": "O ~Wh -Top",
    "who": "D -Wh",
    "saw": "=O V",
    "that": "=V +Wh E",
    "dv": "=E +Wh S",
    "dw": "=E =D +Wh S",
    "dt": "=E +Top S",
    "do": "=E =D +Wh +Top S",
}
_CASES = [
    ("Fronting", _FRONTING, "who whom Q sees", 1),
    ("Fronting", _FRONTING, "whom who Q sees", 1),
    ("Fronting", _FRONTING, "who whom q sees", 0),
    ("Fronting", _FRONTING, "whom q mary sees", 1),
    ("Fronting", _FRONTING, "Q mary sees him", 0),
    ("Cyclic", _CYCLIC, "whoever do you think that mary saw", 1),
    ("Cyclic", _CYCLIC, "whom do you think that mary saw", 0),
    ("Cyclic", _CYCLIC, "do you think whoever that mary saw", 0),
    ("Cyclic", _CYCLIC, "whoever do you think that you think that mary saw", 1),
    ("Bounds", _BOUNDS, "x dv that saw", 1),
    ("Bounds", _BOUNDS, "who dw x that saw", 0),
    ("Bounds", _BOUNDS, "xt dt that saw", 1),
    ("Bounds", _BOUNDS, "xt who do that saw", 0),
]


def test_pinned_counts_of_the_independent_recognizer() -> None:
    """Pin the independent recognizer on the strings that the occurrences page tests."""
    for _name, lexicon, text, expected in _CASES:
        assert count_derivations(lexicon, "S", tuple(text.split())) == expected, text


@cache
def _roots() -> tuple[Path, ...]:
    """Resolve the module roots of mg and its dependencies once.

    Returns
    -------
    tuple of Path
        The roots, mg's own first.
    """
    return module_roots("mg")


@cache
def _charts() -> dict[str, DeductionSystem]:
    """Load the occurrences page once and return its compiled charts.

    Returns
    -------
    dict[str, DeductionSystem]
        Every deduction of the page, by name.
    """
    roots = _roots()
    program = load(roots[0] / "mg" / "examples" / "occurrences.qvr.md", roots=roots)
    return cast(dict[str, DeductionSystem], program.deductions)


def _chart(name: str) -> DeductionSystem:
    """Read one Counting chart of the occurrences page.

    Parameters
    ----------
    name
        The deduction's name.

    Returns
    -------
    DeductionSystem
        The compiled chart.
    """
    return _charts()[name]


@pytest.mark.parametrize(("name", "lexicon", "text", "expected"), _CASES)
def test_chart_agrees(name: str, lexicon: dict[str, str], text: str, expected: int) -> None:
    """Compare a chart's goal weight with the independent count.

    Parameters
    ----------
    name
        The chart's deduction name.
    lexicon
        The same grammar for the independent recognizer.
    text
        The sentence.
    expected
        The count that both must give.
    """
    sentence = tuple(text.split())
    assert count_derivations(lexicon, "S", sentence) == expected
    weight = float(_chart(name)(list(sentence)).goal_weight())
    assert weight == expected, (name, text, weight)

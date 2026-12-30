"""Count Third Merge derivations with an independent recognizer and compare the chart.

The recognizer below states the rules of Schneider (2023, Figure 2) over items
with an interval, a lexical or derived status, a feature sequence, an optional
hidden pivot, and a store whose entries are movers or linked pairs. It shares
no code with ``chart/secondary.qvr.md``: it saturates the items reachable from
the lexical items of a sentence, records every rule instance as a hyperedge,
and counts the derivation trees of the goal over that hypergraph. The tests pin
its counts on the strings of ``examples/amalgams.qvr.md`` and compare them with
the goal weights of the Counting charts declared there.

The order of selection is Structural (a lexical head takes its argument on the
right, a derived head on the left), specifiers are transparent, and a store
holds at most one entry whose next licensee has a given name.
"""

from __future__ import annotations

from collections.abc import Iterator
from functools import cache
from pathlib import Path
from typing import cast

import didactic.api as dx
import pytest

from quivers.dsl import load
from quivers.stochastic import DeductionSystem

from ._grammar_roots import module_roots

_PREFIXES = {"=": "sel", "#": "seek", "!=": "pivot", "+": "lic", "-": "lce"}


class Feature(dx.Model):
    """One feature: a kind and a name.

    Attributes
    ----------
    kind
        One of ``sel``, ``seek``, ``pivot``, ``lic``, ``lce``, or ``cat``.
    name
        The category or licensee name.
    """

    kind: str
    name: str


class Entry(dx.Model):
    """A store entry: a mover, or a linked pair when ``host`` is set.

    Attributes
    ----------
    start, end
        The mover's (or the bound pivot's) interval.
    features
        Its remaining licensees.
    host_start, host_end
        The host's interval, for a linked pair; -1 otherwise.
    host
        The host's features, for a linked pair; empty otherwise.
    """

    start: int
    end: int
    features: tuple[Feature, ...]
    host_start: int
    host_end: int
    host: tuple[Feature, ...]


class Hidden(dx.Model):
    """A pivot hidden in a secondary root by Merge4.

    Attributes
    ----------
    start, end
        The pivot's interval.
    features
        The pivot's remaining features, beginning with its pivot feature.
    movers
        The pivot's own store.
    """

    start: int
    end: int
    features: tuple[Feature, ...]
    movers: tuple[Entry, ...]


class Item(dx.Model):
    """A chart item.

    Attributes
    ----------
    start, end
        The head's interval.
    lexical
        Whether the item is a lexical item.
    features
        The remaining features of the head.
    hidden
        The hidden pivot, if a secondary root carries one.
    movers
        The store.
    """

    start: int
    end: int
    lexical: bool
    features: tuple[Feature, ...]
    hidden: tuple[Hidden, ...]
    movers: tuple[Entry, ...]


class Word(dx.Model):
    """A lexical entry.

    Attributes
    ----------
    word
        The word.
    features
        Its feature sequence.
    """

    word: str
    features: tuple[Feature, ...]


def parse_features(text: str) -> tuple[Feature, ...]:
    """Read a feature sequence written with Schneider's prefixes.

    Parameters
    ----------
    text
        Space-separated features: ``=f``, ``#f``, ``!=f``, ``+f``, ``-f``, or a
        bare category ``f``.

    Returns
    -------
    tuple of Feature
        The features in order.
    """
    out: list[Feature] = []
    for token in text.split():
        prefix = next((mark for mark in _PREFIXES if token.startswith(mark)), None)
        if prefix is None:
            out.append(Feature(kind="cat", name=token))
        else:
            out.append(Feature(kind=_PREFIXES[prefix], name=token.removeprefix(prefix)))
    return tuple(out)


def mover(start: int, end: int, features: tuple[Feature, ...]) -> Entry:
    """Build an ordinary store entry.

    Parameters
    ----------
    start, end
        The mover's interval.
    features
        Its remaining licensees.

    Returns
    -------
    Entry
        The entry, with no host.
    """
    return Entry(start=start, end=end, features=features, host_start=-1, host_end=-1, host=())


def store(*groups: tuple[Entry, ...]) -> tuple[Entry, ...] | None:
    """Combine stores under the Shortest Move Constraint.

    Parameters
    ----------
    *groups
        The stores to combine.

    Returns
    -------
    tuple of Entry or None
        The entries in a canonical order, or ``None`` when two entries expose
        the same next licensee.
    """
    entries = [entry for group in groups for entry in group]
    names = [entry.features[0].name for entry in entries]
    if len(set(names)) != len(names):
        return None
    return tuple(sorted(entries, key=lambda entry: entry.features[0].name))


def join(left: tuple[int, int], right: tuple[int, int]) -> tuple[int, int] | None:
    """Concatenate two adjacent intervals.

    Parameters
    ----------
    left, right
        The intervals, in the order pronounced.

    Returns
    -------
    tuple of int or None
        The combined interval, or ``None`` when they are not adjacent.
    """
    if left[1] != right[0]:
        return None
    return (left[0], right[1])


def attach(head: Item, argument: tuple[int, int]) -> tuple[int, int] | None:
    """Place an argument on the side that the head's status determines.

    Parameters
    ----------
    head
        The selecting item.
    argument
        The argument's interval.

    Returns
    -------
    tuple of int or None
        The combined interval.
    """
    own = (head.start, head.end)
    return join(own, argument) if head.lexical else join(argument, own)


def result(
    head: Item, span: tuple[int, int], hidden: tuple[Hidden, ...], movers: tuple[Entry, ...] | None
) -> Iterator[Item]:
    """Build a derived item when its store is admissible.

    Parameters
    ----------
    head
        The head, whose remaining features follow the checked one.
    span
        The interval of the result.
    hidden
        Its hidden pivot.
    movers
        Its store, or ``None`` when the store was refused.

    Yields
    ------
    Item
        The derived item.
    """
    if movers is not None:
        yield Item(
            start=span[0],
            end=span[1],
            lexical=False,
            features=head.features[1:],
            hidden=hidden,
            movers=movers,
        )


def merge(head: Item, arg: Item) -> Iterator[Item]:
    """Apply Merge1 to Merge4 for a selector ``=f``.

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
        if arg.hidden and not head.lexical:
            return
        span = attach(head, (arg.start, arg.end))
        if span is not None:
            yield from result(head, span, head.hidden + arg.hidden, store(head.movers, arg.movers))
    elif rest[0].kind == "lce" and not arg.hidden:
        chain = mover(arg.start, arg.end, rest)
        yield from result(head, (head.start, head.end), head.hidden, store((chain,), head.movers, arg.movers))
    elif (
        rest[0] == Feature(kind="pivot", name=head.features[0].name)
        and head.lexical
        and not arg.hidden
    ):
        pivot = Hidden(start=arg.start, end=arg.end, features=rest, movers=arg.movers)
        yield from result(head, (head.start, head.end), (pivot,), head.movers)


def third_merge(head: Item, arg: Item, goal: str, hosts: frozenset[str]) -> Iterator[Item]:
    """Apply Third Merge for a selector ``#f``.

    Parameters
    ----------
    head
        The item whose first feature is ``#f``.
    arg
        A bare pivot ``f !=f``, or a secondary root that hides a pivot ``!=f``.
    goal
        The clause category, which a docking secondary root must have.
    hosts
        The categories that can host a moving pivot.

    Yields
    ------
    Item
        Each result.
    """
    if not head.features or head.features[0].kind != "seek":
        return
    name = head.features[0].name
    if (
        len(arg.features) >= 2
        and arg.features[0] == Feature(kind="cat", name=name)
        and arg.features[1] == Feature(kind="pivot", name=name)
        and not arg.hidden
    ):
        rest = arg.features[2:]
        if not rest:
            span = attach(head, (arg.start, arg.end))
            if span is not None:
                yield from result(head, span, head.hidden, store(head.movers, arg.movers))
        elif rest[0].kind == "lce":
            chain = mover(arg.start, arg.end, rest)
            yield from result(head, (head.start, head.end), head.hidden, store((chain,), head.movers, arg.movers))
        return
    if len(arg.hidden) != 1 or arg.movers or not arg.features:
        return
    pivot = arg.hidden[0]
    if pivot.features[0] != Feature(kind="pivot", name=name):
        return
    left = pivot.features[1:]
    if not left and arg.features == (Feature(kind="cat", name=goal),):
        inner = join((arg.start, arg.end), (pivot.start, pivot.end))
        if inner is not None:
            span = attach(head, inner)
            if span is not None:
                yield from result(head, span, head.hidden, store(head.movers, pivot.movers))
    elif left and left[0].kind == "lce" and arg.features[0].kind == "cat" and arg.features[0].name in hosts:
        pair = Entry(
            start=pivot.start,
            end=pivot.end,
            features=left,
            host_start=arg.start,
            host_end=arg.end,
            host=arg.features,
        )
        yield from result(head, (head.start, head.end), head.hidden, store((pair,), pivot.movers, head.movers))


def move(item: Item) -> Iterator[Item]:
    """Apply Move1 to Move3 for a licensor ``+f``.

    Parameters
    ----------
    item
        A derived item whose first feature is a licensor.

    Yields
    ------
    Item
        The item with the matching entry landed, moved on, or (for a linked
        pair) checked while the pair stays bound.
    """
    if item.lexical or not item.features or item.features[0].kind != "lic":
        return
    name = item.features[0].name
    for index, entry in enumerate(item.movers):
        if entry.features[0].name != name:
            continue
        others = item.movers[:index] + item.movers[index + 1 :]
        rest = entry.features[1:]
        if entry.host:
            if rest and rest[0].kind == "lce":
                moved = Entry(
                    start=entry.start,
                    end=entry.end,
                    features=rest,
                    host_start=entry.host_start,
                    host_end=entry.host_end,
                    host=entry.host,
                )
                yield from result(item, (item.start, item.end), item.hidden, store((moved,), others))
        elif not rest:
            span = join((entry.start, entry.end), (item.start, item.end))
            if span is not None:
                yield from result(item, span, item.hidden, store(others))
        elif rest[0].kind == "lce":
            yield from result(
                item, (item.start, item.end), item.hidden, store((mover(entry.start, entry.end, rest),), others)
            )


def chain_merge(item: Item) -> Iterator[Item]:
    """Apply Chain-Merge: a derived selector reintroduces the host of a linked pair.

    Parameters
    ----------
    item
        A derived item whose first feature is a selector.

    Yields
    ------
    Item
        The host attached as a specifier (Chain-Merge1) or stored (Chain-Merge2),
        with the pivot released as a mover.
    """
    if item.lexical or not item.features or item.features[0].kind != "sel":
        return
    wanted = Feature(kind="cat", name=item.features[0].name)
    for index, entry in enumerate(item.movers):
        if not entry.host or entry.host[0] != wanted:
            continue
        others = item.movers[:index] + item.movers[index + 1 :]
        pivot = mover(entry.start, entry.end, entry.features)
        beta = entry.host[1:]
        if not beta:
            span = join((entry.host_start, entry.host_end), (item.start, item.end))
            if span is not None:
                yield from result(item, span, item.hidden, store((pivot,), others))
        elif beta[0].kind == "lce":
            host = mover(entry.host_start, entry.host_end, beta)
            yield from result(item, (item.start, item.end), item.hidden, store((host, pivot), others))


def count_derivations(
    lexicon: dict[str, str], goal: str, hosts: frozenset[str], sentence: tuple[str, ...]
) -> int:
    """Count the derivations of a sentence.

    Parameters
    ----------
    lexicon
        Each word's feature sequence, written for ``parse_features``.
    goal
        The goal category.
    hosts
        The categories that can host a moving pivot.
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
        Item(
            start=position,
            end=position + 1,
            lexical=True,
            features=parse_features(lexicon[word]),
            hidden=(),
            movers=(),
        ): 1
        for position, word in enumerate(sentence)
    }
    edges: dict[Item, set[tuple[Item, ...]]] = {}
    chart: list[Item] = list(leaves)
    seen = set(chart)
    frontier = list(chart)
    while frontier:
        current = frontier.pop()
        found: list[tuple[Item, tuple[Item, ...]]] = []
        found.extend((made, (current,)) for made in move(current))
        found.extend((made, (current,)) for made in chain_merge(current))
        for other in list(chart):
            for head, arg in ((current, other), (other, current)):
                found.extend((made, (head, arg)) for made in merge(head, arg))
                found.extend((made, (head, arg)) for made in third_merge(head, arg, goal, hosts))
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
            product = 1
            for premise in premises:
                product *= derivations(premise)
            total += product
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
            Whether it spans the sentence at the goal category, hides no pivot,
            and has an empty store.
        """
        return (
            item.start == 0
            and item.end == len(sentence)
            and item.features == (Feature(kind="cat", name=goal),)
            and not item.hidden
            and not item.movers
        )

    return sum(derivations(item) for item in seen if complete(item))


_HOSTS = frozenset({"N", "S"})
_BARE = {
    "adores": "#N S",
    "adoresk": "#N +Case S",
    "cats": "N !=N",
    "catsk": "N !=N -Case",
    "dogs": "N",
    "mice": "D",
}
_AMALGAM = {
    "adores": "#N S",
    "I": "D",
    "think": "=Tn =D S",
    "thinks": "=Tn =D Tn",
    "it": "D",
    "was": "=N =D Tn",
    "cats": "N !=N",
    "chase": "=D #N S",
    "mice": "D",
}
_EXTRACTION = {
    "ofwhom": "Pp -Wh",
    "has": "#N +Wh S",
    "I": "D",
    "think": "=Tn =D S",
    "thinkwh": "=Tn =D +Wh S",
    "it": "D",
    "was": "=N =D Tn",
    "painting": "=Pp N !=N",
}
_GAP = {
    "W": "N !=N -Case -Wh",
    "Wk": "N !=N -Case",
    "H": "=N S",
    "Hd": "=N D",
    "Hn": "=N N",
    "V": "#N +Case =S +Wh S",
    "Vd": "#N +Case =D +Wh S",
    "Vn": "#N +Case =N +Wh S",
}
_CASES = [
    ("Bare", _BARE, "adores cats", 1),
    ("Bare", _BARE, "catsk adoresk", 1),
    ("Bare", _BARE, "adores dogs", 0),
    ("Bare", _BARE, "adores mice", 0),
    ("Amalgam", _AMALGAM, "adores I think it was cats", 1),
    ("Amalgam", _AMALGAM, "I think it was cats chase mice", 1),
    ("Amalgam", _AMALGAM, "I think it was cats", 0),
    ("Amalgam", _AMALGAM, "adores I thinks it was cats", 0),
    ("Extraction", _EXTRACTION, "ofwhom has I think it was painting", 1),
    ("Extraction", _EXTRACTION, "ofwhom has I thinkwh it was painting", 0),
    ("Gap", _GAP, "W H V", 1),
    ("Gap", _GAP, "W Hn Vn", 1),
    ("Gap", _GAP, "W Hd Vd", 0),
    ("Gap", _GAP, "Wk H V", 0),
    ("Gap", _GAP, "W H Vn", 0),
]


def test_pinned_counts_of_the_independent_recognizer() -> None:
    """Pin the independent recognizer on the strings that the amalgams page tests."""
    for _name, lexicon, text, expected in _CASES:
        assert count_derivations(lexicon, "S", _HOSTS, tuple(text.split())) == expected, text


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
    """Load the amalgams page once and return its compiled charts.

    Returns
    -------
    dict[str, DeductionSystem]
        Every deduction of the page, by name.
    """
    roots = _roots()
    program = load(roots[0] / "mg" / "examples" / "amalgams.qvr.md", roots=roots)
    return cast(dict[str, DeductionSystem], program.deductions)


def _chart(name: str) -> DeductionSystem:
    """Read one Counting chart of the amalgams page.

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
    assert count_derivations(lexicon, "S", _HOSTS, sentence) == expected
    weight = float(_chart(name)(list(sentence)).goal_weight())
    assert weight == expected, (name, text, weight)

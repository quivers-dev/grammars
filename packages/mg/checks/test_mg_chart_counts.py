"""Count MG derivations with an independent recognizer and compare the chart signatures.

The recognizer below states Stabler's Merge and Move over Harkema's items
(an interval, a lexical or derived status, a feature sequence, and a store of
movers, each with its own interval) and Fowlie's Adjoin over category pairs.
Torr's requirements and variables are checked at each Merge and Move. It
shares no code with the QVR charts: it saturates the items reachable from
the lexical items of a sentence, records every rule instance as a hyperedge,
and counts the derivation trees of the goal over that hypergraph. The tests
compare its counts with the goal weights of the Counting charts in
``examples/charts.qvr.md``, ``examples/ordered.qvr.md``, and
``examples/subcategories.qvr.md`` on every ordering of the words that each
grammar's tests use, after a fixed first word where a grammar's tests fix one. Torr's marks are tested with ``allows`` and ``percolate``,
written from the definitions in ``selection.qvr.md``.
"""

from __future__ import annotations

from collections.abc import Iterable, Iterator
from functools import cache
from itertools import permutations, product
from pathlib import Path
from typing import cast

import didactic.api as dx
import pytest

from quivers.dsl import load
from quivers.stochastic import DeductionSystem

from ._grammar_roots import module_roots

_KINDS = ("sel", "cat", "lic", "lce", "pair")


class Mark(dx.Model):
    """One of Torr's marks on a feature.

    Attributes
    ----------
    kind
        One of ``property``, ``require``, and ``variable``.
    text
        The property or variable name, or for a requirement its alternatives
        joined by ``|``, each ``+p`` (present) or ``-p`` (absent).
    """

    kind: str
    text: str


class Feature(dx.Model):
    """A feature: a selector, category, licensor, licensee, or category pair.

    Attributes
    ----------
    kind
        One of ``sel``, ``cat``, ``lic``, ``lce``, and ``pair``.
    name
        The feature's category or licensing name; for a pair, its first element.
    level
        The second element of a category pair, and the empty string otherwise.
    marks
        The feature's marks, in order.
    """

    kind: str
    name: str
    level: str
    marks: tuple[Mark, ...]


class Mover(dx.Model):
    """A stored chain: an interval and the features that it still has to check.

    Attributes
    ----------
    start
        The left edge of the chain's interval.
    end
        The right edge of the chain's interval.
    features
        The remaining features, the first of which is a licensee.
    """

    start: int
    end: int
    features: tuple[Feature, ...]


class Item(dx.Model):
    """A chart item: the head chain of a phrase and its store of movers.

    Attributes
    ----------
    start
        The left edge of the head chain's interval.
    end
        The right edge of the head chain's interval.
    lexical
        Whether the item is a lexical item, which takes a complement, or derived,
        which takes a specifier.
    features
        The head chain's remaining features.
    movers
        The stored chains, ordered by the name of their first licensee.
    """

    start: int
    end: int
    lexical: bool
    features: tuple[Feature, ...]
    movers: tuple[Mover, ...]


class Entry(dx.Model):
    """A lexical entry.

    Attributes
    ----------
    word
        The pronounced word.
    features
        Its feature sequence.
    """

    word: str
    features: tuple[Feature, ...]


class Relation(dx.Model):
    """An ordered pair of category names.

    Attributes
    ----------
    first
        The first category.
    second
        The second category.
    """

    first: str
    second: str


class Grammar(dx.Model):
    """A lexicon with its order of selection, extraction policy, and partial order.

    Attributes
    ----------
    lexicon
        The lexical entries; a word may have several.
    goal
        The goal category.
    specifier_side
        ``left`` when a derived selector takes its specifier on the left, and
        ``right`` otherwise; a lexical selector always takes its complement on
        the right.
    islands
        Whether a specifier must have an empty store.
    above
        The pairs ``(w, z)`` with ``w >= z`` in Fowlie's partial order.
    apart
        The pairs of incomparable categories.
    adjoins
        The pairs ``(w, y)`` such that ``w`` may modify ``y``.
    """

    lexicon: tuple[Entry, ...]
    goal: str
    specifier_side: str
    islands: bool
    above: tuple[Relation, ...]
    apart: tuple[Relation, ...]
    adjoins: tuple[Relation, ...]


def parse_marks(text: str) -> tuple[Mark, ...]:
    """Read a list of marks written as dot-separated tokens.

    Parameters
    ----------
    text
        Tokens of the forms ``$x`` (variable), ``+p``, ``-p``, or alternatives
        such as ``+p|+q`` (requirement), and ``p`` (property).

    Returns
    -------
    tuple of Mark
        The marks in order.

    Raises
    ------
    ValueError
        If a token is empty.
    """
    marks = []
    for token in text.split(".") if text else ():
        if not token:
            raise ValueError("empty mark token")
        if token.startswith("$"):
            marks.append(Mark(kind="variable", text=token[1:]))
        elif token[0] in "+-":
            marks.append(Mark(kind="require", text=token))
        else:
            marks.append(Mark(kind="property", text=token))
    return tuple(marks)


def parse_features(text: str) -> tuple[Feature, ...]:
    """Read a feature sequence written as space-separated tokens.

    Parameters
    ----------
    text
        Tokens of the forms ``=f`` (selector), ``f`` (category), ``+f``
        (licensor), ``-f`` (licensee), and ``[w,z]`` (category pair), each
        optionally followed by marks in braces, as in ``=d{+acc}``.

    Returns
    -------
    tuple of Feature
        The features in order.

    Raises
    ------
    ValueError
        If a token is empty.
    """
    features = []
    for written in text.split():
        if not written:
            raise ValueError("empty feature token")
        token, _, rest = written.partition("{")
        marks = parse_marks(rest.removesuffix("}"))
        if token.startswith("="):
            features.append(Feature(kind="sel", name=token[1:], level="", marks=marks))
        elif token.startswith("+"):
            features.append(Feature(kind="lic", name=token[1:], level="", marks=marks))
        elif token.startswith("-"):
            features.append(Feature(kind="lce", name=token[1:], level="", marks=marks))
        elif token.startswith("["):
            first, second = token.strip("[]").split(",")
            features.append(Feature(kind="pair", name=first, level=second, marks=marks))
        else:
            features.append(Feature(kind="cat", name=token, level="", marks=marks))
    return tuple(features)


def allows(positive: tuple[Mark, ...], negative: tuple[Mark, ...]) -> bool:
    """Test the requirements of a checking feature against a checked feature.

    Parameters
    ----------
    positive
        The marks of the selector or licensor.
    negative
        The marks of the category or licensee.

    Returns
    -------
    bool
        Whether every requirement has an alternative that holds, ``+p`` when
        ``p`` is a property of the checked feature and ``-p`` when it is not.
    """
    properties = {mark.text for mark in negative if mark.kind == "property"}
    for mark in positive:
        if mark.kind != "require":
            continue
        if not any(
            (option[1:] in properties) == (option[0] == "+") for option in mark.text.split("|")
        ):
            return False
    return True


def percolate(
    positive: tuple[Mark, ...], negative: tuple[Mark, ...], rest: tuple[Feature, ...]
) -> tuple[Feature, ...]:
    """Pass the checked marks to the later positions that share a variable.

    Parameters
    ----------
    positive
        The marks of the checking feature.
    negative
        The marks of the checked feature.
    rest
        The checking head's remaining features.

    Returns
    -------
    tuple of Feature
        The remaining features, each position that shares a variable with
        ``positive`` extended by the non-variable marks of ``negative`` that it
        lacks: the marks of ``negative`` are added from the last to the first,
        each in front, and a mark already present is not added again.
    """
    variables = {mark.text for mark in positive if mark.kind == "variable"}
    result = []
    for feature in rest:
        if any(mark.kind == "variable" and mark.text in variables for mark in feature.marks):
            united = feature.marks
            for mark in reversed(negative):
                if mark.kind != "variable" and mark not in united:
                    united = (mark, *united)
            feature = Feature(
                kind=feature.kind, name=feature.name, level=feature.level, marks=united
            )
        result.append(feature)
    return tuple(result)


def combine_stores(movers: Iterable[Mover]) -> tuple[Mover, ...] | None:
    """Combine stores under the Shortest Move Constraint.

    Parameters
    ----------
    movers
        The chains of every store being combined.

    Returns
    -------
    tuple of Mover or None
        The chains ordered by their first licensee, or None if two of them
        begin with the same licensee.

    Raises
    ------
    ValueError
        If a stored chain does not begin with a licensee.
    """
    chains = list(movers)
    for chain in chains:
        if not chain.features or chain.features[0].kind != "lce":
            raise ValueError("a stored chain must begin with a licensee")
    names = [chain.features[0].name for chain in chains]
    if len(set(names)) != len(names):
        return None
    return tuple(sorted(chains, key=lambda chain: chain.features[0].name))


def category(feature: Feature) -> str | None:
    """Read the name that Merge checks against a selector.

    Parameters
    ----------
    feature
        A feature of the selected item.

    Returns
    -------
    str or None
        The category name of a category or category pair, and None otherwise.
    """
    if feature.kind in ("cat", "pair"):
        return feature.name
    return None


_EMPTY = -1


def join(left: tuple[int, int], right: tuple[int, int]) -> tuple[int, int] | None:
    """Concatenate two intervals, either of which may be the empty string.

    Parameters
    ----------
    left
        The interval pronounced first, or ``(_EMPTY, _EMPTY)`` for an empty string.
    right
        The interval pronounced second, or ``(_EMPTY, _EMPTY)`` for an empty string.

    Returns
    -------
    tuple[int, int] | None
        The interval of the concatenation, or ``None`` when two nonempty
        intervals are not adjacent.
    """
    if left[0] == _EMPTY:
        return right
    if right[0] == _EMPTY:
        return left
    if left[1] == right[0]:
        return (left[0], right[1])
    return None


def merge(grammar: Grammar, head: Item, argument: Item) -> Iterator[Item]:
    """Apply Merge to a selector and the item that it selects.

    Parameters
    ----------
    grammar
        The grammar, for its order of selection and extraction policy.
    head
        The item whose first feature is a selector.
    argument
        The item whose first feature is the selected category.

    Yields
    ------
    Item
        Each result of Merge: the argument attached on its side, or stored when
        it still has licensees.
    """
    if not head.features or head.features[0].kind != "sel":
        return
    if not argument.features or category(argument.features[0]) != head.features[0].name:
        return
    if not head.lexical and grammar.islands and argument.movers:
        return
    if not allows(head.features[0].marks, argument.features[0].marks):
        return
    rest = percolate(head.features[0].marks, argument.features[0].marks, head.features[1:])
    remaining = argument.features[1:]
    if not remaining:
        side = "right" if head.lexical else grammar.specifier_side
        own, other = (head.start, head.end), (argument.start, argument.end)
        span = join(own, other) if side == "right" else join(other, own)
        if span is None:
            return
        start, end = span
        store = combine_stores((*head.movers, *argument.movers))
        if store is not None:
            yield Item(start=start, end=end, lexical=False, features=rest, movers=store)
    elif remaining[0].kind == "lce":
        chain = Mover(start=argument.start, end=argument.end, features=remaining)
        store = combine_stores((chain, *head.movers, *argument.movers))
        if store is not None:
            yield Item(
                start=head.start, end=head.end, lexical=False, features=rest, movers=store
            )


def move(item: Item) -> Iterator[Item]:
    """Apply Move to a derived item whose first feature is a licensor.

    Parameters
    ----------
    item
        The attracting item.

    Yields
    ------
    Item
        The item with the matching chain landed to its left, if that chain has
        no further licensee, and the item with the chain stored again otherwise.
    """
    if item.lexical or not item.features or item.features[0].kind != "lic":
        return
    name = item.features[0].name
    for index, chain in enumerate(item.movers):
        if chain.features[0].name != name:
            continue
        others = item.movers[:index] + item.movers[index + 1 :]
        if not allows(item.features[0].marks, chain.features[0].marks):
            continue
        rest = percolate(item.features[0].marks, chain.features[0].marks, item.features[1:])
        remaining = chain.features[1:]
        if not remaining:
            span = join((chain.start, chain.end), (item.start, item.end))
            if span is not None:
                yield Item(
                    start=span[0],
                    end=span[1],
                    lexical=False,
                    features=rest,
                    movers=others,
                )
        elif remaining[0].kind == "lce":
            again = Mover(start=chain.start, end=chain.end, features=remaining)
            store = combine_stores((again, *others))
            if store is not None:
                yield Item(
                    start=item.start,
                    end=item.end,
                    lexical=False,
                    features=rest,
                    movers=store,
                )


def adjoin(grammar: Grammar, adjunct: Item, host: Item) -> Iterator[Item]:
    """Apply Fowlie's Adjoin (Definition 5.3, all five cases).

    Parameters
    ----------
    grammar
        The grammar, for its partial order and modification relation.
    adjunct
        The modifier, whose first feature is a category pair ``[W, X]``.
    host
        The modified item, whose first feature is a category pair ``[Y, Z]``.

    Yields
    ------
    Item
        The result of adjunction, whose features are the modifier's selectors
        and licensors followed by the new category pair.
    """
    if not adjunct.features or adjunct.features[0].kind != "pair":
        return
    if not host.features or host.features[0].kind != "pair":
        return
    w = adjunct.features[0].name
    y, z = host.features[0].name, host.features[0].level
    if Relation(first=w, second=y) not in grammar.adjoins:
        return
    if Relation(first=w, second=z) in grammar.above:
        level, ordered = w, True
    elif Relation(first=w, second=z) in grammar.apart:
        level, ordered = z, False
    else:
        return
    alpha: list[Feature] = []
    gamma = adjunct.features[1:]
    while gamma and gamma[0].kind in ("sel", "lic"):
        alpha.append(gamma[0])
        gamma = gamma[1:]
    if gamma and gamma[0].kind != "lce":
        return
    beta = host.features[1:]
    if beta and beta[0].kind != "lce":
        return
    features = (*alpha, Feature(kind="pair", name=y, level=level, marks=()))
    if not gamma and not beta:
        modifier, modified = (adjunct.start, adjunct.end), (host.start, host.end)
        span = join(modifier, modified) if ordered else join(modified, modifier)
        if span is None:
            return
        start, end = span
        store = combine_stores((*adjunct.movers, *host.movers))
    elif not gamma:
        start, end = adjunct.start, adjunct.end
        chain = Mover(start=host.start, end=host.end, features=beta)
        store = combine_stores((chain, *adjunct.movers, *host.movers))
    elif not beta:
        start, end = host.start, host.end
        chain = Mover(start=adjunct.start, end=adjunct.end, features=gamma)
        store = combine_stores((chain, *adjunct.movers, *host.movers))
    else:
        start, end = _EMPTY, _EMPTY
        chains = (
            Mover(start=adjunct.start, end=adjunct.end, features=gamma),
            Mover(start=host.start, end=host.end, features=beta),
        )
        store = combine_stores((*chains, *adjunct.movers, *host.movers))
    if store is not None:
        yield Item(start=start, end=end, lexical=False, features=features, movers=store)


def accepted(grammar: Grammar, item: Item, length: int) -> bool:
    """Test whether an item is a complete sentence.

    Parameters
    ----------
    grammar
        The grammar, for its goal category and partial order.
    item
        A chart item.
    length
        The number of words in the sentence.

    Returns
    -------
    bool
        Whether the item spans the sentence with an empty store and the goal
        category, a category pair ``[c, x]`` counting when ``x >= c``.
    """
    if item.start != 0 or item.end != length or item.movers or len(item.features) != 1:
        return False
    feature = item.features[0]
    if feature.kind == "cat":
        return feature.name == grammar.goal
    if feature.kind == "pair":
        return (
            feature.name == grammar.goal
            and Relation(first=feature.level, second=grammar.goal) in grammar.above
        )
    return False


def count_derivations(grammar: Grammar, sentence: tuple[str, ...]) -> int:
    """Count the derivations of a sentence.

    Parameters
    ----------
    grammar
        The grammar.
    sentence
        The words of the sentence.

    Returns
    -------
    int
        The number of derivation trees whose root is a complete sentence.

    Raises
    ------
    ValueError
        If a lexical feature sequence uses an unknown kind or a word has no
        entry.
    """
    for entry in grammar.lexicon:
        for feature in entry.features:
            if feature.kind not in _KINDS:
                raise ValueError(f"unknown feature kind {feature.kind!r}")
    known = {entry.word for entry in grammar.lexicon}
    for word in sentence:
        if word not in known:
            raise ValueError(f"no entry for {word!r}")
    leaves: dict[Item, int] = {}
    for position, word in enumerate(sentence):
        for entry in grammar.lexicon:
            if entry.word == word:
                leaf = Item(
                    start=position,
                    end=position + 1,
                    lexical=True,
                    features=entry.features,
                    movers=(),
                )
                leaves[leaf] = leaves.get(leaf, 0) + 1
    edges: dict[Item, list[tuple[Item, ...]]] = {}
    chart: list[Item] = list(leaves)
    seen = set(chart)
    frontier = list(chart)
    while frontier:
        current = frontier.pop()
        found: list[tuple[Item, tuple[Item, ...]]] = []
        found.extend((result, (current,)) for result in move(current))
        for other in list(chart):
            for left, right in ((current, other), (other, current)):
                found.extend((result, (left, right)) for result in merge(grammar, left, right))
                found.extend((result, (left, right)) for result in adjoin(grammar, left, right))
        for result, premises in found:
            edges.setdefault(result, []).append(premises)
            if result not in seen:
                seen.add(result)
                chart.append(result)
                frontier.append(result)
    unique: dict[Item, set[tuple[Item, ...]]] = {
        item: set(premises) for item, premises in edges.items()
    }

    @cache
    def derivations(item: Item) -> int:
        """Count the derivation trees of one item over the recorded hyperedges.

        Parameters
        ----------
        item
            A reachable item.

        Returns
        -------
        int
            Its lexical multiplicity plus, for each rule instance concluding it,
            the product of the counts of the premises.
        """
        total = leaves.get(item, 0)
        for premises in unique.get(item, ()):
            product = 1
            for premise in premises:
                product *= derivations(premise)
            total += product
        return total

    return sum(derivations(item) for item in seen if accepted(grammar, item, len(sentence)))


def grammar(
    entries: dict[str, str],
    goal: str,
    *,
    specifier_side: str = "left",
    islands: bool = False,
    above: tuple[tuple[str, str], ...] = (),
    apart: tuple[tuple[str, str], ...] = (),
    adjoins: tuple[tuple[str, str], ...] = (),
) -> Grammar:
    """Build a grammar from a mapping of words to written feature sequences.

    Parameters
    ----------
    entries
        Each word's feature sequence in the notation of ``parse_features``.
    goal
        The goal category.
    specifier_side
        The side on which a derived selector takes its specifier.
    islands
        Whether specifiers must have an empty store.
    above
        The pairs of Fowlie's partial order.
    apart
        The incomparable pairs.
    adjoins
        The modification relation.

    Returns
    -------
    Grammar
        The grammar.
    """
    return Grammar(
        lexicon=tuple(
            Entry(word=word, features=parse_features(text)) for word, text in entries.items()
        ),
        goal=goal,
        specifier_side=specifier_side,
        islands=islands,
        above=tuple(Relation(first=w, second=z) for w, z in above),
        apart=tuple(Relation(first=w, second=z) for w, z in apart),
        adjoins=tuple(Relation(first=w, second=y) for w, y in adjoins),
    )


_SPECIFIERS = {
    "wh": "D -Wh",
    "pic": "=D D",
    "o": "D",
    "v": "=D =D V",
    "c": "=V +Wh S",
    "t": "=V S",
}

_REMNANT = {"1": "=B A -P", "2": "B -Q", "3": "=A +Q D", "4": "=D +P S"}

_NOMINAL = ("D", "Size", "Good", "M", "N")
_ABOVE = tuple(
    (w, z) for i, w in enumerate(_NOMINAL) for z in _NOMINAL[i:]
) + (("P", "P"),)
_APART = tuple((w, "P") for w in _NOMINAL) + tuple(("P", z) for z in _NOMINAL)

_FOWLIE = grammar(
    {
        "bad": "[Good,Good]",
        "big": "[Size,Size]",
        "the": "=N [D,D]",
        "wolf": "[N,N]",
        "woods": "[N,N]",
        "in": "=D [P,P]",
        "near": "[P,P] =D",
    },
    "D",
    specifier_side="right",
    above=_ABOVE,
    apart=_APART,
    adjoins=(("Size", "N"), ("Good", "N"), ("M", "N"), ("P", "N")),
)

_MOVING = grammar(
    {
        "the": "=N [D,D]",
        "wolf": "[N,N]",
        "bad": "[Good,Good]",
        "wolfwh": "[N,N] -Wh",
        "badwh": "[Good,Good] -Wh",
        "c": "=D +Wh S",
        "wolfk": "[N,N] -Case",
        "ck": "=D +Wh +Case S",
    },
    "S",
    above=(("Good", "N"), ("Good", "Good"), ("N", "N")),
    adjoins=(("Good", "N"),),
)


_AGREEMENT = grammar(
    {
        "he": "D -Case{nom.sg3}",
        "him": "D -Case{acc.sg3}",
        "they": "D -Case{nom.pl3}",
        "helps": "=D{+acc} V{+sg3.pres}",
        "help": "=D{+acc} V{-sg3.pres}",
        "trans": "=V{$x} =D Lv{$x}",
        "pres": "=Lv{+pres.$x} +Case{+nom.$x} Tense{fin.$x}",
        "decl": "=Tense{$x} S{decl.$x}",
    },
    "S",
)
_OBJECTS = {"he": "D{nom.sg3}", "him": "D{acc.sg3}", "they": "D{nom.pl3}"}
_AGREEMENT = Grammar(
    lexicon=(
        *_AGREEMENT.lexicon,
        *(Entry(word=word, features=parse_features(text)) for word, text in _OBJECTS.items()),
    ),
    goal=_AGREEMENT.goal,
    specifier_side=_AGREEMENT.specifier_side,
    islands=_AGREEMENT.islands,
    above=_AGREEMENT.above,
    apart=_AGREEMENT.apart,
    adjoins=_AGREEMENT.adjoins,
)


def orderings(words: tuple[str, ...]) -> list[tuple[str, ...]]:
    """List the distinct orderings of a multiset of words.

    Parameters
    ----------
    words
        The words.

    Returns
    -------
    list of tuple of str
        Every distinct permutation, in sorted order.
    """
    return sorted(set(permutations(words)))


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
def _charts(page: str) -> dict[str, DeductionSystem]:
    """Load an example page once and return its compiled charts.

    Parameters
    ----------
    page
        The example page's file name.

    Returns
    -------
    dict[str, DeductionSystem]
        Every deduction of the page, by name.
    """
    roots = _roots()
    program = load(roots[0] / "mg" / "examples" / page, roots=roots)
    return cast(dict[str, DeductionSystem], program.deductions)


def _chart(page: str, name: str) -> DeductionSystem:
    """Read one Counting chart of an example page.

    Parameters
    ----------
    page
        The example page's file name.
    name
        The deduction's name.

    Returns
    -------
    DeductionSystem
        The compiled chart.
    """
    return _charts(page)[name]


def _chart_count(page: str, name: str, sentence: tuple[str, ...]) -> int:
    """Read a chart's goal weight as a derivation count.

    Parameters
    ----------
    page
        The example page's file name.
    name
        The deduction's name.
    sentence
        The words to parse.

    Returns
    -------
    int
        The goal weight, which must be a whole number.
    """
    weight = float(_chart(page, name)(list(sentence)).goal_weight())
    assert weight == int(weight), (name, sentence, weight)
    return int(weight)


def test_pinned_counts_of_the_independent_recognizer() -> None:
    """Pin the independent recognizer on the strings that the example pages test."""
    open_grammar = grammar(_SPECIFIERS, "S")
    closed_grammar = grammar(_SPECIFIERS, "S", islands=True)
    remnant = grammar(_REMNANT, "S")
    cases = [
        (open_grammar, "t o v o", 1),
        (open_grammar, "t v o o", 0),
        (open_grammar, "wh c pic v o", 1),
        (closed_grammar, "wh c pic v o", 0),
        (open_grammar, "wh c o v", 1),
        (closed_grammar, "wh c o v", 1),
        (remnant, "1 4 2 3", 1),
        (remnant, "1 2 4 3", 0),
        (_FOWLIE, "the big bad wolf", 1),
        (_FOWLIE, "the bad big wolf", 0),
        (_FOWLIE, "the wolf in the woods", 1),
        (_FOWLIE, "the big wolf in the woods", 2),
        (_FOWLIE, "the bad big wolf in the woods", 0),
        (_FOWLIE, "the wolf near the woods", 1),
        (_MOVING, "wolfwh c the bad", 1),
        (_MOVING, "c the bad wolfwh", 0),
        (_MOVING, "badwh c the wolf", 1),
        (_MOVING, "c the badwh wolf", 0),
        (_MOVING, "wolfk badwh ck the", 1),
        (_MOVING, "badwh wolfk ck the", 0),
        (_MOVING, "ck the badwh wolfk", 0),
        (_AGREEMENT, "decl he pres trans helps him", 1),
        (_AGREEMENT, "decl him pres trans helps he", 0),
        (_AGREEMENT, "decl him pres trans helps him", 0),
        (_AGREEMENT, "decl they pres trans helps him", 0),
        (_AGREEMENT, "decl they pres trans help him", 1),
        (_AGREEMENT, "decl he pres trans help him", 0),
    ]
    for chosen, text, expected in cases:
        assert count_derivations(chosen, tuple(text.split())) == expected, text


@pytest.mark.parametrize(
    ("page", "name", "chosen", "prefix", "words"),
    [
        ("charts.qvr.md", "Open", grammar(_SPECIFIERS, "S"), (), ("wh", "c", "pic", "v", "o")),
        (
            "charts.qvr.md",
            "Closed",
            grammar(_SPECIFIERS, "S", islands=True),
            (),
            ("wh", "c", "pic", "v", "o"),
        ),
        ("charts.qvr.md", "Open", grammar(_SPECIFIERS, "S"), (), ("t", "o", "v", "o")),
        ("charts.qvr.md", "Remnant", grammar(_REMNANT, "S"), (), ("1", "2", "3", "4")),
        ("ordered.qvr.md", "Fowlie", _FOWLIE, (), ("the", "big", "bad", "wolf")),
        ("ordered.qvr.md", "Fowlie", _FOWLIE, (), ("the", "wolf", "in", "the", "woods")),
        ("ordered.qvr.md", "Moving", _MOVING, (), ("wolfwh", "c", "the", "bad")),
        ("ordered.qvr.md", "Moving", _MOVING, (), ("badwh", "c", "the", "wolf")),
        ("ordered.qvr.md", "Moving", _MOVING, (), ("wolfk", "badwh", "ck", "the")),
        (
            "subcategories.qvr.md",
            "Agreement",
            _AGREEMENT,
            ("decl",),
            ("he", "pres", "trans", "helps", "him"),
        ),
        (
            "subcategories.qvr.md",
            "Agreement",
            _AGREEMENT,
            ("decl",),
            ("they", "pres", "trans", "help", "him"),
        ),
    ],
)
def test_chart_and_independent_recognizer_agree_on_every_ordering(
    page: str, name: str, chosen: Grammar, prefix: tuple[str, ...], words: tuple[str, ...]
) -> None:
    """Compare derivation counts on every distinct ordering of a test's words.

    Parameters
    ----------
    page
        The example page that declares the chart.
    name
        The chart's deduction name.
    chosen
        The same grammar for the independent recognizer.
    prefix
        Words that begin every sentence, in order.
    words
        The multiset of words whose orderings follow the prefix.
    """
    for ordering in orderings(words):
        sentence = (*prefix, *ordering)
        assert _chart_count(page, name, sentence) == count_derivations(chosen, sentence), (
            name,
            sentence,
        )


def strings(words: tuple[str, ...], longest: int) -> list[tuple[str, ...]]:
    """List every string over a vocabulary up to a length.

    Parameters
    ----------
    words
        The vocabulary.
    longest
        The greatest length.

    Returns
    -------
    list of tuple of str
        Every string of one to ``longest`` words, shortest first.
    """
    return [string for length in range(1, longest + 1) for string in product(words, repeat=length)]


@pytest.mark.parametrize(
    ("page", "name", "chosen", "longest"),
    [
        ("charts.qvr.md", "Open", grammar(_SPECIFIERS, "S"), 4),
        ("charts.qvr.md", "Closed", grammar(_SPECIFIERS, "S", islands=True), 4),
        ("charts.qvr.md", "Remnant", grammar(_REMNANT, "S"), 4),
    ],
)
def test_chart_and_independent_recognizer_agree_on_every_short_string(
    page: str, name: str, chosen: Grammar, longest: int
) -> None:
    """Compare derivation counts on every string over a grammar's words up to a length.

    Parameters
    ----------
    page
        The example page that declares the chart.
    name
        The chart's deduction name.
    chosen
        The same grammar for the independent recognizer.
    longest
        The greatest string length.
    """
    vocabulary = tuple(entry.word for entry in chosen.lexicon)
    for sentence in strings(vocabulary, longest):
        assert _chart_count(page, name, sentence) == count_derivations(chosen, sentence), (
            name,
            sentence,
        )


@pytest.mark.parametrize(
    ("page", "name", "chosen", "sentence", "expected"),
    [
        (
            "ordered.qvr.md",
            "Fowlie",
            _FOWLIE,
            ("the", "bad", "big", "wolf", "in", "the", "woods"),
            0,
        ),
        (
            "ordered.qvr.md",
            "Fowlie",
            _FOWLIE,
            ("the", "big", "bad", "wolf", "in", "the", "woods"),
            3,
        ),
        (
            "subcategories.qvr.md",
            "Agreement",
            _AGREEMENT,
            ("decl", "him", "pres", "trans", "helps", "him"),
            0,
        ),
        (
            "subcategories.qvr.md",
            "Agreement",
            _AGREEMENT,
            ("decl", "he", "pres", "trans", "help", "him"),
            0,
        ),
    ],
)
def test_longer_sentences_agree(
    page: str, name: str, chosen: Grammar, sentence: tuple[str, ...], expected: int
) -> None:
    """Compare the chart and the recognizer on sentences that the page's tests leave out.

    Parameters
    ----------
    page
        The example page that declares the chart.
    name
        The chart's deduction name.
    chosen
        The same grammar for the independent recognizer.
    sentence
        The words to parse.
    expected
        The derivation count that both must give.
    """
    assert count_derivations(chosen, sentence) == expected
    assert _chart_count(page, name, sentence) == expected

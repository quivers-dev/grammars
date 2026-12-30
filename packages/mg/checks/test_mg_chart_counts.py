"""Compare the chart signatures with an independent recognizer and test their stated laws.

The recognizer of ``_minimalist.py`` states the published operations and shares
no code with the QVR charts. The tests pin its counts on the strings that the
example pages test and compare it with the charts of
``examples/charts.qvr.md`` (``Remnant``, ``Open``, ``Closed``, ``Consumer``,
``Stranded``, ``Paired``, and ``Control``), ``examples/movement.qvr.md`` (``Grammar``),
``examples/heads.qvr.md`` (``Detached`` and ``MarkedHeads``),
``examples/ordered.qvr.md`` (``Fowlie``, ``Moving``, and ``Island``), and
``examples/subcategories.qvr.md`` (``Agreement``) on every ordering of the words
of each test, after a fixed first word where a grammar's tests fix one. Counting
charts are compared on their counts and Boolean charts on whether a sentence is
derivable. ``Paired`` has a capacity of two movers per licensee.

The remaining tests state, as properties of the charts' derivation hypergraphs,
the laws that the chart pages claim in prose: that every combination of two
stores has at most one derivation and exists exactly when the capacity admits
it (``chart.qvr.md``), that each pass of ordered adjunction is determined by the
item it reads (``chart/ordered.qvr.md``), that each requirement has one verdict
with one derivation (``chart/subcategories.qvr.md``), and that coordination
decides whether two stores are permutations of each other with one derivation
(``chart/attachment.qvr.md``). A last test states, over enumerated small
lexicons, that reading Stabler and Keenan's uniqueness at Move as a capacity
of one changes no count (``recognizer.qvr.md``).

One test runs the other way. The grammar ``Readings`` of
``examples/readings.qvr.md`` pins the places where the chart signatures do not
follow a reading of their sources, which the recognizer does follow, and the
test checks that the recognizer derives every string of that section while the
chart derives only its controls. A further test pins the strings that Torr and
Stabler's bar on dropping covertly moving elements excludes, which neither the
chart nor the recognizer derives.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Callable
from functools import cache
from itertools import permutations, product
from pathlib import Path
from typing import cast

import pytest

from quivers.dsl import load
from quivers.stochastic import ChartView, DeductionSystem

from ._grammar_roots import module_roots
from ._minimalist import (
    Grammar,
    Mark,
    allows,
    count_derivations,
    grammar,
    marks_of,
    subsets,
)

_SPECIFIERS = {
    "wh": "D -Wh",
    "pic": "=D D",
    "o": "D",
    "v": "=D =D V",
    "c": "=V +Wh S",
    "t": "=V S",
}

_REMNANT = {"1": "=B A -P", "2": "B -Q", "3": "=A +Q D", "4": "=D +P C"}

_NOMINAL = ("D", "Size", "Good", "M", "N")
_ABOVE = tuple((w, z) for i, w in enumerate(_NOMINAL) for z in _NOMINAL[i:]) + (("P", "P"),)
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
    order="headinitial",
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

_ISLAND = grammar(
    {
        "the": "=N [D,D]",
        "badwh": "[Good,Good] -Wh",
        "wolfk": "[N,N] -Case",
        "ck": "=D +Wh +Case S",
    },
    "S",
    islands=True,
    above=(("Good", "N"), ("Good", "Good"), ("N", "N")),
    adjoins=(("Good", "N"),),
)

_AGREEMENT = grammar(
    {
        "he": "D -Case{nom.sg3}",
        "him": "D -Case{acc.sg3}",
        "they": "D -Case{nom.pl3}",
        "helps": "=D +Case{+acc} V{+sg3.pres.transitive}",
        "help": "=D +Case{+acc} V{-sg3.pres.transitive}",
        "trans": "=V{+transitive.$x} =D Lv{$x}",
        "pres": "=Lv{+pres.$x} +Case{+nom.$x} Tense{fin.$x}",
        "decl": "=Tense{$x} S{decl.$x}",
    },
    "S",
)

_MOVEMENT = grammar(
    {
        "see": "=D S",
        "saw": "left:D S",
        "ask": "=D +Wh S",
        "ask_twice": "=D +Case +Wh S",
        "ask_both": "=D =D +Wh +Wh S",
        "ask_cycle": "=D cycle:Wh +Wh S",
        "see_cycle": "=D cycle:Wh S",
        "Kim": "D",
        "who": "D -Wh",
        "whom": "D -Case -Wh",
        "whose": "D -Wh -Case",
    },
    "S",
    order="flexible",
)

_CONSUMER = grammar(
    {
        "d": "D",
        "left": "left:D S",
        "object": "D -Case",
        "weak": "right:D weak:Case S",
        "strong": "right:D +Case S",
        "wh": "D -Case -Wh",
        "raise": "right:D +Case weak:Wh S",
        "post": "D post:S",
        "adv": "adjright:S",
        "clause": "S",
        "and": "conj:S",
        "prefix": "rightprefix:V S",
        "suffix": "rightsuffix:V S",
        "bare_prefix": "prefix:V S",
        "v": "right:D V",
        "u": "left:D V",
        "which": "D -Wh",
        "both": "right:D left:D +Case +Wh S",
        "andv": "conj:V",
        "gap": "gap:D/Case/Wh +Case V",
        "bare": "gap:D/Wh V",
        "c": "right:V +Wh S",
        "dup": "right:D left:D +Case +Case S",
    },
    "S",
    order="directional",
    islands=True,
    covert=True,
    rightward=True,
)

_STRANDED = grammar(
    {
        "y": "D -Wh",
        "ob": "D",
        "sj": "D -Nom",
        "tt": "D -Wh -Top",
        "nn": "=D D -Wh",
        "nt": "=D D -Wh -Top",
        "np": "=D D post:S",
        "yp": "D post:S",
        "pw": "prefix:D +Wh S",
        "sw": "suffix:D +Wh S",
        "pk": "prefix:D weak:Wh S",
        "sk": "suffix:D weak:Wh S",
        "pt": "prefix:D Tns",
        "r": "=Tns +Wh S",
        "q": "=Tns weak:Wh S",
        "pn": "prefix:D +Nom Tns",
        "wn": "prefix:D weak:Nom Tns",
        "pi": "prefix:D +Wh Tns",
        "o": "=Tns +Top S",
        "p": "=Tns weak:Top S",
        "pc": "prefix:D cycle:Wh Tns",
        "pr": "prefix:D S",
        "pv": "prefix:D V",
        "and": "conj:V",
        "e": "=V +Wh S",
        "c": "=V weak:Wh S",
        "v0": "V",
        "vi": "=D V",
        "mid": "prefix:V Tns",
        "smid": "suffix:V Tns",
        "mw": "prefix:V Tns -Wh",
        "th": "prefix:Tns +Nom S",
        "ts": "suffix:Tns +Nom S",
        "tp": "prefix:Tns S",
        "tw": "prefix:Tns +Wh S",
        "tk": "prefix:Tns weak:Wh S",
    },
    "S",
    covert=True,
    rightward=True,
)

_DETACHED = grammar(
    {
        "subj": "D -Nom",
        "y": "D -Wh",
        "ob": "D",
        "dd": "=D D",
        "vi": "=D V",
        "vt": "=D =D V",
        "vn": "=D +Nom V",
        "vnt": "=D =D +Nom V",
        "in": "prefix:V S",
        "inc": "prefix:V +Nom S",
        "inw": "prefix:V weak:Wh S",
        "sfx": "suffix:V S",
        "e": "=V +Wh S",
        "t": "=V S",
        "mid": "prefix:V Tns",
        "msp": "prefix:V +Nom Tns",
        "top": "prefix:Tns S",
        "v0": "V",
        "k": "D",
        "vrl": "right:D left:D V",
        "vrr": "right:D right:D V",
        "vlr": "left:D right:D V",
        "vc": "=D cycle:Wh V",
        "ino": "prefix:V +Wh S",
        "vw": "=D weak:Wh V",
        "al": "adjleft:V",
        "ar": "adjright:V",
        "am": "adjleft:V -Wh",
        "gv": "gap:D/Wh V",
        "gn": "gap:D/Nom +Nom V",
        "gc": "gap:D/Nom/Wh +Nom V",
        "yy": "D -Nom -Wh",
        "yp": "D post:V",
        "and": "conj:V",
        "inl": "leftprefix:V S",
        "sfl": "leftsuffix:V S",
        "midl": "leftprefix:V Tns",
        "inr": "rightprefix:V S",
    },
    "S",
    order="flexible",
    covert=True,
    rightward=True,
)

_MARKED_HEADS = grammar(
    {
        "he": "D -Case{nom.sg3}",
        "him": "D -Case{acc.sg3}",
        "sg": "D{sg3}",
        "pl": "D{pl3}",
        "it": "D",
        "helps": "=D +Case{+acc} V{pres}",
        "tr": "=D +Case{+acc} =D V{pres}",
        "vx": "=D{$x} V{pres.$x}",
        "vf": "=D V{pres} -Foc{wh}",
        "v1": "V{pres}",
        "tp": "prefix:V{+pres} S",
        "tq": "prefix:V{+past} S",
        "ts": "prefix:V{+pl3} S",
        "sfs": "suffix:V{+pl3} S",
        "tn": "prefix:V{+pres} +Case{+nom} S",
        "tf": "prefix:V +Foc{+wh} S",
        "mx": "prefix:V{$x} Tns{$x}",
        "cs": "prefix:Tns{+pl3} S",
        "vb": "V{pres} -Foc{wh}",
    },
    "S",
)

_PAIRED = grammar(
    {
        "dwh": "D -Wh",
        "nwh": "N -Wh",
        "vdn": "=D =N V",
        "vnd": "=N =D V",
        "andv": "conj:V",
        "c": "=V +Wh +Wh S",
    },
    "S",
    capacity=2,
)

_CONTROL = grammar(
    {
        "w": "D -Case -Wh",
        "v": "gap:D/Case/Wh +Case V",
        "early": "gap:D/Case/Wh +Case =V +Wh S",
        "late": "gap:D/Case/Wh =V +Case +Wh S",
    },
    "S",
    order="headinitial",
)

_READINGS = grammar(
    {
        "x": "D -Wh -Top",
        "v": "=D V",
        "w": "=V weak:Wh Tns",
        "o": "=Tns +Top S",
        "p": "=Tns weak:Top S",
        "y": "D -Wh",
        "k": "=V cycle:Wh Tns",
        "q": "=Tns weak:Wh S",
        "r": "=Tns +Wh S",
        "and": "conj:V",
        "c": "=V weak:Wh S",
        "e": "=V +Wh S",
        "subj": "D -Nom",
        "ob": "D",
        "vt": "=D =D V",
        "vi": "=D V",
        "dd": "=D D",
        "inc": "prefix:V +Nom S",
        "enc": "suffix:V +Nom S",
        "inw": "prefix:V weak:Wh S",
        "enw": "suffix:V weak:Wh S",
        "vn": "=D +Nom V",
        "in": "prefix:V S",
        "mid": "prefix:V Tns",
        "high": "prefix:Tns +Nom S",
        "v0": "V",
        "top": "prefix:Tns S",
    },
    "S",
    covert=True,
)

_OPEN = grammar(_SPECIFIERS, "S")
_CLOSED = grammar(_SPECIFIERS, "S", islands=True)
_HARKEMA = grammar(_REMNANT, "C")

_COUNTING = {
    "Stranded",
    "Detached",
    "MarkedHeads",
    "Remnant",
    "Open",
    "Closed",
    "Paired",
    "Grammar",
    "Fowlie",
    "Moving",
    "Island",
    "Agreement",
}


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


def _parse(page: str, name: str, sentence: tuple[str, ...]) -> ChartView:
    """Parse a sentence with one chart of an example page.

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
    ChartView
        The completed chart.
    """
    return _charts(page)[name](list(sentence))


def _chart_count(page: str, name: str, sentence: tuple[str, ...]) -> int:
    """Read a Counting chart's goal weight as a derivation count.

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
    weight = float(_parse(page, name, sentence).goal_weight())
    assert weight == int(weight), (name, sentence, weight)
    return int(weight)


def _agree(page: str, name: str, chosen: Grammar, sentence: tuple[str, ...]) -> None:
    """Assert that a chart and the independent recognizer agree on a sentence.

    Parameters
    ----------
    page
        The example page's file name.
    name
        The deduction's name.
    chosen
        The same grammar for the independent recognizer.
    sentence
        The words to parse.
    """
    expected = count_derivations(chosen, sentence)
    if name in _COUNTING:
        assert _chart_count(page, name, sentence) == expected, (name, sentence)
    else:
        derivable = bool(float(_parse(page, name, sentence).goal_weight()))
        assert derivable == (expected > 0), (name, sentence, expected)


def test_pinned_counts_of_the_independent_recognizer() -> None:
    """Pin the independent recognizer on the strings that the example pages test."""
    cases = [
        (_OPEN, "t o v o", 1),
        (_OPEN, "t v o o", 0),
        (_OPEN, "wh c pic v o", 1),
        (_CLOSED, "wh c pic v o", 0),
        (_OPEN, "wh c o v", 1),
        (_CLOSED, "wh c o v", 1),
        (_HARKEMA, "1 4 2 3", 1),
        (_HARKEMA, "1 2 4 3", 0),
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
        (_ISLAND, "wolfk badwh ck the", 1),
        (_ISLAND, "badwh wolfk ck the", 0),
        (_AGREEMENT, "decl he pres trans him helps", 1),
        (_AGREEMENT, "decl him pres trans he helps", 0),
        (_AGREEMENT, "decl him pres trans him helps", 0),
        (_AGREEMENT, "decl they pres trans him helps", 0),
        (_AGREEMENT, "decl they pres trans him help", 1),
        (_AGREEMENT, "decl he pres trans him help", 0),
        (_MOVEMENT, "see Kim", 1),
        (_MOVEMENT, "Kim saw", 1),
        (_MOVEMENT, "Kim see", 0),
        (_MOVEMENT, "who ask", 1),
        (_MOVEMENT, "whom ask_twice", 1),
        (_MOVEMENT, "whom ask", 0),
        (_MOVEMENT, "ask who", 0),
        (_MOVEMENT, "whose ask", 0),
        (_MOVEMENT, "who who ask_both", 0),
        (_MOVEMENT, "who ask_cycle", 1),
        (_MOVEMENT, "see_cycle Kim", 1),
        (_MOVEMENT, "who see_cycle", 0),
        (_MOVEMENT, "ask_cycle Kim", 0),
        (_PAIRED, "dwh nwh c vdn andv vdn", 1),
        (_PAIRED, "dwh nwh c vdn andv vnd", 1),
        (_PAIRED, "dwh nwh c vnd andv vdn", 1),
    ]
    for chosen, text, expected in cases:
        assert count_derivations(chosen, tuple(text.split())) == expected, text
    derivable = [
        (_CONSUMER, "d left", True),
        (_CONSUMER, "left d", False),
        (_CONSUMER, "weak object", True),
        (_CONSUMER, "object weak", False),
        (_CONSUMER, "object strong", True),
        (_CONSUMER, "strong object", False),
        (_CONSUMER, "wh raise", True),
        (_CONSUMER, "left post", True),
        (_CONSUMER, "post left", False),
        (_CONSUMER, "clause adv", True),
        (_CONSUMER, "adv clause", False),
        (_CONSUMER, "clause and clause", True),
        (_CONSUMER, "v prefix d", True),
        (_CONSUMER, "suffix v d", True),
        (_CONSUMER, "v d prefix", False),
        (_CONSUMER, "which object both", True),
        (_CONSUMER, "object object dup", False),
        (_CONSUMER, "which c v andv v", True),
        (_CONSUMER, "wh c gap andv gap", True),
        (_CONSUMER, "which c gap andv gap", False),
        (_CONSUMER, "wh c gap andv bare", False),
        (_CONSUMER, "wh c bare andv gap", False),
        (_CONTROL, "w early v", True),
        (_CONTROL, "w late v", False),
    ]
    for chosen, text, expected in derivable:
        assert (count_derivations(chosen, tuple(text.split())) > 0) == expected, text


_ORDERINGS: list[tuple[str, str, Grammar, tuple[str, ...], tuple[str, ...]]] = [
    ("charts.qvr.md", "Open", _OPEN, (), ("wh", "c", "pic", "v", "o")),
    ("charts.qvr.md", "Closed", _CLOSED, (), ("wh", "c", "pic", "v", "o")),
    ("charts.qvr.md", "Open", _OPEN, (), ("t", "o", "v", "o")),
    ("charts.qvr.md", "Remnant", _HARKEMA, (), ("1", "2", "3", "4")),
    ("ordered.qvr.md", "Fowlie", _FOWLIE, (), ("the", "big", "bad", "wolf")),
    ("ordered.qvr.md", "Fowlie", _FOWLIE, (), ("the", "wolf", "in", "the", "woods")),
    ("ordered.qvr.md", "Moving", _MOVING, (), ("wolfwh", "c", "the", "bad")),
    ("ordered.qvr.md", "Island", _ISLAND, (), ("wolfk", "badwh", "ck", "the")),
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
    ("movement.qvr.md", "Grammar", _MOVEMENT, (), ("see", "Kim")),
    ("movement.qvr.md", "Grammar", _MOVEMENT, (), ("Kim", "saw")),
    ("movement.qvr.md", "Grammar", _MOVEMENT, (), ("who", "ask")),
    ("movement.qvr.md", "Grammar", _MOVEMENT, (), ("whom", "ask_twice")),
    ("movement.qvr.md", "Grammar", _MOVEMENT, (), ("whom", "ask")),
    ("movement.qvr.md", "Grammar", _MOVEMENT, (), ("whose", "ask")),
    ("movement.qvr.md", "Grammar", _MOVEMENT, (), ("who", "who", "ask_both")),
    ("movement.qvr.md", "Grammar", _MOVEMENT, (), ("who", "ask_cycle")),
    ("movement.qvr.md", "Grammar", _MOVEMENT, (), ("see_cycle", "Kim")),
    ("movement.qvr.md", "Grammar", _MOVEMENT, (), ("who", "see_cycle")),
    ("movement.qvr.md", "Grammar", _MOVEMENT, (), ("ask_cycle", "Kim")),
    ("readings.qvr.md", "Readings", _READINGS, (), ("c", "v", "and", "v", "y")),
    ("readings.qvr.md", "Readings", _READINGS, (), ("e", "v", "and", "v", "y")),
    ("readings.qvr.md", "Readings", _READINGS, (), ("c", "v", "y", "and", "v", "y")),
    ("readings.qvr.md", "Readings", _READINGS, (), ("e", "v", "y", "and", "v", "y")),
    ("readings.qvr.md", "Readings", _READINGS, (), ("subj", "vi", "inc")),
    ("readings.qvr.md", "Readings", _READINGS, (), ("subj", "vi", "enc")),
    ("readings.qvr.md", "Readings", _READINGS, (), ("subj", "vi", "inc", "dd")),
    ("readings.qvr.md", "Readings", _READINGS, (), ("subj", "vi", "enc", "dd")),
    ("readings.qvr.md", "Readings", _READINGS, (), ("v", "inw", "y")),
    ("readings.qvr.md", "Readings", _READINGS, (), ("v", "enw", "y")),
    ("readings.qvr.md", "Readings", _READINGS, (), ("v", "inw", "dd", "y")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("d", "left")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("weak", "object")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("object", "strong")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("wh", "raise")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("left", "post")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("clause", "adv")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("clause", "and", "clause")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("v", "prefix", "d")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("suffix", "v", "d")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("v", "bare_prefix", "d")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("u", "prefix", "d")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("suffix", "u", "d")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("which", "object", "both")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("object", "object", "dup")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("which", "c", "v", "andv", "v")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("wh", "c", "gap", "andv", "gap")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("which", "c", "gap", "andv", "gap")),
    ("charts.qvr.md", "Consumer", _CONSUMER, (), ("wh", "c", "gap", "andv", "bare")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "nn", "pw")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "nn", "sw")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "nn", "pk")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "nn", "sk")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("y", "pw")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("y", "sw")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("y", "pk")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("y", "sk")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("y", "pt", "r")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("y", "pt", "q")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "nn", "pt", "r")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "nn", "pt", "q")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("sj", "nn", "pn", "r")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("sj", "nn", "pn", "q")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("sj", "nn", "wn", "r")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("sj", "nn", "wn", "q")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("tt", "pi", "o")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("tt", "pi", "p")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "nt", "pi", "o")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "nt", "pi", "p")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("y", "pc", "r")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "nn", "pc", "r")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("yp", "pr")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "np", "pr")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("y", "nn", "pw")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("y", "nn", "pk")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("v0", "mid", "tp")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("sj", "vi", "mid", "th")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("sj", "vi", "smid", "th")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("sj", "vi", "mid", "ts")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "vi", "mid", "tp")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "vi", "smid", "tp")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("v0", "mw", "tw")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("v0", "mw", "tk")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "vi", "mw", "tw")),
    ("charts.qvr.md", "Stranded", _STRANDED, (), ("ob", "vi", "mw", "tk")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("vn", "in", "subj")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("subj", "vt", "inc", "ob")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("vt", "inw", "ob", "y")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("vt", "in", "ob", "ob")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("subj", "vnt", "in", "ob")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("subj", "vn", "sfx")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("y", "vt", "in", "ob")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("vi", "in", "ob")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("subj", "vi", "inc")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("y", "e", "ob", "vt")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("t", "ob", "vt", "dd", "ob")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("subj", "vi", "mid", "inc")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ob", "vi", "mid", "top")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ob", "ob", "vt", "mid", "top")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("subj", "vn", "mid", "top")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("dd", "ob", "vt", "in", "ob")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("subj", "vi", "msp", "top")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ob", "subj", "vt", "msp", "top")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ob", "vrl", "in", "k")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ob", "vrr", "in", "k")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ob", "vlr", "in", "k")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("subj", "vrl", "inc", "k")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("y", "vc", "ino")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ob", "vc", "in")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("y", "vw", "in")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("al", "vi", "in", "ob")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ar", "vi", "in", "ob")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("al", "ar", "v0", "in")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("am", "vi", "ino", "ob")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("am", "v0", "inw")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("am", "v0", "ino")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("y", "gv", "ino")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("subj", "gn", "in")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("yy", "gc", "ino")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ob", "vi", "inl")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ob", "vi", "sfl")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ob", "k", "vrr", "inl")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ob", "vi", "midl", "top")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("subj", "vn", "inl")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("ob", "vi", "inr")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("v0", "and", "vi", "in", "ob")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("y", "vi", "and", "vi", "ino")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("yp", "vi", "in")),
    ("heads.qvr.md", "Detached", _DETACHED, (), ("yp", "vt", "in", "ob")),
    ("heads.qvr.md", "MarkedHeads", _MARKED_HEADS, (), ("helps", "him", "tp")),
    ("heads.qvr.md", "MarkedHeads", _MARKED_HEADS, (), ("helps", "him", "tq")),
    ("heads.qvr.md", "MarkedHeads", _MARKED_HEADS, (), ("tr", "him", "he", "tn")),
    ("heads.qvr.md", "MarkedHeads", _MARKED_HEADS, (), ("tr", "him", "it", "tp")),
    ("heads.qvr.md", "MarkedHeads", _MARKED_HEADS, (), ("sg", "vx", "ts")),
    ("heads.qvr.md", "MarkedHeads", _MARKED_HEADS, (), ("pl", "vx", "ts")),
    ("heads.qvr.md", "MarkedHeads", _MARKED_HEADS, (), ("pl", "vx", "sfs")),
    ("heads.qvr.md", "MarkedHeads", _MARKED_HEADS, (), ("pl", "vx", "mx", "cs")),
    ("heads.qvr.md", "MarkedHeads", _MARKED_HEADS, (), ("sg", "vx", "mx", "cs")),
    ("heads.qvr.md", "MarkedHeads", _MARKED_HEADS, (), ("it", "vf", "tf")),
    ("heads.qvr.md", "MarkedHeads", _MARKED_HEADS, (), ("v1", "vx", "tp")),
    ("heads.qvr.md", "MarkedHeads", _MARKED_HEADS, (), ("vb", "tf")),
    ("charts.qvr.md", "Control", _CONTROL, (), ("w", "early", "v")),
    ("charts.qvr.md", "Control", _CONTROL, (), ("w", "late", "v")),
    (
        "charts.qvr.md",
        "Paired",
        _PAIRED,
        ("dwh", "nwh", "c"),
        ("vdn", "andv", "vdn"),
    ),
    (
        "charts.qvr.md",
        "Paired",
        _PAIRED,
        ("dwh", "nwh", "c"),
        ("vdn", "andv", "vnd"),
    ),
    ("charts.qvr.md", "Paired", _PAIRED, (), ("dwh", "nwh", "c", "vdn", "andv", "vdn")),
]


def _ordering_id(name: str, prefix: tuple[str, ...], words: tuple[str, ...]) -> str:
    """Name one comparison of orderings by its chart and its words.

    Parameters
    ----------
    name
        The chart's deduction name.
    prefix
        Words that begin every sentence, in order.
    words
        The multiset of words whose orderings follow the prefix.

    Returns
    -------
    str
        ``name-w1.w2...`` with the prefix, if any, before a ``/``.
    """
    ordered = ".".join(words)
    return f"{name}-{'.'.join(prefix)}/{ordered}" if prefix else f"{name}-{ordered}"


@pytest.mark.parametrize(
    ("page", "name", "chosen", "prefix", "words"),
    _ORDERINGS,
    ids=[_ordering_id(name, prefix, words) for _, name, _, prefix, words in _ORDERINGS],
)
def test_chart_and_independent_recognizer_agree_on_every_ordering(
    page: str, name: str, chosen: Grammar, prefix: tuple[str, ...], words: tuple[str, ...]
) -> None:
    """Compare a chart and the recognizer on every distinct ordering of a test's words.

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
        _agree(page, name, chosen, (*prefix, *ordering))


@pytest.mark.parametrize(
    ("page", "name", "chosen", "longest"),
    [
        ("charts.qvr.md", "Open", _OPEN, 4),
        ("charts.qvr.md", "Closed", _CLOSED, 4),
        ("charts.qvr.md", "Remnant", _HARKEMA, 4),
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
    vocabulary = tuple(dict.fromkeys(entry.word for entry in chosen.lexicon))
    for sentence in strings(vocabulary, longest):
        _agree(page, name, chosen, sentence)


@pytest.mark.parametrize(
    ("page", "name", "chosen", "sentence", "expected"),
    [
        ("ordered.qvr.md", "Fowlie", _FOWLIE, ("the", "bad", "big", "wolf", "in", "the", "woods"), 0),
        ("ordered.qvr.md", "Fowlie", _FOWLIE, ("the", "big", "bad", "wolf", "in", "the", "woods"), 3),
        (
            "subcategories.qvr.md",
            "Agreement",
            _AGREEMENT,
            ("decl", "him", "pres", "trans", "him", "helps"),
            0,
        ),
        (
            "subcategories.qvr.md",
            "Agreement",
            _AGREEMENT,
            ("decl", "he", "pres", "trans", "him", "help"),
            0,
        ),
        ("charts.qvr.md", "Stranded", _STRANDED, ("e", "y", "pv", "and", "y", "pv"), 1),
        ("charts.qvr.md", "Stranded", _STRANDED, ("c", "y", "pv", "and", "y", "pv"), 1),
        ("charts.qvr.md", "Stranded", _STRANDED, ("ob", "e", "nn", "pv", "and", "nn", "pv"), 1),
        ("charts.qvr.md", "Stranded", _STRANDED, ("c", "nn", "pv", "and", "nn", "pv", "ob"), 1),
        ("charts.qvr.md", "Stranded", _STRANDED, ("c", "y", "pv", "and", "nn", "pv", "ob"), 1),
        ("charts.qvr.md", "Stranded", _STRANDED, ("c", "nn", "pv", "and", "y", "pv", "ob"), 0),
        ("charts.qvr.md", "Stranded", _STRANDED, ("nn", "pv", "ob", "and", "y", "pv", "e"), 0),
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


Term = tuple[str | int | tuple, ...]


def _atom(term: Term) -> str:
    """Read the name of an atom term.

    Parameters
    ----------
    term
        A term ``("atom", name)``.

    Returns
    -------
    str
        The name.
    """
    assert term[0] == "atom", term
    return cast(str, term[1])


def _holds(term: Term) -> list[Term]:
    """Read a store term as its list of entries.

    Parameters
    ----------
    term
        A chain of ``hold`` terms ending in ``nil``.

    Returns
    -------
    list of Term
        Each entry's interval, status, exposed licensee, and remaining
        licensees, in order.
    """
    entries = []
    while term != ("atom", "nil"):
        assert term[0] == "hold", term
        entries.append(term[1:6])
        term = cast(Term, term[6])
    return entries


def _store(entries: list[Term]) -> Term:
    """Write a list of entries as a store term.

    Parameters
    ----------
    entries
        Each entry's five components.

    Returns
    -------
    Term
        The chain of ``hold`` terms.
    """
    term: Term = ("atom", "nil")
    for entry in reversed(entries):
        term = ("hold", *entry, term)
    return term


def _sequence(term: Term) -> list[Term]:
    """Read a feature sequence term as its list of features.

    Parameters
    ----------
    term
        A chain of ``next`` terms ending in ``end``.

    Returns
    -------
    list of Term
        The features in order.
    """
    features = []
    while term != ("atom", "end"):
        assert term[0] == "next", term
        features.append(cast(Term, term[1]))
        term = cast(Term, term[2])
    return features


def _write(features: list[Term], tail: Term) -> Term:
    """Write a list of features in front of a sequence term.

    Parameters
    ----------
    features
        The features in order.
    tail
        The sequence they precede.

    Returns
    -------
    Term
        The chain of ``next`` terms.
    """
    for feature in reversed(features):
        tail = ("next", feature, tail)
    return tail


def _walks(
    view: ChartView, rules: frozenset[str], starts: list[Term], target: Callable[[Term], bool]
) -> dict[Term, Counter[Term]]:
    """Count the paths of single-premise walk steps from each start item.

    Parameters
    ----------
    view
        A completed chart.
    rules
        The names of the walk rules; the walked item is the first premise of
        each, and any other premise is a fact.
    starts
        The items at which walks begin.
    target
        Whether an item is one at which walks end.

    Returns
    -------
    dict[Term, Counter[Term]]
        For each start, the number of distinct paths to each item of the
        target predicate.
    """
    following: dict[Term, list[Term]] = {}
    for item, _ in view.chart.items():
        for _, rule, premises in view.derivations(item):
            if rule in rules:
                following.setdefault(cast(Term, premises[0]), []).append(cast(Term, item))

    @cache
    def ends(item: Term) -> tuple[tuple[Term, int], ...]:
        """Count the paths from one item to each target item.

        Parameters
        ----------
        item
            A walk item.

        Returns
        -------
        tuple of (Term, int)
            Each reachable target item with its number of paths.
        """
        found: Counter[Term] = Counter()
        if target(item):
            found[item] += 1
        for successor in following.get(item, ()):
            for end, paths in ends(successor):
                found[end] += paths
        return tuple(found.items())

    return {start: Counter(dict(ends(start))) for start in starts}


def _is(predicate: str) -> Callable[[Term], bool]:
    """Recognize the items of one predicate.

    Parameters
    ----------
    predicate
        The predicate.

    Returns
    -------
    Callable[[Term], bool]
        Whether an item has that predicate.
    """
    return lambda item: item[0] == predicate


def _verdict(item: Term) -> bool:
    """Recognize the end of a test of requirements.

    Parameters
    ----------
    item
        A chart item.

    Returns
    -------
    bool
        Whether the item is a ``test`` with no marks left to test.
    """
    return item[0] == "test" and item[2] == ("atom", "bare")


def _items(view: ChartView, predicate: str) -> list[Term]:
    """List the chart items of one predicate.

    Parameters
    ----------
    view
        A completed chart.
    predicate
        The predicate.

    Returns
    -------
    list of Term
        The items.
    """
    return [cast(Term, item) for item, _ in view.chart.items() if item[0] == predicate]


def _numeral(term: Term) -> int:
    """Read a unary numeral.

    Parameters
    ----------
    term
        ``zero`` under some number of ``succ``.

    Returns
    -------
    int
        Its value.
    """
    value = 0
    while term != ("atom", "zero"):
        term = cast(Term, term[1])
        value += 1
    return value


_STORE_RULES = frozenset(
    ("direct", "gather", "reverse", "reversed", "settle", "check", "distinct", "compete", "admit")
)

_STORE_SENTENCES = [
    ("charts.qvr.md", "Remnant", ("1", "4", "2", "3")),
    ("charts.qvr.md", "Open", ("wh", "c", "pic", "v", "o")),
    ("charts.qvr.md", "Open", ("t", "o", "v", "o")),
    ("charts.qvr.md", "Paired", ("dwh", "nwh", "c", "vdn", "andv", "vnd")),
    ("movement.qvr.md", "Grammar", ("who", "who", "ask_both")),
]


@pytest.mark.parametrize(("page", "name", "sentence"), _STORE_SENTENCES)
def test_every_combination_of_two_stores_has_at_most_one_derivation(
    page: str, name: str, sentence: tuple[str, ...]
) -> None:
    """Follow every pool of a chart to the state it combines into.

    ``chart.qvr.md`` states that a pool of the stores ``mu`` and ``nu`` derives
    the state with the store ``mu nu`` exactly when no more than the capacity of
    its entries expose any one licensee (or at once when ``mu`` is empty), and
    that every combination has at most one derivation.

    Parameters
    ----------
    page
        The example page that declares the chart.
    name
        The chart's deduction name.
    sentence
        The words to parse.
    """
    view = _parse(page, name, sentence)
    (capacity,) = (_numeral(cast(Term, item[1])) for item in _items(view, "capacity"))
    pools = _items(view, "pool")
    assert pools, sentence
    walks = _walks(view, _STORE_RULES, pools, _is("state"))
    rejected = 0
    for pool in pools:
        _, i, j, rest, _, first, second = pool
        mu, nu = _holds(cast(Term, first)), _holds(cast(Term, second))
        exposed = Counter(entry[3] for entry in mu + nu)
        admitted = not mu or max(exposed.values()) <= capacity
        rejected += not admitted
        expected = {("state", i, j, ("atom", "derived"), rest, _store(mu + nu)): 1} if admitted else {}
        assert dict(walks[pool]) == expected, pool
    if name == "Grammar":
        assert rejected, "no pool of this sentence exceeds the capacity"


_ORDERED_ASSEMBLY = frozenset(
    (
        "assemble_select",
        "assemble_left",
        "assemble_right",
        "assemble_license",
        "assembled",
        "assembled_moving",
    )
)
_ORDERED_UNWINDING = frozenset(("unwind_step", "unwound"))
_UNPLACED_UNWINDING = frozenset(("unplaced_step", "unplaced_unwound"))
_PASSED = ("Sel", "LeftSel", "RightSel", "Lic")


@pytest.mark.parametrize(
    ("name", "sentence", "seconds"),
    [
        ("Fowlie", ("the", "big", "bad", "wolf", "in", "the", "woods"), {"unwind"}),
        ("Moving", ("wolfk", "badwh", "ck", "the"), {"unplaced_unwind"}),
        ("Moving", ("wolfwh", "c", "the", "bad"), {"unwind"}),
    ],
)
def test_each_pass_of_ordered_adjunction_is_determined_by_the_item_it_reads(
    name: str, sentence: tuple[str, ...], seconds: set[str]
) -> None:
    """Follow both passes of every ordered adjunction in a chart.

    ``chart/ordered.qvr.md`` states that the first pass reverses the
    selectors and licensors of a modifier up to its first licensee or the end,
    that the second moves them back onto the front of the new category, and
    that each pass is determined by the item it reads. The second pass is
    ``unwind`` when the host is placed and ``unplaced_unwind`` when Fowlie's
    fifth case, stated by ``EmptyHead``, stores both host and modifier.

    Parameters
    ----------
    name
        The chart's deduction name in ``examples/ordered.qvr.md``.
    sentence
        The words to parse.
    seconds
        The second passes the sentence's chart begins: ``unwind``,
        ``unplaced_unwind``, or both.
    """
    view = _parse("ordered.qvr.md", name, sentence)
    starts = [item for item in _items(view, "assemble") if item[4] == ("atom", "end")]
    assert starts, sentence
    for start, ends in _walks(view, _ORDERED_ASSEMBLY, starts, _is("adjunct")).items():
        _, i, j, w, _, features, store = start
        sequence = _sequence(cast(Term, features))
        count = 0
        while count < len(sequence) and sequence[count][0] in _PASSED:
            count += 1
        rest = sequence[count:]
        if rest and rest[0][0] != "Lce":
            assert not ends, start
            continue
        reversed_alpha = _write(list(reversed(sequence[:count])), ("atom", "end"))
        assert dict(ends) == {
            ("adjunct", i, j, w, reversed_alpha, _write(rest, ("atom", "end")), store): 1
        }, start
    begun = set()
    for kind, rules in (("unwind", _ORDERED_UNWINDING), ("unplaced_unwind", _UNPLACED_UNWINDING)):
        unwinds = [
            cast(Term, item)
            for item, _ in view.chart.items()
            if item[0] == kind
            and any(rule not in rules for _, rule, _ in view.derivations(item))
        ]
        if unwinds:
            begun.add(kind)
        for start, ends in _walks(view, rules, unwinds, _is("pool")).items():
            accumulated, built, first, second = start[-4:]
            restored = _write(list(reversed(_sequence(cast(Term, accumulated)))), cast(Term, built))
            if kind == "unwind":
                span, placed = start[1:3], restored
            else:
                span, placed = (0, 0), ("unplaced", restored)
            expected = ("pool", *span, placed, ("atom", "join"), first, second)
            assert dict(ends) == {expected: 1}, start
    assert begun == seconds, sentence


_REQUIREMENT_RULES = frozenset(
    (
        "test_property",
        "test_variable",
        "test_require",
        "eval_either",
        "eval_present",
        "eval_absent",
        "look_other_property",
        "look_requirement",
        "look_variable",
        "present_found",
        "absent_found",
        "present_missing",
        "absent_missing",
        "satisfied",
        "first_holds",
        "first_fails",
    )
)


_SCAN_RULES = frozenset(
    (
        "look_other_property",
        "look_requirement",
        "look_variable",
        "present_found",
        "absent_found",
        "present_missing",
        "absent_missing",
    )
)


def _requirement(term: Term) -> str:
    """Write a requirement term in the notation of ``Mark``.

    Parameters
    ----------
    term
        ``present(p)``, ``absent(p)``, or ``either(q, r)``.

    Returns
    -------
    str
        Its alternatives joined by ``|``, each ``+p`` or ``-p``.
    """
    if term[0] == "either":
        return _requirement(cast(Term, term[1])) + "|" + _requirement(cast(Term, term[2]))
    sign = {"present": "+", "absent": "-"}[cast(str, term[0])]
    return sign + _atom(cast(Term, term[1]))


def _marks(term: Term) -> tuple[Mark, ...]:
    """Read a list of marks.

    Parameters
    ----------
    term
        A chain of ``mark`` terms ending in ``bare``.

    Returns
    -------
    tuple of Mark
        The marks.
    """
    marks = []
    while term != ("atom", "bare"):
        mark = cast(Term, term[1])
        if mark[0] == "require":
            marks.append(Mark(kind="require", text=_requirement(cast(Term, mark[1]))))
        else:
            marks.append(Mark(kind=cast(str, mark[0]), text=_atom(cast(Term, mark[1]))))
        term = cast(Term, term[2])
    return marks_of(marks)


@pytest.mark.parametrize(
    ("sentence", "verdicts"),
    [
        (("decl", "he", "pres", "trans", "him", "helps"), {True}),
        (("decl", "they", "pres", "trans", "him", "helps"), {True, False}),
        (("decl", "him", "pres", "trans", "he", "help"), {True, False}),
    ],
)
def test_each_requirement_has_one_verdict_with_one_derivation(
    sentence: tuple[str, ...], verdicts: set[bool]
) -> None:
    """Follow every test of requirements in the subcategory chart.

    ``chart/subcategories.qvr.md`` states that each requirement is evaluated to
    one verdict with exactly one derivation, and so the test of a checking
    feature's marks against a checked feature's marks passes once, when Torr's
    requirements hold, and otherwise not at all. The scan for each property
    stops at its first occurrence, so that each ``present`` or ``absent``
    reaches one verdict by one path.

    Parameters
    ----------
    sentence
        The words to parse with ``Agreement``.
    verdicts
        The verdicts Torr's requirements give over the sentence's tests. A
        selector without requirements passes in every sentence, and a pronoun
        or a verb in the wrong position fails at a case licensor.
    """
    view = _parse("subcategories.qvr.md", "Agreement", sentence)
    looks = [
        cast(Term, item)
        for item, _ in view.chart.items()
        if item[0] == "look"
        and any(rule in ("eval_present", "eval_absent") for _, rule, _ in view.derivations(item))
    ]
    assert looks, sentence
    for start, ends in _walks(view, _SCAN_RULES, looks, _is("result")).items():
        _, context, polarity, name, marks, then = start
        found = Mark(kind="property", text=_atom(cast(Term, name))) in _marks(cast(Term, marks))
        yes = found == (polarity == ("atom", "need"))
        verdict = ("result", context, ("atom", "yes" if yes else "no"), then)
        assert dict(ends) == {verdict: 1}, start
    starts = [item for item in _items(view, "test") if item[2] == cast(Term, item[1])[7]]
    assert starts, sentence
    outcomes = set()
    for start, ends in _walks(view, _REQUIREMENT_RULES, starts, _verdict).items():
        context = cast(Term, start[1])
        holds = allows(_marks(cast(Term, context[7])), _marks(cast(Term, context[8])))
        outcomes.add(holds)
        expected = {("test", context, ("atom", "bare")): 1} if holds else {}
        assert dict(ends) == expected, start
    assert outcomes == verdicts, sentence


_PAIRING_RULES = frozenset(
    ("share", "share_gap", "locate_skip", "locate_match", "unlocate_step", "unlocated", "paired")
)


@pytest.mark.parametrize(
    "sentence",
    [
        ("dwh", "nwh", "c", "vdn", "andv", "vdn"),
        ("dwh", "nwh", "c", "vdn", "andv", "vnd"),
        ("dwh", "nwh", "c", "vnd", "andv", "vdn"),
    ],
)
def test_coordination_decides_permutations_of_stores_with_one_derivation(
    sentence: tuple[str, ...],
) -> None:
    """Follow every pairing of two conjuncts in the ``Paired`` chart.

    ``chart/attachment.qvr.md`` states that the pairing derives the coordinated
    state exactly when the second store is a permutation of the first whose
    entries are pending, in any order and under any capacity, with one
    derivation for each pair of stores and the second store in the result, and that the walk passes every entry
    that differs from the sought entry in any component and stops at the
    first identical one.

    Parameters
    ----------
    sentence
        The words to parse.
    """
    view = _parse("charts.qvr.md", "Paired", sentence)
    steps = Counter()
    for item, _ in view.chart.items():
        for _, rule, premises in view.derivations(item):
            if rule not in ("locate_skip", "locate_match"):
                continue
            walked = cast(Term, premises[0])
            entry = cast(Term, walked[11])
            identical = entry[1:6] == walked[6:11]
            assert identical == (rule == "locate_match"), (rule, walked)
            steps[rule] += 1
    assert steps["locate_match"], steps
    assert bool(steps["locate_skip"]) == (sentence[3] != sentence[5]), steps
    starts = [item for item in _items(view, "pairing") if item[4] == item[6]]
    assert starts, sentence
    orders = set()
    for start, ends in _walks(view, _PAIRING_RULES, starts, _is("state")).items():
        _, i, j, features, _, first, second = start
        mu, nu = _holds(cast(Term, first)), _holds(cast(Term, second))
        orders.add(mu == nu)
        paired = Counter(mu) == Counter(nu) and all(entry[2] == ("atom", "pending") for entry in mu)
        conclusion = ("state", i, j, ("atom", "derived"), features, second)
        assert dict(ends) == ({conclusion: 1} if paired else {}), start
    if sentence[3] != sentence[5]:
        assert False in orders, "no pairing compares stores in different orders"


_DEPARTURES = [
    ("p w v x", True),
    ("o w v x", False),
    ("y r k v", True),
    ("q k v y", False),
    ("y e v and v", True),
    ("c v and v y", True),
    ("subj vi inc dd", True),
    ("subj vi inc", True),
    ("subj enc vi", True),
    ("v inw y", True),
    ("enw v y", True),
    ("vt inw ob y", True),
    ("subj vt inc ob", True),
    ("vn in subj", True),
    ("subj vi mid high", True),
    ("v0 mid top", True),
]


@pytest.mark.parametrize(("sentence", "chart_derives"), _DEPARTURES)
def test_the_chart_rejects_exactly_the_strings_that_the_other_reading_adds(
    sentence: str, chart_derives: bool
) -> None:
    """Show that ``Readings`` rejects what the independent recognizer derives.

    The grammar ``Readings`` of ``examples/readings.qvr.md`` pins three places
    where the chart signatures do not follow a reading of their sources. The
    independent recognizer follows that reading, and so it derives every string
    of the section, while the chart derives only the controls.

    Parameters
    ----------
    sentence
        The words, separated by spaces.
    chart_derives
        Whether the chart derives the string.
    """
    words = tuple(sentence.split())
    assert count_derivations(_READINGS, words) > 0, sentence
    derivable = bool(float(_parse("readings.qvr.md", "Readings", words).goal_weight()))
    assert derivable == chart_derives, sentence


@pytest.mark.parametrize("sentence", ["y e v y and v", "c v y and v", "c v y and v y"])
def test_a_covertly_moving_element_of_a_specifier_conjunct_is_not_dropped(sentence: str) -> None:
    """Show that the chart and the recognizer keep Torr and Stabler's bar.

    Appendix A of Torr & Stabler (2016) excludes *Pete's sister, Jack likes
    Pete's sister and Mary hates*, in which the specifier conjunct's object moves
    covertly and the complement conjunct's object overtly, by barring the
    operation that drops movers from covertly moving elements. The first string
    has this structure. In the second and third, the licensor above the
    coordination is covert.

    Parameters
    ----------
    sentence
        The words, separated by spaces.
    """
    words = tuple(sentence.split())
    assert count_derivations(_READINGS, words) == 0, sentence
    assert not bool(float(_parse("readings.qvr.md", "Readings", words).goal_weight())), sentence


@pytest.mark.parametrize(
    ("sentence", "expected"),
    [("vx ts pl", 1), ("vx ts sg", 0), ("vx mx cs pl", 1), ("vx mx cs sg", 0), ("helps tq him", 0)],
)
def test_an_incorporating_selector_tests_and_copies_marks(sentence: str, expected: int) -> None:
    """Count derivations in which a selector with marks incorporates a head.

    Merge tests the requirements of every selector and copies the marks of the
    selected category to the selector's variables (Torr 2018, §§3.1 and 3.2),
    and an incorporating selector is one of them. The word ``ts`` requires a
    plural mark that its verb copies from the object, ``mx`` passes that mark on
    to the head above it, and ``tq`` requires a mark that no verb has.

    Parameters
    ----------
    sentence
        The words, separated by spaces.
    expected
        The number of derivations.
    """
    assert count_derivations(_MARKED_HEADS, tuple(sentence.split())) == expected


_POOL = ("=A =A B", "A -F", "=B +F +F C", "=A B", "=B +F C", "A -F -F", "=B C", "A")


def test_uniqueness_at_move_and_a_capacity_of_one_give_the_same_counts() -> None:
    """Count every short string over enumerated lexicons under both readings.

    ``recognizer.qvr.md`` reads Stabler and Keenan's uniqueness of the attracted
    mover at Move as a capacity of one mover per licensee in every store, since
    a store with two chains that expose one licensee can never converge. The
    test compares the counts under both readings over every lexicon of three
    entries from a pool and every string of up to four words, and checks that
    a capacity of two changes some count, so that the lexicons do build stores
    with competing chains.
    """
    compared = differing = derivable = 0
    for lexicon in subsets(_POOL, 3):
        entries = {f"w{index}": text for index, text in enumerate(lexicon)}
        unique = grammar(entries, "C", capacity=0)
        single = grammar(entries, "C", capacity=1)
        double = grammar(entries, "C", capacity=2)
        for sentence in strings(tuple(entries), 4):
            count = count_derivations(single, sentence)
            assert count_derivations(unique, sentence) == count, (lexicon, sentence)
            compared += 1
            derivable += count > 0
            differing += count_derivations(double, sentence) != count
    assert compared == 56 * 120
    assert derivable and differing, (derivable, differing)


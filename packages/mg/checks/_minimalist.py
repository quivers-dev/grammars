"""An independent recognizer for minimalist grammars over Harkema's items.

The recognizer states the operations of the published formalisms directly and
shares no code or reading with the QVR modules of mg. Each item records the
head chain of a phrase as Stabler's triple of a left part, a head, and a right
part, each an interval of the input or empty, together with its remaining
features, whether it is lexical, and a store of movers. A store is a multiset,
kept sorted so that equal stores are equal values. The operations are:

- Merge and Move of Stabler (1997) over the triples of Stabler (2001), with the
  side of an argument given by the selector's direction and the order of
  selection: by status (Stabler & Keenan), head-initial, directional, in which
  a derived head takes no argument on its right (Torr & Stabler 2016, §2.2 and
  footnote 8), and flexible;
- the Shortest Move Constraint, generalized to a capacity of movers per
  exposed licensee, and Stabler and Keenan's uniqueness of the attracted
  mover at Move;
- the specifier island of Torr & Stabler (2016, §2.2): only a lexical selector
  takes an argument whose store is not empty;
- covert movement after Stabler (1997) as Torr & Stabler (2016, §2.3.4) adopt
  it: a weak licensor moves features and leaves the phonetic material in the
  last position it reached, which is its Merge position or the landing site
  of its last overt movement, and an overt licensor after a weak one moves
  no phonetic material;
- rightward movement, the ``R_MOVE`` rule of Torr & Stabler (2016, §2.3.2 and
  Figure 6): a licensee ``x~`` that is a mover's last feature lands to the
  right of a derived phrase of category ``x``, which keeps its category;
- adjunction (Torr & Stabler 2016, §2.3.1 and Figure 5, after Frey & Gärtner
  2002): an adjunct with an empty store attaches on its side and the host
  keeps its features, and an adjunct with licensees enters the host's store;
- head movement, ``merge_hm1`` and ``merge_hm2`` of Torr & Stabler (2016,
  §2.3.3 and Figure 7, after Stabler 2001): a lexical selector takes the head
  string of its complement into its own head, and the complement's other
  material is on the side of the selection or, when the complement has licensees, a chain of
  the store. That material may be empty, and the chain then has no string;
- coordination as Torr & Stabler (2016, §§3 and 4.1, Figure 9, footnotes 30
  and 32, and Appendix A) state it: the coordinator ``x= =x x`` takes two
  conjuncts with no licensees, the second as a specifier whose movers are
  dropped because they are identical to the movers of the first, ``l = k``. A
  covertly moving chain is never dropped, and a chain that carries its material
  is dropped under identity of features with a covertly moving chain of the
  first conjunct, whose string is empty;
- hypotheses after Kobele (2008, §2): a gap selector assumes a missing
  expression of a stated type, which behaves as a mover; two identical
  hypotheses may be unified when stores are combined at Merge but not at
  Move; and the overt filler of the full type lands where the hypothesis
  checks its last licensee;
- the optional licensor ``+f?`` of Torr & Stabler (2016, footnote 33), which
  attracts a mover that exposes ``-f`` without checking it and deletes itself
  when no mover exposes ``-f``;
- Fowlie's Adjoin (2013, Definition 5.3, all five cases) over category pairs;
- Torr's selectional properties, requirements, and variables (2018, §§3.1 to
  3.3 with footnotes 12, 14, and 15), checked at each Merge and Move.

The recognizer saturates the items reachable from the lexical items of a
sentence, records each rule instance as a hyperedge labeled by its rule and its
chosen mover, and counts the derivation trees of the complete items.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Iterable, Iterator
from functools import cache
from itertools import combinations

import didactic.api as dx


_SELECTORS = ("sel", "lsel", "rsel")
_KINDS = (
    "sel",
    "lsel",
    "rsel",
    "prefix",
    "lprefix",
    "rprefix",
    "suffix",
    "lsuffix",
    "rsuffix",
    "gap",
    "conjc",
    "conjs",
    "cat",
    "lic",
    "weak",
    "cycle",
    "lce",
    "post",
    "pair",
    "adjl",
    "adjr",
)
_ORDERS = ("structural", "headinitial", "directional", "flexible")
_KEYWORDS = {
    "left": "lsel",
    "right": "rsel",
    "prefix": "prefix",
    "leftprefix": "lprefix",
    "rightprefix": "rprefix",
    "suffix": "suffix",
    "leftsuffix": "lsuffix",
    "rightsuffix": "rsuffix",
    "weak": "weak",
    "cycle": "cycle",
    "post": "post",
    "adjleft": "adjl",
    "adjright": "adjr",
}

_INCORPORATING = {
    "prefix": ("sel", "prefix"),
    "lprefix": ("lsel", "prefix"),
    "rprefix": ("rsel", "prefix"),
    "suffix": ("sel", "suffix"),
    "lsuffix": ("lsel", "suffix"),
    "rsuffix": ("rsel", "suffix"),
}


class Span(dx.Model):
    """An interval of the input, or the empty string.

    Attributes
    ----------
    start
        The left edge, or -1 for the empty string.
    end
        The right edge, or -1 for the empty string.
    """

    start: int
    end: int


_EMPTY = Span(start=-1, end=-1)


class Mark(dx.Model):
    """One of Torr's selectional marks on a feature.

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
    """A feature of a lexical item or chain.

    Attributes
    ----------
    kind
        The kind: ``sel`` (selection by status), ``lsel`` and ``rsel``
        (leftward and rightward selection), ``prefix`` and ``suffix`` (head
        movement), ``gap`` (a hypothesis), ``conjc`` and ``conjs`` (the two
        selectors of a coordinator), ``cat``, ``lic`` (overt licensor),
        ``weak`` (covert licensor), ``cycle`` (optional licensor), ``lce``,
        ``post`` (rightward licensee), ``pair`` (Fowlie's category pair), and
        ``adjl`` and ``adjr`` (an adjunct that precedes or follows its host).
    name
        The feature's category or licensing name; for a pair, its first element.
    level
        The second element of a category pair, and the empty string otherwise.
    marks
        The feature's marks, sorted and without repetition.
    assumed
        For a gap, the licensees of the assumed expression, in order.
    """

    kind: str
    name: str
    level: str = ""
    marks: tuple[Mark, ...] = ()
    assumed: tuple[str, ...] = ()


class Mover(dx.Model):
    """A stored chain.

    Attributes
    ----------
    start
        The left edge of the chain's phonetic material, or -1 when it has none.
    end
        The right edge of the chain's phonetic material, or -1 when it has none.
    features
        The remaining features, the first of which is a licensee.
    status
        ``pending`` while the chain carries its material, ``fixed`` once its
        material has been placed for a weak licensor, ``covert`` after a weak
        licensor has moved it, and ``missing`` for a hypothesis.
    assumed
        For a hypothesis, the full feature sequence of the expression it
        stands for.
    """

    start: int
    end: int
    features: tuple[Feature, ...]
    status: str = "pending"
    assumed: tuple[Feature, ...] = ()


class Item(dx.Model):
    """A chart item.

    Attributes
    ----------
    left
        The material before the head.
    head
        The head's material.
    right
        The material after the head.
    lexical
        Whether the item is lexical.
    features
        The head chain's remaining features.
    movers
        The store, sorted.
    """

    left: Span
    head: Span
    right: Span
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
    """A lexicon with the options of the formalism.

    Attributes
    ----------
    lexicon
        The lexical entries; a word may have several.
    goal
        The goal category.
    order
        The order of selection: ``structural``, ``headinitial``,
        ``directional``, or ``flexible``.
    islands
        Whether an argument of a derived selector must have an empty store.
    capacity
        The number of movers that may expose one licensee in a store, or zero
        for no bound at the store and a unique attracted mover at Move.
    covert
        Whether a moving phrase may leave its material for a weak licensor.
    rightward
        Whether rightward licensees can land.
    above
        The pairs ``(w, z)`` with ``w >= z`` in Fowlie's partial order.
    apart
        The pairs of incomparable categories.
    adjoins
        The pairs ``(w, y)`` such that ``w`` may modify ``y``.
    """

    lexicon: tuple[Entry, ...]
    goal: str
    order: str
    islands: bool
    capacity: int
    covert: bool
    rightward: bool
    above: tuple[Relation, ...]
    apart: tuple[Relation, ...]
    adjoins: tuple[Relation, ...]


def parse_marks(text: str) -> tuple[Mark, ...]:
    """Read a set of marks written as dot-separated tokens.

    Parameters
    ----------
    text
        Tokens of the forms ``$x`` (variable), ``+p``, ``-p``, or alternatives
        such as ``+p|+q`` (requirement), and ``p`` (property).

    Returns
    -------
    tuple of Mark
        The marks, sorted and without repetition.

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
    return marks_of(marks)


def marks_of(marks: Iterable[Mark]) -> tuple[Mark, ...]:
    """Write a set of marks in its sorted form.

    Parameters
    ----------
    marks
        The marks, possibly repeated.

    Returns
    -------
    tuple of Mark
        The distinct marks sorted by kind and text.
    """
    return tuple(sorted(set(marks), key=lambda mark: (mark.kind, mark.text)))


def parse_features(text: str) -> tuple[Feature, ...]:
    """Read a feature sequence written as space-separated tokens.

    Parameters
    ----------
    text
        Tokens of the forms ``=f`` (selection by status), ``f`` (category),
        ``+f`` (overt licensor), ``-f`` (licensee), ``[w,z]`` (category pair),
        ``left:f``, ``right:f``, ``prefix:f``, ``suffix:f``, ``leftprefix:f``,
        ``rightprefix:f``, ``leftsuffix:f``, ``rightsuffix:f``, ``weak:f``,
        ``cycle:f``, ``post:f``, ``adjleft:f``, ``adjright:f``, ``conj:f``
        (a coordinator of category ``f``, read as its two selectors and its
        category), and ``gap:d/g/h`` (a hypothesis of category ``d`` with the
        licensees ``g`` and ``h``). The tokens ``=f``, ``f``, ``+f``, ``-f``,
        and ``[w,z]`` may be followed by marks in braces, as in ``=d{+acc}``.

    Returns
    -------
    tuple of Feature
        The features in order.

    Raises
    ------
    ValueError
        If a token is empty, has an unknown keyword, or is a gap without
        licensees.
    """
    features: list[Feature] = []
    for written in text.split():
        token, _, rest = written.partition("{")
        marks = parse_marks(rest.removesuffix("}"))
        keyword, colon, name = token.partition(":")
        if colon:
            if keyword == "conj":
                features.extend(
                    (
                        Feature(kind="conjc", name=name),
                        Feature(kind="conjs", name=name),
                        Feature(kind="cat", name=name),
                    )
                )
            elif keyword == "gap":
                category, *licensees = name.split("/")
                if not licensees:
                    raise ValueError("a hypothesis needs a licensee")
                features.append(Feature(kind="gap", name=category, assumed=tuple(licensees)))
            elif keyword in _KEYWORDS:
                features.append(Feature(kind=_KEYWORDS[keyword], name=name, marks=marks))
            else:
                raise ValueError(f"unknown feature keyword {keyword!r}")
        elif not token:
            raise ValueError("empty feature token")
        elif token.startswith("="):
            features.append(Feature(kind="sel", name=token[1:], marks=marks))
        elif token.startswith("+"):
            features.append(Feature(kind="lic", name=token[1:], marks=marks))
        elif token.startswith("-"):
            features.append(Feature(kind="lce", name=token[1:], marks=marks))
        elif token.startswith("["):
            first, second = token.strip("[]").split(",")
            features.append(Feature(kind="pair", name=first, level=second, marks=marks))
        else:
            features.append(Feature(kind="cat", name=token, marks=marks))
    return tuple(features)


def allows(positive: tuple[Mark, ...], negative: tuple[Mark, ...]) -> bool:
    """Test the requirements of a checking feature against a checked feature.

    Torr (2018, §3.1) has a requirement ``+X`` demand the property ``X`` of the
    checked feature and ``-X`` its absence, and an alternative ``+X|+Y`` is an
    inclusive disjunction (footnote 15). Requirements are inert on the checked
    feature and properties on the checking feature (footnote 14).

    Parameters
    ----------
    positive
        The marks of the selector or licensor.
    negative
        The marks of the category or licensee.

    Returns
    -------
    bool
        Whether every requirement of ``positive`` has an alternative that holds.
    """
    properties = {mark.text for mark in negative if mark.kind == "property"}
    for mark in positive:
        if mark.kind == "require" and not any(
            (option[1:] in properties) == (option[0] == "+") for option in mark.text.split("|")
        ):
            return False
    return True


def percolate(
    positive: tuple[Mark, ...], negative: tuple[Mark, ...], rest: tuple[Feature, ...]
) -> tuple[Feature, ...]:
    """Copy the checked marks onto the later instances of the checking variables.

    Torr (2018, §3.2) has a variable on a selector or licensor copy every
    property and requirement of the checked feature, but no variable, onto the
    other instances of that variable in the checking head's remaining features;
    multiple instances of one mark are unified (footnote 12). In Figure 4 the
    instances of the variable are replaced by the copied marks, and so a
    position that receives marks no longer bears the variable.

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
        The remaining features, each instance of a checking variable replaced
        by the properties and requirements of ``negative``.
    """
    variables = {mark for mark in positive if mark.kind == "variable"}
    if not variables:
        return rest
    copied = [mark for mark in negative if mark.kind != "variable"]
    result = []
    for feature in rest:
        if variables & set(feature.marks):
            kept = [mark for mark in feature.marks if mark not in variables]
            feature = feature.with_(marks=marks_of((*kept, *copied)))
        result.append(feature)
    return tuple(result)


def join(left: Span, right: Span) -> Span | None:
    """Concatenate two intervals, either of which may be empty.

    Parameters
    ----------
    left
        The material pronounced first.
    right
        The material pronounced second.

    Returns
    -------
    Span | None
        The interval of the concatenation, or ``None`` when two nonempty
        intervals are not adjacent.
    """
    if left == _EMPTY:
        return right
    if right == _EMPTY:
        return left
    if left.end == right.start:
        return Span(start=left.start, end=right.end)
    return None


def material(item: Item) -> Span | None:
    """Concatenate the three parts of an item's head chain.

    Parameters
    ----------
    item
        A chart item.

    Returns
    -------
    Span | None
        The interval of the item's material, empty when it has none, or
        ``None`` when its parts are not adjacent.
    """
    first = join(item.left, item.head)
    return None if first is None else join(first, item.right)


def side(order: str, kind: str, lexical: bool) -> str | None:
    """Give the side on which a selector takes its argument.

    Parameters
    ----------
    order
        The grammar's order of selection.
    kind
        The selector's kind: ``sel``, ``lsel``, or ``rsel``.
    lexical
        Whether the selector is lexical.

    Returns
    -------
    str | None
        ``left`` or ``right``, or ``None`` when the order leaves the selector
        without an argument.

    Raises
    ------
    ValueError
        If the order is unknown.
    """
    if order not in _ORDERS:
        raise ValueError(f"unknown order {order!r}")
    status = "right" if lexical else "left"
    if kind == "sel":
        return {"structural": status, "headinitial": "right", "flexible": status}.get(order)
    if kind == "lsel":
        return "left" if order in ("directional", "flexible") else None
    if order == "flexible" or (order == "directional" and lexical):
        return "right"
    return None


def _order(mover: Mover) -> tuple[str, str, str, int, int, str, str]:
    """Give the sort key of a stored chain.

    Parameters
    ----------
    mover
        A chain.

    Returns
    -------
    tuple
        Its exposed licensee, status, interval, and features.
    """
    first = mover.features[0]
    return (
        first.kind,
        first.name,
        mover.status,
        mover.start,
        mover.end,
        repr(mover.features),
        repr(mover.assumed),
    )


def stores(grammar: Grammar, movers: Iterable[Mover], merging: bool) -> list[tuple[Mover, ...]]:
    """Combine the chains of several stores.

    Parameters
    ----------
    grammar
        The grammar, for its capacity.
    movers
        The chains being combined.
    merging
        Whether the combination is made at Merge, where two identical
        hypotheses may be unified (Kobele 2008, §2), rather than at Move.

    Returns
    -------
    list of tuple of Mover
        Each admissible store, sorted: one for each way of unifying identical
        hypotheses, when no more than the capacity of its chains expose any
        one licensee.

    Raises
    ------
    ValueError
        If a chain does not begin with a licensee.
    """
    chains = list(movers)
    for chain in chains:
        if not chain.features or chain.features[0].kind not in ("lce", "post"):
            raise ValueError("a stored chain must begin with a licensee")
    choices: list[list[Mover]] = [[]]
    groups: dict[Mover, int] = {}
    for chain in chains:
        groups[chain] = groups.get(chain, 0) + 1
    for chain, count in groups.items():
        copies = range(1, count + 1) if merging and chain.status == "missing" else (count,)
        choices = [[*chosen, *([chain] * kept)] for chosen in choices for kept in copies]
    results = []
    for chosen in choices:
        exposed: dict[tuple[str, str], int] = {}
        for chain in chosen:
            key = (chain.features[0].kind, chain.features[0].name)
            exposed[key] = exposed.get(key, 0) + 1
        if grammar.capacity and any(count > grammar.capacity for count in exposed.values()):
            continue
        results.append(tuple(sorted(chosen, key=_order)))
    return results


def _derived(item: Item, left: Span, right: Span) -> tuple[Item, ...]:
    """Name the parts of a derived item's head chain.

    Parameters
    ----------
    item
        The item whose head is kept.
    left
        The new left part.
    right
        The new right part.

    Returns
    -------
    tuple of Item
        A one-element tuple holding the item with those parts, derived.
    """
    return (item.with_(left=left, right=right, lexical=False),)


def merge(grammar: Grammar, head: Item, argument: Item) -> Iterator[tuple[str, Item]]:
    """Apply Merge, head movement, or coordination to a selector and its argument.

    Parameters
    ----------
    grammar
        The grammar.
    head
        The item whose first feature selects.
    argument
        The selected item.

    Yields
    ------
    tuple of str and Item
        The rule's label and each result.
    """
    if not head.features or not argument.features:
        return
    selector = head.features[0]
    if selector.kind in _INCORPORATING:
        yield from _incorporate(grammar, head, argument)
        return
    if selector.kind in ("conjc", "conjs"):
        yield from _coordinate(grammar, head, argument)
        return
    if selector.kind not in _SELECTORS:
        return
    direction = side(grammar.order, selector.kind, head.lexical)
    first = argument.features[0]
    if direction is None or first.kind not in ("cat", "pair") or first.name != selector.name:
        return
    if not head.lexical and grammar.islands and argument.movers:
        return
    if not allows(selector.marks, first.marks):
        return
    rest = percolate(selector.marks, first.marks, head.features[1:])
    span = material(argument)
    if span is None:
        return
    remaining = argument.features[1:]
    placed = _place(head, span, direction)
    if not remaining:
        if placed is not None:
            for store in stores(grammar, (*head.movers, *argument.movers), True):
                yield ("merge", placed.with_(features=rest, movers=store))
        return
    if remaining[0].kind not in ("lce", "post"):
        return
    chain = Mover(start=span.start, end=span.end, features=remaining)
    for store in stores(grammar, (chain, *head.movers, *argument.movers), True):
        yield ("store", head.with_(lexical=False, features=rest, movers=store))
    if grammar.covert and remaining[0].kind == "lce" and placed is not None:
        fixed = Mover(start=-1, end=-1, features=remaining, status="fixed")
        for store in stores(grammar, (fixed, *head.movers, *argument.movers), True):
            yield ("fix", placed.with_(features=rest, movers=store))


def _place(head: Item, span: Span, direction: str) -> Item | None:
    """Attach material on one side of a head chain.

    Parameters
    ----------
    head
        The selecting item.
    span
        The argument's material.
    direction
        ``left`` or ``right``.

    Returns
    -------
    Item | None
        The derived item with the material added to its left or right part, or
        ``None`` when the material is not adjacent to that part.
    """
    if direction == "right":
        right = join(head.right, span)
        return None if right is None else _derived(head, head.left, right)[0]
    left = join(span, head.left)
    return None if left is None else _derived(head, left, head.right)[0]


def _incorporate(grammar: Grammar, head: Item, argument: Item) -> Iterator[tuple[str, Item]]:
    """Apply ``merge_hm1`` or ``merge_hm2`` with the moving head prefixed or suffixed.

    Parameters
    ----------
    grammar
        The grammar.
    head
        A lexical item whose first feature incorporates, on either side.
    argument
        A complement whose first feature is the selected category and whose
        other features are licensees.

    Yields
    ------
    tuple of str and Item
        The label and each result, whose head joins the two heads. A complement
        without licensees leaves its other material on the side of the
        selection. The other material of a complement with licensees enters the
        store, or stays on that side while a chain without material enters the
        store. An order without the selector's direction gives no result.
    """
    selector = head.features[0]
    first = argument.features[0]
    if not head.lexical or first.kind != "cat" or first.name != selector.name:
        return
    if not allows(selector.marks, first.marks):
        return
    form, affix = _INCORPORATING[selector.kind]
    direction = side(grammar.order, form, True)
    if direction is None:
        return
    remaining = argument.features[1:]
    if remaining and remaining[0].kind not in ("lce", "post"):
        return
    if affix == "prefix":
        joined = join(argument.head, head.head)
    else:
        joined = join(head.head, argument.head)
    rest = join(argument.left, argument.right)
    if joined is None or rest is None:
        return
    amalgam = Item(
        left=rest if direction == "left" else _EMPTY,
        head=joined,
        right=rest if direction == "right" else _EMPTY,
        lexical=False,
        features=percolate(selector.marks, first.marks, head.features[1:]),
        movers=(),
    )
    if not remaining:
        for store in stores(grammar, argument.movers, True):
            yield ("incorporate", amalgam.with_(movers=store))
        return
    chain = Mover(start=rest.start, end=rest.end, features=remaining)
    for store in stores(grammar, (chain, *argument.movers), True):
        yield ("incorporate and store", amalgam.with_(left=_EMPTY, right=_EMPTY, movers=store))
    if grammar.covert and remaining[0].kind == "lce":
        fixed = Mover(start=-1, end=-1, features=remaining, status="fixed")
        for store in stores(grammar, (fixed, *argument.movers), True):
            yield ("incorporate and fix", amalgam.with_(movers=store))


def _droppable(dropped: tuple[Mover, ...], kept: tuple[Mover, ...]) -> bool:
    """Test whether the movers of a specifier conjunct can be dropped.

    Torr and Stabler (2016, §4.1) drop a mover whose features match those of a
    mover of the governing structure, and the numbers of movers must be equal.
    Appendix A bars the operation from covertly moving elements and relaxes
    the identity of strings for a governing mover whose string is empty.

    Parameters
    ----------
    dropped
        The movers of the specifier conjunct.
    kept
        The movers that the coordinator has from its complement conjunct.

    Returns
    -------
    bool
        Whether the two stores correspond one to one, each dropped mover either
        identical to its counterpart or carrying its material while a
        counterpart with the same features moves covertly.
    """
    silent = ("fixed", "covert")
    if any(chain.status in silent for chain in dropped):
        return False
    unmatched = Counter(dropped)
    remaining = Counter(kept)
    common = unmatched & remaining
    unmatched -= common
    remaining -= common
    if any(chain.status != "pending" for chain in unmatched):
        return False
    if any(chain.status not in silent for chain in remaining):
        return False
    overt = Counter(chain.features for chain in unmatched.elements())
    covert = Counter(chain.features for chain in remaining.elements())
    return overt == covert


def _coordinate(grammar: Grammar, head: Item, argument: Item) -> Iterator[tuple[str, Item]]:
    """Take a conjunct with no licensees, dropping the movers of the second.

    Parameters
    ----------
    grammar
        The grammar.
    head
        The coordinator, lexical for its first conjunct and derived for its
        second.
    argument
        The conjunct.

    Yields
    ------
    tuple of str and Item
        The label and the result.
    """
    selector = head.features[0]
    if argument.features != (Feature(kind="cat", name=selector.name),):
        return
    span = material(argument)
    if span is None:
        return
    if selector.kind == "conjc" and head.lexical:
        placed = _place(head, span, "right")
        if placed is not None:
            for store in stores(grammar, argument.movers, True):
                yield ("conjoin", placed.with_(features=head.features[1:], movers=store))
    elif selector.kind == "conjs" and not head.lexical and _droppable(argument.movers, head.movers):
        placed = _place(head, span, "left")
        if placed is not None:
            yield ("conjoin", placed.with_(features=head.features[1:]))


def assume(item: Item) -> Iterator[tuple[str, Item]]:
    """Assume the missing argument that a lexical gap selector selects.

    Parameters
    ----------
    item
        A lexical item whose first feature is a gap.

    Yields
    ------
    tuple of str and Item
        The label and the derived item whose store holds the hypothesis.
    """
    if not item.lexical or not item.features or item.features[0].kind != "gap":
        return
    gap = item.features[0]
    licensees = tuple(Feature(kind="lce", name=name) for name in gap.assumed)
    hypothesis = Mover(
        start=-1,
        end=-1,
        features=licensees,
        status="missing",
        assumed=(Feature(kind="cat", name=gap.name), *licensees),
    )
    yield ("assume", item.with_(lexical=False, features=item.features[1:], movers=(hypothesis,)))


def move(grammar: Grammar, item: Item) -> Iterator[tuple[str, Item]]:
    """Apply Move, covert Move, rightward Move, or the optional licensor.

    Parameters
    ----------
    grammar
        The grammar.
    item
        A derived item.

    Yields
    ------
    tuple of str and Item
        The label, naming the attracted chain, and each result.
    """
    if item.lexical or not item.features:
        return
    licensor = item.features[0]
    if licensor.kind == "cat" and grammar.rightward:
        yield from _rightward(item)
        return
    if licensor.kind not in ("lic", "weak", "cycle"):
        return
    matches = [
        index
        for index, chain in enumerate(item.movers)
        if chain.features[0].kind == "lce" and chain.features[0].name == licensor.name
    ]
    if licensor.kind == "cycle":
        if not matches:
            yield ("vacate", item.with_(features=item.features[1:]))
        for index in matches:
            yield (f"raise {index}", item.with_(features=item.features[1:]))
        return
    if not grammar.capacity and len(matches) != 1:
        return
    for index in matches:
        chain = item.movers[index]
        others = item.movers[:index] + item.movers[index + 1 :]
        if not allows(licensor.marks, chain.features[0].marks):
            continue
        rest = percolate(licensor.marks, chain.features[0].marks, item.features[1:])
        label = f"move {index}"
        for result in _attract(grammar, item, licensor.kind, chain, others):
            yield (label, result.with_(features=rest))


def _attract(
    grammar: Grammar, item: Item, kind: str, chain: Mover, others: tuple[Mover, ...]
) -> Iterator[Item]:
    """Check one chain's first licensee against an overt or weak licensor.

    Parameters
    ----------
    grammar
        The grammar.
    item
        The attracting item.
    kind
        ``lic`` or ``weak``.
    chain
        The attracted chain.
    others
        The rest of the store.

    Yields
    ------
    Item
        Each result, with the attracting item's features unchanged.
    """
    remaining = chain.features[1:]
    span = Span(start=chain.start, end=chain.end)
    if remaining and remaining[0].kind not in ("lce", "post"):
        return
    if kind == "weak":
        if chain.status not in ("fixed", "covert"):
            return
        if not remaining:
            yield item.with_(movers=others)
            return
        again = chain.with_(features=remaining, status="covert")
        for store in stores(grammar, (again, *others), False):
            yield item.with_(movers=store)
        return
    if chain.status == "fixed":
        return
    if chain.status == "pending":
        landed = join(span, item.left)
        if not remaining:
            if landed is not None:
                yield item.with_(left=landed, movers=others)
            return
        for store in stores(grammar, (chain.with_(features=remaining), *others), False):
            yield item.with_(movers=store)
        if grammar.covert and landed is not None and remaining[0].kind == "lce":
            fixed = Mover(start=-1, end=-1, features=remaining, status="fixed")
            for store in stores(grammar, (fixed, *others), False):
                yield item.with_(left=landed, movers=store)
        return
    if not remaining:
        if chain.status == "covert":
            yield item.with_(movers=others)
        return
    for store in stores(grammar, (chain.with_(features=remaining), *others), False):
        yield item.with_(movers=store)


def _rightward(item: Item) -> Iterator[tuple[str, Item]]:
    """Land a pending chain whose last licensee targets the item's category.

    Parameters
    ----------
    item
        A derived item whose first feature is a category.

    Yields
    ------
    tuple of str and Item
        The label and the item with the chain's material added on its right.
    """
    target = (Feature(kind="post", name=item.features[0].name),)
    for index, chain in enumerate(item.movers):
        if chain.status != "pending" or chain.features != target:
            continue
        right = join(item.right, Span(start=chain.start, end=chain.end))
        if right is not None:
            others = item.movers[:index] + item.movers[index + 1 :]
            yield (f"right {index}", item.with_(right=right, movers=others))


def discharge(item: Item, filler: Item) -> Iterator[tuple[str, Item]]:
    """Fill a hypothesis that checks its last licensee with an overt expression.

    Parameters
    ----------
    item
        A derived item whose first feature is an overt licensor.
    filler
        An expression with an empty store and the hypothesis's full type.

    Yields
    ------
    tuple of str and Item
        The label and the item with the filler landed on its left.
    """
    if item.lexical or not item.features or item.features[0].kind != "lic" or filler.movers:
        return
    licensor = item.features[0]
    span = material(filler)
    if span is None:
        return
    for index, chain in enumerate(item.movers):
        if chain.status != "missing" or chain.features != (Feature(kind="lce", name=licensor.name),):
            continue
        if filler.features != chain.assumed:
            continue
        landed = join(span, item.left)
        if landed is not None:
            others = item.movers[:index] + item.movers[index + 1 :]
            rest = percolate(licensor.marks, chain.features[0].marks, item.features[1:])
            yield (f"discharge {index}", item.with_(left=landed, features=rest, movers=others))


def attach(grammar: Grammar, adjunct: Item, host: Item) -> Iterator[tuple[str, Item]]:
    """Attach an adjunct with an empty store to a host that keeps its features.

    Parameters
    ----------
    grammar
        The grammar.
    adjunct
        The item whose first feature is ``adjl`` or ``adjr``.
    host
        The item whose first feature is the adjunct's category.

    Yields
    ------
    tuple of str and Item
        The label and the result.
    """
    if not adjunct.features or adjunct.features[0].kind not in ("adjl", "adjr") or adjunct.movers:
        return
    if not host.features or host.features[0] != Feature(kind="cat", name=adjunct.features[0].name):
        return
    span = material(adjunct)
    if span is None:
        return
    remaining = adjunct.features[1:]
    if not remaining:
        placed = _place(host, span, "left" if adjunct.features[0].kind == "adjl" else "right")
        if placed is not None:
            yield ("adjoin", placed)
    elif remaining[0].kind == "lce":
        chain = Mover(start=span.start, end=span.end, features=remaining)
        for store in stores(grammar, (chain, *host.movers), True):
            yield ("adjoin", host.with_(lexical=False, movers=store))


def adjoin(grammar: Grammar, adjunct: Item, host: Item) -> Iterator[tuple[str, Item]]:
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
    tuple of str and Item
        The label and the result, whose features are the modifier's selectors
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
    modifier, modified = material(adjunct), material(host)
    if modifier is None or modified is None:
        return
    features = (*alpha, Feature(kind="pair", name=y, level=level))
    chains: tuple[Mover, ...] = ()
    if not gamma and not beta:
        span = join(modifier, modified) if ordered else join(modified, modifier)
        if span is None:
            return
    elif not gamma:
        span = modifier
        chains = (Mover(start=modified.start, end=modified.end, features=beta),)
    elif not beta:
        span = modified
        chains = (Mover(start=modifier.start, end=modifier.end, features=gamma),)
    else:
        span = _EMPTY
        chains = (
            Mover(start=modifier.start, end=modifier.end, features=gamma),
            Mover(start=modified.start, end=modified.end, features=beta),
        )
    for store in stores(grammar, (*chains, *adjunct.movers, *host.movers), True):
        yield (
            "fowlie",
            Item(left=_EMPTY, head=span, right=_EMPTY, lexical=False, features=features, movers=store),
        )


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
        Whether the item's material spans the sentence, its store is empty, and
        its only feature is the goal category, a category pair ``[c, x]``
        counting when ``x >= c``.
    """
    if item.movers or len(item.features) != 1 or material(item) != Span(start=0, end=length):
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


def _steps(grammar: Grammar, current: Item, other: Item) -> Iterator[tuple[str, Item]]:
    """Apply every binary rule to an ordered pair of items.

    Parameters
    ----------
    grammar
        The grammar.
    current
        The first premise.
    other
        The second premise.

    Yields
    ------
    tuple of str and Item
        Each rule's label and result.
    """
    yield from merge(grammar, current, other)
    yield from adjoin(grammar, current, other)
    yield from attach(grammar, current, other)
    yield from discharge(current, other)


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
        If a lexical feature uses an unknown kind or a word has no entry.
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
                    left=_EMPTY,
                    head=Span(start=position, end=position + 1),
                    right=_EMPTY,
                    lexical=True,
                    features=entry.features,
                    movers=(),
                )
                leaves[leaf] = leaves.get(leaf, 0) + 1
    edges: dict[Item, set[tuple[str, tuple[Item, ...]]]] = {}
    chart: list[Item] = list(leaves)
    seen = set(chart)
    frontier = list(chart)
    while frontier:
        current = frontier.pop()
        found: list[tuple[str, Item, tuple[Item, ...]]] = []
        for label, result in (*move(grammar, current), *assume(current)):
            found.append((label, result, (current,)))
        for other in list(chart):
            for first, second in ((current, other), (other, current)):
                for label, result in _steps(grammar, first, second):
                    found.append((label, result, (first, second)))
        for label, result, premises in found:
            edges.setdefault(result, set()).add((label, premises))
            if result not in seen:
                seen.add(result)
                chart.append(result)
                frontier.append(result)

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
        for _, premises in edges.get(item, ()):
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
    order: str = "structural",
    islands: bool = False,
    capacity: int = 1,
    covert: bool = False,
    rightward: bool = False,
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
    order
        The order of selection.
    islands
        Whether arguments of derived selectors must have empty stores.
    capacity
        The movers allowed per exposed licensee, or zero for uniqueness at Move.
    covert
        Whether weak licensors are in use.
    rightward
        Whether rightward licensees can land.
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
        lexicon=tuple(Entry(word=word, features=parse_features(text)) for word, text in entries.items()),
        goal=goal,
        order=order,
        islands=islands,
        capacity=capacity,
        covert=covert,
        rightward=rightward,
        above=tuple(Relation(first=w, second=z) for w, z in above),
        apart=tuple(Relation(first=w, second=z) for w, z in apart),
        adjoins=tuple(Relation(first=w, second=y) for w, y in adjoins),
    )



def subsets(pool: tuple[str, ...], size: int) -> list[tuple[str, ...]]:
    """List the subsets of a pool of written feature sequences.

    Parameters
    ----------
    pool
        The written sequences.
    size
        The size of each subset.

    Returns
    -------
    list of tuple of str
        The subsets, in the order of ``itertools.combinations``.
    """
    return list(combinations(pool, size))

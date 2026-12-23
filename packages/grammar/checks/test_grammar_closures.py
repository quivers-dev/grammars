"""Compare the closures of the feature logic with independent Python computations.

The subtype order, the congruence a description forces, the nodes reachable from
the roots of a graph, and the endpoints of a regular path expression are each
least fixed points. The package states them as Boolean deductions; this check
computes each fixed point directly in Python on seeded random inputs (cyclic
hierarchies and graphs included) and asks the QVR operations for the same
answers, pair by pair.
"""

from __future__ import annotations

import random
from collections.abc import Iterator
from itertools import product
from pathlib import Path

from quivers.testing.runner import run_paths

from ._grammar_roots import module_roots

_ROOTS = module_roots("grammar")

_NAMES = ("a", "b", "c", "d", "e")
_ATTRIBUTES = ("p", "q")

# A path expression is "eps", an attribute (one step), a starred body, or a
# pair tagged "either" or "then".
type PathTerm = str | tuple[str, PathTerm] | tuple[str, PathTerm, PathTerm]
type Edge = tuple[str, str]
type Arc = tuple[int, str, int]


def _closure(edges: list[Edge]) -> set[Edge]:
    """Return the transitive closure of the declared pairs, by saturation.

    Parameters
    ----------
    edges
        The declared pairs ``(below, above)`` of a hierarchy.

    Returns
    -------
    set[Edge]
        Every pair joined by a nonempty chain of declared pairs.
    """
    above = set(edges)
    while True:
        new = {(a, d) for (a, b) in above for (c, d) in edges if b == c} - above
        if not new:
            return above
        above |= new


def _subtype(edges: list[Edge], x: str, y: str) -> bool:
    """Decide the reflexive-transitive closure on names.

    Parameters
    ----------
    edges
        The declared pairs of the hierarchy.
    x
        The candidate subtype.
    y
        The candidate supertype.

    Returns
    -------
    bool
        Whether ``x`` equals ``y`` or lies below it in the closure.
    """
    return x == y or (x, y) in _closure(edges)


def _valid(edges: list[Edge]) -> bool:
    """Decide whether no name lies strictly above itself.

    Parameters
    ----------
    edges
        The declared pairs of the hierarchy.

    Returns
    -------
    bool
        Whether the transitive closure has no pair of a name with itself.
    """
    return all(a != b for (a, b) in _closure(edges))


def _bound(edges: list[Edge], down: bool, required: list[str]) -> str | None:
    """Return the unique greatest lower (or least upper) bound among all kinds.

    The universe is every name together with the top sort, written ``"*"``,
    which is above every sort.

    Parameters
    ----------
    edges
        The declared pairs of a valid hierarchy.
    down
        Whether to seek the greatest lower bound (else the least upper bound).
    required
        The names that the bound must bound.

    Returns
    -------
    str | None
        The bound, or None when the bounds have no unique best member.
    """

    def le(x: str, y: str) -> bool:
        if y == "*":
            return True
        if x == "*":
            return False
        return _subtype(edges, x, y)

    universe = [*_NAMES, "*"]
    if down:
        bounds = [m for m in universe if all(le(m, r) for r in required)]
        best = [m for m in bounds if all(le(o, m) for o in bounds)]
    else:
        bounds = [m for m in universe if all(le(r, m) for r in required)]
        best = [m for m in bounds if all(le(m, o) for o in bounds)]
    return best[0] if len(best) == 1 else None


def _hierarchy(edges: list[Edge]) -> str:
    """Render a hierarchy as a QVR term of ``grammar.sorts``.

    Parameters
    ----------
    edges
        The declared pairs, in order.

    Returns
    -------
    str
        The nested ``S.Below`` term ending in ``S.Flat``.
    """
    text = "S.Flat"
    for a, b in reversed(edges):
        text = f'S.Below("{a}", "{b}", {text})'
    return text


def _sort(name: str) -> str:
    """Render a sort name as a QVR term.

    Parameters
    ----------
    name
        A name of ``_NAMES``, or ``"*"`` for the top sort.

    Returns
    -------
    str
        ``S.AnySort`` for the top sort, otherwise ``S.Kind`` of the name.
    """
    return "S.AnySort" if name == "*" else f'S.Kind("{name}")'


def _option_sort(name: str | None) -> str:
    """Render an optional sort as a QVR option term.

    Parameters
    ----------
    name
        A sort name, or None.

    Returns
    -------
    str
        ``D.None``, or ``D.Some`` of the rendered sort.
    """
    return "D.None" if name is None else f"D.Some({_sort(name)})"


def _hierarchies(rng: random.Random) -> Iterator[list[Edge]]:
    """Yield seeded random hierarchies, cyclic ones included, and two fixed ones.

    Parameters
    ----------
    rng
        The seeded generator.

    Returns
    -------
    Iterator[list[Edge]]
        Twelve random hierarchies, a diamond-shaped one with two incomparable
        lower bounds, and a chain of length four.
    """
    for size in (0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 8):
        yield [(rng.choice(_NAMES), rng.choice(_NAMES)) for _ in range(size)]
    yield [("c", "a"), ("c", "b"), ("d", "a"), ("d", "b")]
    yield [("a", "b"), ("b", "c"), ("c", "d"), ("d", "e")]


def _subtype_lines(rng: random.Random) -> list[str]:
    """Build the test of ``S.valid`` and ``S.subtype`` against the closure.

    Parameters
    ----------
    rng
        The seeded generator.

    Returns
    -------
    list[str]
        The lines of one QVR test, one expectation per hierarchy and pair.
    """
    lines = ['test "the subtype order and its strictness agree with a direct closure" =']
    for edges in _hierarchies(rng):
        h = _hierarchy(edges)
        lines.append(f"    expect S.valid({h}) == {str(_valid(edges)).lower()}")
        for x, y in product(_NAMES, repeat=2):
            verdict = str(_subtype(edges, x, y)).lower()
            lines.append(f"    expect S.subtype({h}, {_sort(x)}, {_sort(y)}) == {verdict}")
    return lines


def _bound_lines(rng: random.Random) -> list[str]:
    """Build the test of ``S.meet`` and ``S.join`` against a search over all sorts.

    Parameters
    ----------
    rng
        The seeded generator.

    Returns
    -------
    list[str]
        The lines of one QVR test, over the valid hierarchies only.
    """
    lines = ['test "meets and joins agree with a search over every sort" =']
    for edges in _hierarchies(rng):
        if not _valid(edges):
            continue
        h = _hierarchy(edges)
        for x, y in product(_NAMES, repeat=2):
            if x >= y:
                continue
            meet = _option_sort(_bound(edges, True, [x, y]))
            join = _option_sort(_bound(edges, False, [x, y]))
            lines.append(f"    expect S.meet({h}, {_sort(x)}, {_sort(y)}) == {meet}")
            lines.append(f"    expect S.join({h}, {_sort(x)}, {_sort(y)}) == {join}")
    return lines


def _facts(arcs: list[Arc], same: list[tuple[int, int]]) -> str:
    """Render arcs and identifications as a QVR list of graph facts.

    Parameters
    ----------
    arcs
        The labelled arcs ``(source, attribute, target)``.
    same
        The pairs of nodes that a description identifies.

    Returns
    -------
    str
        A ``D.Cons`` list of ``G.Arc`` facts followed by ``G.Same`` facts.
    """
    items = [f'G.Arc({i}, "{k}", {j})' for (i, k, j) in arcs]
    items += [f"G.Same({i}, {j})" for (i, j) in same]
    text = "D.Nil"
    for item in reversed(items):
        text = f"D.Cons({item}, {text})"
    return text


def _ints(xs: list[int]) -> str:
    """Render integers as a QVR list.

    Parameters
    ----------
    xs
        The integers, in order.

    Returns
    -------
    str
        The ``D.Cons`` list ending in ``D.Nil``.
    """
    text = "D.Nil"
    for x in reversed(xs):
        text = f"D.Cons({x}, {text})"
    return text


def _congruence(nodes: int, arcs: list[Arc], same: list[tuple[int, int]]) -> list[int]:
    """Return the least member of each node's class under the forced congruence.

    The congruence is the least equivalence containing ``same`` that, whenever
    two equivalent nodes have arcs with one attribute, makes the targets
    equivalent; union-find computes it to a fixed point.

    Parameters
    ----------
    nodes
        The number of nodes, numbered from zero.
    arcs
        The labelled arcs of the graph.
    same
        The identified pairs.

    Returns
    -------
    list[int]
        For each node, the least node of its class.
    """
    parent = list(range(nodes))

    def find(i: int) -> int:
        while parent[i] != i:
            i = parent[i]
        return i

    def union(i: int, j: int) -> bool:
        a, b = find(i), find(j)
        if a == b:
            return False
        parent[max(a, b)] = min(a, b)
        return True

    for i, j in same:
        union(i, j)
    changed = True
    while changed:
        changed = False
        for (i, k, j), (i2, k2, j2) in product(arcs, repeat=2):
            if k == k2 and find(i) == find(i2):
                changed = union(j, j2) or changed
    return [find(i) for i in range(nodes)]


def _congruence_lines(rng: random.Random) -> list[str]:
    """Build the test of ``C.quotient`` against union-find.

    Parameters
    ----------
    rng
        The seeded generator.

    Returns
    -------
    list[str]
        The lines of one QVR test, one expectation per random graph.
    """
    lines = [
        'test "the congruence a description forces agrees with union-find" =',
    ]
    nodes = 6
    for size in (0, 2, 3, 4, 5, 6, 7, 8, 9, 10):
        arcs = [
            (rng.randrange(nodes), rng.choice(_ATTRIBUTES), rng.randrange(nodes))
            for _ in range(size)
        ]
        same = [(rng.randrange(nodes), rng.randrange(nodes)) for _ in range(size % 3)]
        representative = _congruence(nodes, arcs, same)
        roots = list(range(nodes))
        renamed_arcs = [(representative[i], k, representative[j]) for (i, k, j) in arcs]
        renamed_same = [(representative[i], representative[j]) for (i, j) in same]
        call = f"C.quotient({_ints(roots)}, {_facts(arcs, same)})"
        expected = f"G.Roots({_ints(representative)}, {_facts(renamed_arcs, renamed_same)})"
        lines.append(f"    expect {call} == {expected}")
    return lines


def _reachable(
    roots: list[int], arcs: list[Arc], symbols: set[int], acyclic: bool
) -> list[int] | None:
    """Return the sorted reachable nodes, or None when the policy rejects the graph.

    A graph is rejected when a reachable node typed by a symbol has an arc, or,
    under the acyclic policy, when a reachable node lies on a cycle.

    Parameters
    ----------
    roots
        The nodes the search starts from.
    arcs
        The labelled arcs of the graph.
    symbols
        The nodes typed by a symbol.
    acyclic
        Whether the policy rejects cycles.

    Returns
    -------
    list[int] | None
        The reachable nodes in increasing order, or None on rejection.
    """
    reached = set(roots)
    frontier = list(roots)
    while frontier:
        i = frontier.pop()
        for a, _, b in arcs:
            if a == i and b not in reached:
                reached.add(b)
                frontier.append(b)
    if any(i in symbols and any(a == i for a, _, _ in arcs) for i in reached):
        return None
    if acyclic:
        for start in reached:
            seen: set[int] = set()
            stack = [b for a, _, b in arcs if a == start]
            while stack:
                j = stack.pop()
                if j == start:
                    return None
                if j not in seen:
                    seen.add(j)
                    stack.extend(b for a, _, b in arcs if a == j)
    return sorted(reached)


def _reach_lines(rng: random.Random) -> list[str]:
    """Build the test of ``C.reachable`` under both policies against a direct search.

    Three fixed graphs come first: a reachable cycle of length two, a reachable
    cycle of length three, and a cycle that the root does not reach. The
    random graphs follow.

    Parameters
    ----------
    rng
        The seeded generator.

    Returns
    -------
    list[str]
        The helper ``agrees`` and the lines of one QVR test.
    """
    lines = [
        "define agrees(found : D.Option[D.Set[Int]], expected : D.Option[D.List[Int]]) : Bool !{} =",
        "    case (found, expected)",
        "        (D.None, D.None) =>",
        "            return true",
        "        (D.Some(s), D.Some(xs)) =>",
        "            let t <- D.set_from_list[Int](D.ord_int, xs)",
        "            let one <- D.set_subset[Int](D.ord_int, s, t)",
        "            let two <- D.set_subset[Int](D.ord_int, t, s)",
        "            return one && two",
        "        _ =>",
        "            return false",
        "",
        'test "reachability and the policies on cycles agree with a direct search" =',
    ]
    nodes = 6
    label = _ATTRIBUTES[0]
    fixed: list[tuple[list[int], list[Arc]]] = [
        ([0], [(0, label, 1), (1, label, 2), (2, label, 1)]),
        ([0], [(0, label, 1), (1, label, 2), (2, label, 3), (3, label, 1)]),
        ([0], [(0, label, 1), (2, label, 3), (3, label, 2)]),
    ]
    cases: list[tuple[list[int], list[Arc], set[int]]] = [
        (roots, arcs, set()) for roots, arcs in fixed
    ]
    for case in range(24):
        size = case % 8
        arcs = [
            (rng.randrange(nodes), rng.choice(_ATTRIBUTES), rng.randrange(nodes))
            for _ in range(size)
        ]
        symbols = {i for i in range(nodes) if rng.random() < 0.15}
        roots = sorted({rng.randrange(nodes) for _ in range(1 + case % 2)})
        cases.append((roots, arcs, symbols))
    for roots, arcs, symbols in cases:
        typed = [f'G.Typed({i}, S.Symbol("x"))' for i in sorted(symbols)]
        facts = _facts(arcs, [])
        for item in reversed(typed):
            facts = f"D.Cons({item}, {facts})"
        graph = f"G.Roots({_ints(roots)}, {facts})"
        for policy, acyclic in (("G.Acyclic", True), ("G.Rational", False)):
            found = _reachable(roots, arcs, symbols, acyclic)
            expected = "D.None" if found is None else f"D.Some({_ints(found)})"
            call = f"C.reachable({graph}, {policy}, {_ints(roots)})"
            lines.append(f"    expect agrees({call}, {expected})")
    return lines


def _ends(arcs: dict[tuple[int, str], int], path: PathTerm, sources: set[int]) -> set[int]:
    """Evaluate a path expression on a set of nodes by recursion and saturation.

    Parameters
    ----------
    arcs
        The functional graph, from a node and an attribute to the target.
    path
        The path expression.
    sources
        The nodes the expression starts from.

    Returns
    -------
    set[int]
        The nodes that the expression reaches from some source.
    """
    match path:
        case "eps":
            return set(sources)
        case str(attribute):
            return {arcs[(i, attribute)] for i in sources if (i, attribute) in arcs}
        case (_, body):
            seen = set(sources)
            while True:
                more = _ends(arcs, body, seen) - seen
                if not more:
                    return seen
                seen |= more
        case ("either", left, right):
            return _ends(arcs, left, sources) | _ends(arcs, right, sources)
        case (_, left, right):
            return _ends(arcs, right, _ends(arcs, left, sources))


def _path(rng: random.Random, depth: int) -> PathTerm:
    """Draw a random path expression.

    Parameters
    ----------
    rng
        The seeded generator.
    depth
        The greatest nesting depth.

    Returns
    -------
    PathTerm
        A path expression no deeper than ``depth``.
    """
    if depth == 0 or rng.random() < 0.3:
        return rng.choice(("eps", *_ATTRIBUTES, *_ATTRIBUTES))
    shape = rng.choice(("star", "either", "then", "then"))
    if shape == "star":
        return ("star", _path(rng, depth - 1))
    return (shape, _path(rng, depth - 1), _path(rng, depth - 1))


def _render_path(path: PathTerm) -> str:
    """Render a path expression as a QVR term of ``grammar.paths``.

    Parameters
    ----------
    path
        The path expression.

    Returns
    -------
    str
        The term built from ``P.Epsilon``, ``P.Step``, ``P.Star``,
        ``P.Either`` and ``P.Then``.
    """
    match path:
        case "eps":
            return "P.Epsilon"
        case str(attribute):
            return f'P.Step("{attribute}")'
        case (_, body):
            return f"P.Star({_render_path(body)})"
        case (shape, left, right):
            head = {"either": "P.Either", "then": "P.Then"}[shape]
            return f"{head}({_render_path(left)}, {_render_path(right)})"


def _path_lines(rng: random.Random) -> list[str]:
    """Build the test of ``P.endpoints`` against a direct evaluation.

    Parameters
    ----------
    rng
        The seeded generator.

    Returns
    -------
    list[str]
        The helper ``endpoints_are`` and the lines of one QVR test.
    """
    lines = [
        "define endpoints_are(found : D.Set[Int], expected : D.List[Int]) : Bool !{} =",
        "    let t <- D.set_from_list[Int](D.ord_int, expected)",
        "    let one <- D.set_subset[Int](D.ord_int, found, t)",
        "    let two <- D.set_subset[Int](D.ord_int, t, found)",
        "    return one && two",
        "",
        'test "path expressions agree with a direct evaluation on cyclic graphs" =',
    ]
    nodes = 5
    fixed: list[PathTerm] = [
        ("then", ("star", "p"), "q"),
        ("star", ("then", "p", "p")),
        ("star", ("either", "eps", "p")),
        ("then", ("star", ("either", "p", "q")), "q"),
    ]
    for _ in range(14):
        table: dict[tuple[int, str], int] = {}
        for i, k in product(range(nodes), _ATTRIBUTES):
            if rng.random() < 0.5:
                table[(i, k)] = rng.randrange(nodes)
        arcs = [(i, k, j) for (i, k), j in sorted(table.items())]
        graph = f"G.Roots(D.Cons(0, D.Nil), {_facts(arcs, [])})"
        for path in [*fixed, _path(rng, 3), _path(rng, 3)]:
            expected = sorted(_ends(table, path, {0}))
            call = f"P.endpoints({graph}, 0, {_render_path(path)})"
            lines.append(f"    expect endpoints_are({call}, {_ints(expected)})")
    return lines


def test_grammar_closures_agree_with_direct_fixed_points(tmp_path: Path) -> None:
    """Check every case of the four closures against its Python fixed point.

    Parameters
    ----------
    tmp_path
        A directory for the generated page.

    Raises
    ------
    AssertionError
        When the page fails to load, an expectation fails, or a test is missing.
    """
    rng = random.Random(1992)
    blocks = [
        _subtype_lines(rng),
        _bound_lines(rng),
        _congruence_lines(rng),
        _reach_lines(rng),
        _path_lines(rng),
    ]
    target = tmp_path / "closures.qvr.md"
    header = [
        "```qvr",
        "import std.data as D",
        "import grammar.sorts as S",
        "import grammar.structures as G",
        "import grammar.structures.closure as C",
        "import grammar.paths as P",
        "",
    ]
    body = [line for block in blocks for line in [*block, ""]]
    target.write_text("\n".join([*header, *body, "```", ""]), encoding="utf-8")
    report = run_paths([target], roots=(*_ROOTS, tmp_path))
    assert report.ok, report.modules[0].to_data()
    assert report.counts()["passed"] == 5

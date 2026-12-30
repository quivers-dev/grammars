"""Compare the proof search of tlg with an independent cut-free recognizer.

The recognizer below decides derivability in NL, NLP, L and LP for sequents
built from atoms by the two divisions and the product. It follows the cut-free
Gentzen presentations of Lambek (1958, 1961) with atomic axioms, and it shares
no code with the package: it reads no rule, structure or calculus of tlg.
"""

from __future__ import annotations

import random
from functools import cache
from itertools import combinations
from pathlib import Path
from typing import Literal

from quivers.testing.runner import run_paths

from ._grammar_roots import module_roots

_ROOTS = module_roots("tlg")

type Formula = str | tuple[Literal["/", "\\", "*"], Formula, Formula]
type Tree = tuple[Literal["leaf"], Formula] | tuple[Literal["node"], Tree, Tree]

_CALCULI: dict[str, tuple[bool, bool]] = {
    "NL": (False, False),
    "NLP": (False, True),
    "L": (True, False),
    "LP": (True, True),
}

_ATOMS = ("a", "b")


def _leaf(f: Formula) -> Tree:
    """Make a one-hypothesis tree.

    Parameters
    ----------
    f : Formula
        The hypothesis.

    Returns
    -------
    Tree
        The leaf holding `f`.
    """
    return ("leaf", f)


def _node(left: Tree, right: Tree) -> Tree:
    """Combine two trees with the plain binary mode.

    Parameters
    ----------
    left : Tree
        The left daughter.
    right : Tree
        The right daughter.

    Returns
    -------
    Tree
        The fork of the two daughters.
    """
    return ("node", left, right)


def _f(op: Literal["/", "\\", "*"], x: Formula, y: Formula) -> Formula:
    """Make a binary formula.

    Parameters
    ----------
    op : Literal["/", "\\", "*"]
        `/` and `\\` for the divisions, with the result first, and `*` for the product.
    x : Formula
        The result of a division, or the left factor of a product.
    y : Formula
        The argument of a division, or the right factor of a product.

    Returns
    -------
    Formula
        The formula `(op, x, y)`.
    """
    return (op, x, y)


def _complexity(f: Formula) -> int:
    """Count the connectives of a formula.

    Parameters
    ----------
    f : Formula
        An atom or a binary formula.

    Returns
    -------
    int
        The number of connectives in `f`.
    """
    if isinstance(f, str):
        return 0
    return 1 + _complexity(f[1]) + _complexity(f[2])


def _leaves(t: Tree) -> tuple[Formula, ...]:
    """Read the hypotheses of a tree from left to right.

    Parameters
    ----------
    t : Tree
        A binary antecedent tree.

    Returns
    -------
    tuple[Formula, ...]
        The formulas at the leaves of `t`, in order.
    """
    if t[0] == "leaf":
        return (t[1],)
    return _leaves(t[1]) + _leaves(t[2])


def _sorted(xs: tuple[Formula, ...]) -> tuple[Formula, ...]:
    """Put a multiset of formulas in a canonical order.

    Parameters
    ----------
    xs : tuple[Formula, ...]
        The formulas of a multiset.

    Returns
    -------
    tuple[Formula, ...]
        The same formulas ordered by their printed form.
    """
    return tuple(sorted(xs, key=repr))


def _canonical(t: Tree) -> Tree:
    """Put a tree in a canonical form modulo the exchange of siblings.

    Parameters
    ----------
    t : Tree
        A binary antecedent tree.

    Returns
    -------
    Tree
        The tree whose siblings at each node are ordered by their printed form.
    """
    if t[0] == "leaf":
        return t
    left = _canonical(t[1])
    right = _canonical(t[2])
    if repr(right) < repr(left):
        left, right = right, left
    return _node(left, right)


def _as_given(xs: tuple[Formula, ...]) -> tuple[Formula, ...]:
    """Return a sequence of formulas unchanged.

    Parameters
    ----------
    xs : tuple[Formula, ...]
        The formulas of a sequence.

    Returns
    -------
    tuple[Formula, ...]
        `xs` itself, since order matters in L.
    """
    return xs


def _tree_as_given(t: Tree) -> Tree:
    """Return a tree unchanged.

    Parameters
    ----------
    t : Tree
        A binary antecedent tree.

    Returns
    -------
    Tree
        `t` itself, since order matters in NL.
    """
    return t


@cache
def _sequence(gamma: tuple[Formula, ...], goal: Formula, exchange: bool) -> bool:
    """Decide a sequent of the associative calculus L, or LP with exchange.

    Parameters
    ----------
    gamma : tuple[Formula, ...]
        The nonempty antecedent; a multiset in canonical order when `exchange`.
    goal : Formula
        The succedent.
    exchange : bool
        Whether the antecedent is a multiset (LP) rather than a sequence (L).

    Returns
    -------
    bool
        Whether the sequent has a cut-free derivation with atomic axioms.
    """
    norm = _sorted if exchange else _as_given
    if len(gamma) == 1 and gamma[0] == goal and isinstance(goal, str):
        return True
    if not isinstance(goal, str):
        op, x, y = goal
        if op == "/" and _sequence(norm(gamma + (y,)), x, exchange):
            return True
        if op == "\\" and _sequence(norm((y,) + gamma), x, exchange):
            return True
        if op == "*":
            for left, right in _splits(gamma, exchange):
                if _sequence(left, x, exchange) and _sequence(right, y, exchange):
                    return True
    for i, f in enumerate(gamma):
        if isinstance(f, str):
            continue
        op, x, y = f
        if op == "*":
            opened = norm(gamma[:i] + (x, y) + gamma[i + 1 :])
            if _sequence(opened, goal, exchange):
                return True
            continue
        for theta, context in _arguments(gamma, i, op, exchange):
            if _sequence(theta, y, exchange) and _sequence(norm(context), goal, exchange):
                return True
    return False


def _splits(
    gamma: tuple[Formula, ...], exchange: bool
) -> list[tuple[tuple[Formula, ...], tuple[Formula, ...]]]:
    """List the ways to divide an antecedent into two nonempty parts.

    Parameters
    ----------
    gamma : tuple[Formula, ...]
        The antecedent.
    exchange : bool
        Whether any sub-multiset may form a part, rather than a prefix.

    Returns
    -------
    list[tuple[tuple[Formula, ...], tuple[Formula, ...]]]
        The pairs of parts, each in canonical order when `exchange`.
    """
    n = len(gamma)
    if not exchange:
        return [(gamma[:k], gamma[k:]) for k in range(1, n)]
    out = []
    for k in range(1, n):
        for chosen in combinations(range(n), k):
            left = _sorted(tuple(gamma[j] for j in chosen))
            right = _sorted(tuple(gamma[j] for j in range(n) if j not in chosen))
            out.append((left, right))
    return out


def _arguments(
    gamma: tuple[Formula, ...], i: int, op: str, exchange: bool
) -> list[tuple[tuple[Formula, ...], tuple[Formula, ...]]]:
    """List the arguments a division at position i may take, with the rest.

    Parameters
    ----------
    gamma : tuple[Formula, ...]
        The antecedent.
    i : int
        The position of the division.
    op : str
        `/` for a division that takes its argument on the right, `\\` for one
        that takes it on the left.
    exchange : bool
        Whether the argument may be any nonempty sub-multiset of the rest.

    Returns
    -------
    list[tuple[tuple[Formula, ...], tuple[Formula, ...]]]
        Pairs of an argument and the antecedent with the division and its
        argument replaced by the result.
    """
    f = gamma[i]
    assert not isinstance(f, str)
    result = f[1]
    n = len(gamma)
    out = []
    if exchange:
        others = [j for j in range(n) if j != i]
        for k in range(1, len(others) + 1):
            for chosen in combinations(others, k):
                theta = _sorted(tuple(gamma[j] for j in chosen))
                context = tuple(gamma[j] for j in others if j not in chosen) + (result,)
                out.append((theta, context))
        return out
    if op == "/":
        for j in range(i + 2, n + 1):
            out.append((gamma[i + 1 : j], gamma[:i] + (result,) + gamma[j:]))
    else:
        for k in range(0, i):
            out.append((gamma[k:i], gamma[:k] + (result,) + gamma[i + 1 :]))
    return out


def _contexts(t: Tree) -> list[tuple[Tree, list[Literal[1, 2]]]]:
    """List every subtree of a tree with its path from the root.

    Parameters
    ----------
    t : Tree
        A binary antecedent tree.

    Returns
    -------
    list[tuple[Tree, list[Literal[1, 2]]]]
        Each subtree with the child indices that lead to it.
    """
    out: list[tuple[Tree, list[Literal[1, 2]]]] = [(t, [])]
    if t[0] == "node":
        for sub, path in _contexts(t[1]):
            out.append((sub, [1, *path]))
        for sub, path in _contexts(t[2]):
            out.append((sub, [2, *path]))
    return out


def _replace(t: Tree, path: list[Literal[1, 2]], new: Tree) -> Tree:
    """Replace the subtree of t at a path.

    Parameters
    ----------
    t : Tree
        A binary antecedent tree.
    path : list[Literal[1, 2]]
        Child indices from the root of `t`.
    new : Tree
        The tree to put at the end of the path.

    Returns
    -------
    Tree
        `t` with its subtree at `path` replaced by `new`.
    """
    if not path:
        return new
    assert t[0] == "node"
    if path[0] == 1:
        return _node(_replace(t[1], path[1:], new), t[2])
    return _node(t[1], _replace(t[2], path[1:], new))


def _daughters(t: Tree) -> tuple[Tree, Tree]:
    """Return the two daughters of a fork.

    Parameters
    ----------
    t : Tree
        A tree that is a fork.

    Returns
    -------
    tuple[Tree, Tree]
        The left and the right daughter.

    Raises
    ------
    ValueError
        When `t` is a leaf.
    """
    if t[0] == "node":
        return t[1], t[2]
    raise ValueError("a leaf has no daughters")


@cache
def _tree(t: Tree, goal: Formula, exchange: bool) -> bool:
    """Decide a sequent of the nonassociative calculus NL, or NLP with exchange.

    Parameters
    ----------
    t : Tree
        The antecedent; in canonical form when `exchange`.
    goal : Formula
        The succedent.
    exchange : bool
        Whether siblings may be exchanged (NLP) rather than kept in order (NL).

    Returns
    -------
    bool
        Whether the sequent has a cut-free derivation with atomic axioms.
    """
    norm = _canonical if exchange else _tree_as_given
    if t[0] == "leaf" and t[1] == goal and isinstance(goal, str):
        return True
    if not isinstance(goal, str):
        op, x, y = goal
        if op == "/" and _tree(norm(_node(t, _leaf(y))), x, exchange):
            return True
        if op == "\\" and _tree(norm(_node(_leaf(y), t)), x, exchange):
            return True
        if op == "*" and t[0] == "node":
            pairs = [(t[1], t[2])]
            if exchange:
                pairs.append((t[2], t[1]))
            for left, right in pairs:
                if _tree(left, x, exchange) and _tree(right, y, exchange):
                    return True
    for sub, path in _contexts(t):
        if sub[0] == "leaf":
            f = sub[1]
            if not isinstance(f, str) and f[0] == "*":
                opened = _replace(t, path, _node(_leaf(f[1]), _leaf(f[2])))
                if _tree(norm(opened), goal, exchange):
                    return True
            continue
        candidates: list[tuple[Formula, Tree]] = []
        left, right = _daughters(sub)
        for functor, argument, side in ((left, right, "/"), (right, left, "\\")):
            if functor[0] != "leaf":
                continue
            f = functor[1]
            if isinstance(f, str):
                continue
            if f[0] == side or (exchange and f[0] in ("/", "\\")):
                candidates.append((f, argument))
        for f, argument in candidates:
            assert not isinstance(f, str)
            if _tree(argument, f[2], exchange):
                reduced = _replace(t, path, _leaf(f[1]))
                if _tree(norm(reduced), goal, exchange):
                    return True
    return False


def derivable(calc: str, antecedent: Tree, goal: Formula) -> bool:
    """Decide a sequent in one of the four calculi.

    Parameters
    ----------
    calc : str
        One of `NL`, `NLP`, `L` and `LP`.
    antecedent : Tree
        The antecedent as a binary tree; L and LP read only its leaves.
    goal : Formula
        The succedent.

    Returns
    -------
    bool
        Whether the sequent is derivable in `calc`.
    """
    associate, exchange = _CALCULI[calc]
    if associate:
        leaves = _leaves(antecedent)
        return _sequence(_sorted(leaves) if exchange else leaves, goal, exchange)
    return _tree(_canonical(antecedent) if exchange else antecedent, goal, exchange)


def _formulas(depth: int) -> list[Formula]:
    """Enumerate the formulas over the two atoms up to a connective depth.

    Parameters
    ----------
    depth : int
        The greatest nesting of connectives.

    Returns
    -------
    list[Formula]
        Every formula of depth at most `depth`.
    """
    if depth == 0:
        return list(_ATOMS)
    smaller = _formulas(depth - 1)
    out: list[Formula] = list(smaller)
    ops: tuple[Literal["/", "\\", "*"], ...] = ("/", "\\", "*")
    for op in ops:
        for x in smaller:
            for y in smaller:
                f = _f(op, x, y)
                if f not in out:
                    out.append(f)
    return out


def _count(f: Formula) -> dict[str, int]:
    """Give the count of each atom in a formula, as in van Benthem (1991).

    Parameters
    ----------
    f : Formula
        An atom or a binary formula.

    Returns
    -------
    dict[str, int]
        The positive minus the negative occurrences of each atom.
    """
    if isinstance(f, str):
        return {f: 1}
    op, x, y = f
    cx = _count(x)
    cy = _count(y)
    sign = 1 if op == "*" else -1
    return {a: cx.get(a, 0) + sign * cy.get(a, 0) for a in _ATOMS}


def _balanced(antecedent: Tree, goal: Formula) -> bool:
    """Decide whether the two sides of a sequent have the same atom counts.

    Parameters
    ----------
    antecedent : Tree
        The antecedent.
    goal : Formula
        The succedent.

    Returns
    -------
    bool
        Whether every atom has the same count on both sides.
    """
    left = {a: 0 for a in _ATOMS}
    for f in _leaves(antecedent):
        for a, n in _count(f).items():
            left[a] = left.get(a, 0) + n
    right = _count(goal)
    return all(left.get(a, 0) == right.get(a, 0) for a in _ATOMS)


def _sequents(seed: int, total: int) -> list[tuple[Tree, Formula]]:
    """Draw balanced sequents of one to three hypotheses.

    Parameters
    ----------
    seed : int
        The seed of the draw.
    total : int
        The number of sequents to draw.

    Returns
    -------
    list[tuple[Tree, Formula]]
        Distinct balanced sequents, with both bracketings of three hypotheses.
    """
    rng = random.Random(seed)
    pool = [f for f in _formulas(2) if _complexity(f) <= 2]
    simple = [f for f in pool if _complexity(f) <= 1]
    out: list[tuple[Tree, Formula]] = []
    while len(out) < total:
        n = rng.choice((1, 2, 2, 3))
        source = simple if n == 3 else pool
        hs: list[Tree] = [_leaf(rng.choice(source)) for _ in range(n)]
        if n == 1:
            tree = hs[0]
        elif n == 2:
            tree = _node(hs[0], hs[1])
        elif rng.random() < 0.5:
            tree = _node(_node(hs[0], hs[1]), hs[2])
        else:
            tree = _node(hs[0], _node(hs[1], hs[2]))
        goal = rng.choice(pool)
        if _balanced(tree, goal) and (tree, goal) not in out:
            out.append((tree, goal))
    return out


def _qvr_formula(f: Formula) -> str:
    """Write a formula as a category of categorial.

    Parameters
    ----------
    f : Formula
        An atom or a binary formula.

    Returns
    -------
    str
        The QVR expression for `f`.
    """
    if isinstance(f, str):
        return f'C.Atom("{f}")'
    op, x, y = f
    a = _qvr_formula(x)
    b = _qvr_formula(y)
    if op == "/":
        return f"C.Forward(C.Plain, {a}, {b})"
    if op == "\\":
        return f"C.Backward(C.Plain, {a}, {b})"
    return f"C.Tensor(C.Plain, {a}, {b})"


def _qvr_tree(t: Tree) -> str:
    """Write an antecedent tree as a structure of tlg.

    Parameters
    ----------
    t : Tree
        A binary antecedent tree.

    Returns
    -------
    str
        The QVR expression for `t`.
    """
    if t[0] == "leaf":
        return f"Hyp({_qvr_formula(t[1])})"
    return f"Combine(C.Plain, {_qvr_tree(t[1])}, {_qvr_tree(t[2])})"


def _show_formula(f: Formula) -> str:
    """Write a formula in slash notation.

    Parameters
    ----------
    f : Formula
        An atom or a binary formula.

    Returns
    -------
    str
        `f` with every binary formula parenthesized.
    """
    if isinstance(f, str):
        return f
    op, x, y = f
    return f"({_show_formula(x)} {op} {_show_formula(y)})"


def _show_tree(t: Tree) -> str:
    """Write an antecedent tree with its forks bracketed.

    Parameters
    ----------
    t : Tree
        A binary antecedent tree.

    Returns
    -------
    str
        The hypotheses of `t`, each fork written `[left, right]`.
    """
    if t[0] == "leaf":
        return _show_formula(t[1])
    return f"[{_show_tree(t[1])}, {_show_tree(t[2])}]"


_FUEL = 30_000_000
"""Every generated test has the same step budget, including LP refutations."""

_LP_REGRESSIONS = {
    12: ("[(a / (a / a)), (b / b)] |- (b / (b \\ a))", False),
    25: ("[[(a * b), (b \\ a)], (a \\ a)] |- (b * b)", True),
    26: ("[((b / b) / b), (a * a)] |- (a \\ (b \\ a))", False),
    46: ("[(b \\ (b * b)), (b / (a \\ a))] |- (a / a)", False),
}
"""Pin the four cases that exhausted the step budget before unary branches shared failures."""

_CALCULUS_TERMS = {
    "NL": "NL",
    "NLP": "With(Exchange(C.Plain), NL)",
    "L": "With(Associate(C.Plain), NL)",
    "LP": "With(Exchange(C.Plain), With(Associate(C.Plain), NL))",
}


def _known() -> list[tuple[Tree, Formula]]:
    """List sequents that separate the four calculi.

    Returns
    -------
    list[tuple[Tree, Formula]]
        Application in both orders, lifting in both directions, composition,
        and products over two and three hypotheses in both bracketings.
    """
    a, b = "a", "b"
    leaf_a: Tree = _leaf(a)
    leaf_b: Tree = _leaf(b)
    return [
        (_node(_leaf(_f("/", a, b)), leaf_b), a),
        (_node(leaf_b, _leaf(_f("/", a, b))), a),
        (_node(leaf_b, _leaf(_f("\\", a, b))), a),
        (leaf_a, _f("/", b, _f("\\", b, a))),
        (leaf_a, _f("/", b, _f("/", b, a))),
        (_node(_leaf(_f("/", a, b)), _leaf(_f("/", b, a))), _f("/", a, a)),
        (_node(leaf_a, leaf_b), _f("*", a, b)),
        (_node(leaf_b, leaf_a), _f("*", a, b)),
        (_node(_node(leaf_a, leaf_b), leaf_a), _f("*", a, _f("*", b, a))),
        (_node(_node(leaf_a, leaf_b), leaf_a), _f("*", _f("*", a, a), b)),
        (_node(leaf_a, _node(leaf_b, leaf_a)), _f("*", _f("*", a, b), a)),
    ]


def test_recognizer_decides_known_sequents() -> None:
    """Check the recognizer on sequents whose status the literature settles."""
    a, b = "a", "b"
    leaf_a: Tree = _leaf(a)
    leaf_b: Tree = _leaf(b)
    ab: Formula = _f("/", a, b)
    ba_left: Formula = _f("\\", a, b)
    assert derivable("NL", _node(_leaf(ab), leaf_b), a)
    assert not derivable("NL", _node(leaf_b, _leaf(ab)), a)
    assert derivable("NLP", _node(leaf_b, _leaf(ab)), a)
    assert derivable("NL", _node(leaf_b, _leaf(ba_left)), a)
    lifted: Formula = _f("/", b, _f("\\", b, a))
    assert derivable("NL", leaf_a, lifted)
    assert not derivable("NL", leaf_a, _f("/", b, _f("/", b, a)))
    composed: Formula = _f("/", a, a)
    left = _node(_leaf(_f("/", a, b)), _leaf(_f("/", b, a)))
    assert derivable("L", left, composed)
    assert not derivable("NL", left, composed)
    assert derivable("L", _node(leaf_a, leaf_b), _f("*", a, b))
    assert not derivable("L", _node(leaf_b, leaf_a), _f("*", a, b))
    assert derivable("LP", _node(leaf_b, leaf_a), _f("*", a, b))
    associated = _node(_node(leaf_a, leaf_b), leaf_a)
    assert derivable("L", associated, _f("*", a, _f("*", b, a)))
    assert not derivable("NL", associated, _f("*", a, _f("*", b, a)))
    assert derivable("NLP", associated, _f("*", a, _f("*", b, a)))
    assert not derivable("NLP", associated, _f("*", _f("*", a, a), b))
    assert derivable("LP", associated, _f("*", _f("*", a, a), b))


def test_proof_search_matches_recognizer(tmp_path: Path) -> None:
    """Require tlg's proof search and its certificates to agree with the recognizer.

    All four calculi face the same 51 sequents. Each sequent has its own test
    so that the step budget applies to one search and its certificate check.

    Parameters
    ----------
    tmp_path : Path
        The directory for the generated module.
    """
    cases = _known() + _sequents(seed=1958, total=40)
    lines = [
        "import categorial as C",
        "import tlg.structure as T",
        "import tlg.proof as P",
        "open T",
        "",
        "define verdict(calc : Calculus, s : Sequent) : Int !{} =",
        "    let result <- P.prove(calc, s)",
        "    case result",
        "        P.Refuted =>",
        "            return 0",
        "        P.Proved(p) =>",
        "            let ok <- P.check(calc, s, p)",
        "            return select(ok, 1, -1)",
        "        _ =>",
        "            return -1",
        "",
    ]
    derived = 0
    assert len(cases) == 51
    for name, term in _CALCULUS_TERMS.items():
        for index, (tree, goal) in enumerate(cases):
            expected = derivable(name, tree, goal)
            derived += int(expected)
            if name == "LP" and index in _LP_REGRESSIONS:
                shown = f"{_show_tree(tree)} |- {_show_formula(goal)}"
                assert (shown, expected) == _LP_REGRESSIONS[index]
            sequent = f"Entails({_qvr_tree(tree)}, {_qvr_formula(goal)})"
            lines.append(
                f'test "proof search in {name} agrees with the recognizer on case {index}"'
                f" [fuel={_FUEL}] ="
            )
            lines.append(f"    expect verdict({term}, {sequent}) == {int(expected)}")
            lines.append("")
    assert 0 < derived < 4 * len(cases)
    target = tmp_path / "recognizer.qvr"
    target.write_text("\n".join(lines), encoding="utf-8")
    report = run_paths([target], roots=(*_ROOTS, tmp_path))
    module = report.modules[0]
    failures = [
        f"{item.name} [{item.status}]: {item.message}"
        for item in module.results
        if item.status != "passed"
    ]
    assert report.ok, module.error or "; ".join(failures)
    assert report.counts()["passed"] == 4 * len(cases)

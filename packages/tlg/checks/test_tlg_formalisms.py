"""Check which orders and bracketings each calculus permits in a product proof."""

from __future__ import annotations

from collections.abc import Iterator
from itertools import permutations, product
from pathlib import Path

from quivers.dsl import load_deduction
from quivers.testing.runner import run_paths

from ._grammar_roots import module_roots

_ROOTS = module_roots("tlg")


def _cases(associate: bool, exchange: bool) -> Iterator[tuple[str, bool]]:
    """Enumerate the three-atom product goals with their derivability from `(a, b), c`.

    Parameters
    ----------
    associate : bool
        Whether the calculus has association.
    exchange : bool
        Whether the calculus has exchange.

    Returns
    -------
    Iterator[tuple[str, bool]]
        Each product of `a`, `b` and `c` in each order and bracketing, with
        whether the antecedent `(a, b), c` derives it in the calculus.
    """
    for a, b, c in permutations("abc"):
        for left_branching in (True, False):
            if left_branching:
                goal = f"Times(Times({a}, {b}), {c})"
                singleton = c
            else:
                goal = f"Times({a}, Times({b}, {c}))"
                singleton = a
            # Association can change the bracketing while preserving the
            # frontier. With exchange alone, the unique leaf at depth one
            # must still be c. Together the rules license every permutation
            # of the three leaves with either bracketing.
            if exchange:
                reachable = associate or singleton == "c"
            else:
                reachable = (associate or left_branching) and a + b + c == "abc"
            yield goal, reachable


def _targets() -> list[str]:
    """Enumerate trees independently of the prover's rotation and swap rules.

    Returns
    -------
    list[str]
        The lines of one QVR test per calculus, each expecting the verdict
        that `_cases` gives for every goal.
    """
    lines = []
    for associate, exchange in product((False, True), repeat=2):
        calc = "NL"
        if associate:
            calc = f"With(Associate(C.Plain), {calc})"
        if exchange:
            calc = f"With(Exchange(C.Plain), {calc})"
        lines.extend(
            [
                f'test "associate {associate} exchange {exchange}" =',
                f"    let calc = {calc}",
                *(f'    let {a} = C.Atom("{a}")' for a in "abc"),
                "    let start = Combine(C.Plain, Combine(C.Plain, Hyp(a), Hyp(b)), Hyp(c))",
            ]
        )
        for goal, reachable in _cases(associate, exchange):
            category = goal.replace("Times(", "C.Tensor(C.Plain, ")
            lines.append(
                f"    expect verdict(calc, Entails(start, {category})) "
                f"== {int(reachable)}"
            )
        lines.append("")
    return lines


def test_three_leaf_product_fragment(tmp_path: Path) -> None:
    """Test both bracketings in all six orders under NL, NLP, L, and LP.

    Parameters
    ----------
    tmp_path : Path
        The directory for the generated module.
    """
    target = tmp_path / "products.qvr"
    target.write_text(
        """import categorial as C
import tlg.structure as T
import tlg.proof as P
open T

define verdict(calc : Calculus, s : Sequent) : Int !{} =
    let result <- P.prove(calc, s)
    case result
        P.Refuted =>
            return 0
        P.Proved(p) =>
            let ok <- P.check(calc, s, p)
            return select(ok, 1, -1)
        _ =>
            return -1

"""
        + "\n".join(_targets()),
        encoding="utf-8",
    )
    report = run_paths([target], roots=(*_ROOTS, tmp_path))
    assert report.ok, report.modules[0].to_data()
    assert report.counts()["passed"] == 4


def test_native_charts_match_three_leaf_oracle(tmp_path: Path) -> None:
    """Require the second word to take the target product on its left.

    Parameters
    ----------
    tmp_path : Path
        The directory for the generated grammar.
    """
    target = tmp_path / "charts.qvr"
    for associate, exchange in product((False, True), repeat=2):
        name = ("L" if associate else "NL") + ("P" if exchange else "")
        cases = list(_cases(associate, exchange))
        lines = [
            "import tlg.chart as H",
            "import std.semiring",
            "object Token : FinSet 16",
            "deduction Grammar[W = std.semiring.Boolean] : Token -> Token "
            "[start=S, depth=16]",
            f"    extends H.{name}",
            "    rule requested_goal : |- goal_category(S)",
            "    atoms a, b, c, word",
            "    lexicon",
            '        "abc" : Lex(Times(Times(a, b), c)) = word',
            *(
                f'        "goal{k}" : Lex(Bwd(S, {goal})) = word'
                for k, (goal, _) in enumerate(cases)
            ),
        ]
        target.write_text("\n".join(lines) + "\n", encoding="utf-8")
        grammar = load_deduction(target, "Grammar", roots=(*_ROOTS, tmp_path))
        for k, (goal, expected) in enumerate(cases):
            result = grammar(["abc", f"goal{k}"])
            assert bool(result.goal_weight()) == expected, (name, goal)

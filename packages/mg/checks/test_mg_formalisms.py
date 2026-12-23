"""Independent finite checks of the MG chart, recognizer, and proof interpreter."""

from __future__ import annotations

from functools import cache
from itertools import permutations, product
from pathlib import Path
from typing import cast

from quivers.dsl import load
from quivers.stochastic import DeductionSystem
from quivers.testing.runner import run_paths

from ._grammar_roots import module_roots


@cache
def _roots() -> tuple[Path, ...]:
    """Resolve the module roots of mg and its dependencies once.

    Returns
    -------
    tuple of Path
        The roots, mg's own first.
    """
    return module_roots("mg")


def _examples() -> Path:
    """Locate the directory of mg's example pages.

    Returns
    -------
    Path
        The ``mg/examples`` directory under mg's module root.
    """
    return _roots()[0] / "mg" / "examples"


def _check(
    tmp_path: Path,
    title: str,
    expectations: list[str],
    *,
    module: str = "recognition",
) -> None:
    """Evaluate each prediction using the grammar defined in the example.

    Parameters
    ----------
    tmp_path : Path
        The directory in which the generated test page is written.
    title : str
        The heading and the name of the generated test.
    expectations : list of str
        The indented ``expect`` lines of the generated test.
    module : str
        The example page, under ``mg.examples``, whose definitions the
        expectations call.

    Raises
    ------
    AssertionError
        If the generated page fails to load or its test does not pass.
    """
    source = tmp_path / "comparison.qvr.md"
    lines = [
        f"# {title}",
        "",
        "```qvr",
        "import std.data as D",
        "import mg.chains as M",
        "import mg.derivations as T",
        f"import mg.examples.{module} as R",
        "open M",
        "open T",
        "",
        f'test "{title}" =',
        *expectations,
        "```",
    ]
    source.write_text("\n".join(lines) + "\n")
    report = run_paths([source], roots=(*_roots(), tmp_path))
    assert report.ok, [module.to_data() for module in report.modules]
    assert report.counts()["passed"] == 1


def _proof(verbs: str, nominals: str) -> str:
    """Pair verbs with nominals independently of whether their features match.

    Parameters
    ----------
    verbs : str
        The verbal classes, one digit per verb, of the copy grammar.
    nominals : str
        The nominal classes, one digit per nominal, of the same length.

    Returns
    -------
    str
        A QVR proof term over the entries of the copy grammar.
    """
    proof = "Leaf(0)"
    for i, (verb, noun) in enumerate(zip(verbs[::-1], nominals[::-1], strict=True)):
        head = (
            f"Leaf({2 + int(verb)})"
            if i == 0
            else f"Join(Pending, Leaf({4 + int(verb)}), {proof})"
        )
        phrase = f"Join(Pending, {head}, Leaf({6 + int(noun)}))"
        proof = f"Join(Pending, Leaf({verb}), {phrase})"
    return proof


def test_copy_language_with_mismatched_nominals(tmp_path: Path) -> None:
    """Test all pairs of equal-length binary strings of length zero, one, or two.

    Parameters
    ----------
    tmp_path : Path
        The directory in which the generated test page is written.
    """
    expectations = []
    for length in range(3):
        words = ["".join(bits) for bits in product("12", repeat=length)]
        for first, second in product(words, repeat=2):
            answer = f'D.Some("{first * 2}")' if first == second else "D.None"
            proof = _proof(first, second)
            expectations.append(f"    expect R.realize_copy(proof={proof}) == {answer}")
    _check(tmp_path, "Independently vary each verbal and nominal choice", expectations)


def test_remnant_chart_and_recognizer_agree_on_every_permutation(
    tmp_path: Path,
) -> None:
    """Test whether Harkema's grammar licenses only the order 1423.

    Parameters
    ----------
    tmp_path : Path
        The directory in which the generated test page is written.
    """
    roots = (*_roots(), tmp_path)
    # We load the entire module because the agenda backend needs the checked
    # computation for the inline inequality guards.
    program = load(_examples() / "charts.qvr.md", roots=roots)
    chart = cast(dict[str, DeductionSystem], program.deductions)["Remnant"]
    cases = []
    for tokens in permutations("1234"):
        expected = "".join(tokens) == "1423"
        count = float(chart(list(tokens)).goal_weight())
        assert count == int(expected), tokens
        encoded = "D.Nil"
        for token in reversed(tokens):
            encoded = f'D.Cons("{token}", {encoded})'
        answer = 'D.Some("1423")' if expected else "D.None"
        cases.append(f"    expect R.remnant(tokens={encoded}) == {answer}")
    _check(tmp_path, "Replay each independently charted permutation", cases)


def test_joint_movement_order_with_every_assignment_of_three_ranks(
    tmp_path: Path,
) -> None:
    """Sort by case rank, preserving tree order among movers of equal rank.

    Parameters
    ----------
    tmp_path : Path
        The directory in which the generated test page is written.
    """
    cases = []
    for acc, dat, nom in product(range(3), repeat=3):
        rank = {"A": acc, "D": dat, "N": nom}
        expected = "".join(sorted("NDA", key=rank.__getitem__)) + "v"
        choice = f"R.ranked(acc={acc}, dat={dat}, nom={nom})"
        cases.append(f'    expect {choice} == D.Some("{expected}")')
    _check(
        tmp_path, "Order jointly attracted phrases by case", cases, module="persistence"
    )

"""Compare the count screen with exhaustive search on a small formula fragment."""

from __future__ import annotations

from collections.abc import Iterator
from itertools import product
from pathlib import Path

from quivers.testing.runner import run_paths

from ._grammar_roots import module_roots

_ROOTS = module_roots("tlg")

_ATOMS = ("a", "b")

# A formula is an atom or a triple of a connective and its two immediate
# subformulas, with the result of a division first.
type Formula = str | tuple[str, "Formula", "Formula"]


def _count(atom: str, formula: Formula) -> int:
    """Compute the count of an atom in a formula independently of the QVR implementation.

    Parameters
    ----------
    atom : str
        The atom whose occurrences are counted.
    formula : Formula
        An atom, or a connective tag with its two immediate subformulas.

    Returns
    -------
    int
        The positive minus the negative occurrences of `atom` in `formula`.
    """
    if isinstance(formula, str):
        return int(formula == atom)
    connective, left, right = formula
    sign = 1 if connective == "Times" else -1
    return _count(atom, left) + sign * _count(atom, right)


_CONSTRUCTORS = {"Over": "Forward", "Under": "Backward", "Times": "Tensor"}


def _render(formula: Formula) -> str:
    """Write a formula as a category at the plain mode.

    Parameters
    ----------
    formula
        An atom, or a connective tag of ``_CONSTRUCTORS`` with two subformulas.

    Returns
    -------
    str
        The QVR term built from ``C.Forward``, ``C.Backward`` and ``C.Tensor``
        at ``C.Plain``.
    """
    if isinstance(formula, str):
        return formula
    connective, left, right = formula
    name = _CONSTRUCTORS[connective]
    return f"C.{name}(C.Plain, {_render(left)}, {_render(right)})"


def _compound() -> Iterator[Formula]:
    """Enumerate the formulas with one connective over the two atoms.

    Returns
    -------
    Iterator[Formula]
        Each of `Over`, `Under` and `Times` applied to each ordered pair of atoms.
    """
    for connective in ("Over", "Under", "Times"):
        for left, right in product(_ATOMS, repeat=2):
            yield (connective, left, right)


def _sequents() -> Iterator[tuple[tuple[Formula, ...], Formula]]:
    """Enumerate the sequents compared with the screen.

    Returns
    -------
    Iterator[tuple[tuple[Formula, ...], Formula]]
        Every one-hypothesis sequent over the atoms and the one-connective
        formulas, then every two-hypothesis sequent over five hypotheses and
        five goals.
    """
    formulas: list[Formula] = [*_ATOMS, *_compound()]
    for hypothesis, goal in product(formulas, repeat=2):
        yield (hypothesis,), goal
    pairs: list[Formula] = [
        "a",
        "b",
        ("Over", "a", "b"),
        ("Under", "a", "b"),
        ("Times", "a", "b"),
    ]
    goals: list[Formula] = [
        "a",
        "b",
        ("Times", "a", "b"),
        ("Times", "b", "a"),
        ("Over", "a", "b"),
    ]
    for left, right, goal in product(pairs, pairs, goals):
        yield (left, right), goal


def _balanced(hypotheses: tuple[Formula, ...], goal: Formula) -> bool:
    """Decide whether a sequent has the same count of each atom on both sides.

    Parameters
    ----------
    hypotheses : tuple[Formula, ...]
        The antecedent.
    goal : Formula
        The succedent.

    Returns
    -------
    bool
        Whether every atom's count summed over `hypotheses` equals its count in `goal`.
    """
    return all(
        sum(_count(atom, h) for h in hypotheses) == _count(atom, goal)
        for atom in _ATOMS
    )


_CALCULI = {
    "NL": "NL",
    "L": "With(Associate(C.Plain), NL)",
    "LP": "With(Exchange(C.Plain), With(Associate(C.Plain), NL))",
}

_PRELUDE = """import categorial as C
import tlg.structure as T
import tlg.proof as P
import tlg.count as K
open T

define sound(calc : Calculus, s : Sequent, balanced : Bool) : Bool !{} =
    let verdict <- K.balance(calc, s)
    let direct <- P.prove(calc, s)
    let screened <- K.prove(calc, s)
    let same <- P.Result.eq(direct, screened)
    case (verdict, direct)
        (K.Balanced, P.Proved(p)) =>
            let ok <- P.check(calc, s, p)
            return balanced && same && ok
        (K.Balanced, P.Refuted) =>
            return balanced && same
        (K.Unbalanced(_, _, _), P.Refuted) =>
            return same && not balanced
        _ =>
            return false

define screened(calc : Calculus, s : Sequent, balanced : Bool) : Bool !{} =
    let verdict <- K.balance(calc, s)
    case verdict
        K.Balanced =>
            return balanced
        K.Unbalanced(_, _, _) =>
            let result <- K.prove(calc, s)
            return result == P.Refuted && not balanced
        _ =>
            return false

"""

# Refuting an unbalanced sequent by exhaustive search under association can
# exceed the evaluator's step bound once the sequent has more than this many
# atom occurrences. Larger sequents are compared with the oracle through the
# screen alone.
_SEARCHABLE_ATOMS = 4


def _size(formula: Formula) -> int:
    """Count the atom occurrences of a formula.

    Parameters
    ----------
    formula : Formula
        An atom, or a connective tag with its two immediate subformulas.

    Returns
    -------
    int
        The number of atom occurrences in `formula`.
    """
    if isinstance(formula, str):
        return 1
    return _size(formula[1]) + _size(formula[2])


def _searchable(name: str, hypotheses: tuple[Formula, ...], goal: Formula) -> bool:
    """Decide whether a sequent is compared with exhaustive search as well as the screen.

    Parameters
    ----------
    name : str
        The calculus, one of the keys of `_CALCULI`.
    hypotheses : tuple[Formula, ...]
        The antecedent.
    goal : Formula
        The succedent.

    Returns
    -------
    bool
        Whether the calculus is NL or the sequent has at most `_SEARCHABLE_ATOMS`
        atom occurrences.
    """
    atoms = sum(_size(h) for h in hypotheses) + _size(goal)
    return name == "NL" or atoms <= _SEARCHABLE_ATOMS


def _tests() -> tuple[list[str], dict[str, int]]:
    """Generate one QVR test per calculus, with one expectation per sequent.

    Returns
    -------
    tuple[list[str], dict[str, int]]
        The lines of the tests, and the number of sequents checked by `sound`
        and by `screened` and of balanced and unbalanced sequents.
    """
    lines: list[str] = []
    tally = {"sound": 0, "screened": 0, "balanced": 0, "unbalanced": 0}
    for name, calculus in _CALCULI.items():
        lines.extend(
            [
                f'test "the count screen agrees with search in {name}" =',
                f"    let calc = {calculus}",
                *(f'    let {atom} = C.Atom("{atom}")' for atom in _ATOMS),
            ]
        )
        for hypotheses, goal in _sequents():
            expected = _balanced(hypotheses, goal)
            check = "sound" if _searchable(name, hypotheses, goal) else "screened"
            tally[check] += 1
            tally["balanced" if expected else "unbalanced"] += 1
            leaves = [f"Hyp({_render(h)})" for h in hypotheses]
            antecedent = (
                leaves[0]
                if len(leaves) == 1
                else f"Combine(C.Plain, {leaves[0]}, {leaves[1]})"
            )
            lines.append(
                f"    expect {check}(calc, Entails({antecedent}, {_render(goal)}), "
                f"{str(expected).lower()})"
            )
        lines.append("")
    return lines, tally


def test_count_screen_agrees_with_exhaustive_search(tmp_path: Path) -> None:
    """Require every unbalanced sequent to be refuted in NL, L, and LP.

    Parameters
    ----------
    tmp_path : Path
        The directory for the generated module.
    """
    lines, tally = _tests()
    assert tally == {
        "sound": 801,
        "screened": 162,
        "balanced": 120,
        "unbalanced": 843,
    }
    target = tmp_path / "count.qvr"
    target.write_text(_PRELUDE + "\n".join(lines), encoding="utf-8")
    report = run_paths([target], roots=(*_ROOTS, tmp_path))
    assert report.ok, report.modules[0].to_data()
    assert report.counts()["passed"] == len(_CALCULI)


def test_independent_count_matches_known_values() -> None:
    """Pin the oracle itself, so that a wrong oracle cannot agree by accident."""
    transitive: Formula = ("Over", ("Under", "s", "np"), "np")
    relative: Formula = ("Over", ("Under", "n", "n"), ("Over", "s", "np"))
    assert _count("np", transitive) == -2
    assert _count("s", transitive) == 1
    assert _count("np", relative) == 1
    assert _count("n", relative) == 0
    assert _balanced(("a", ("Under", "b", "a")), "b")
    assert not _balanced(("a", ("Over", "b", "a")), "a")

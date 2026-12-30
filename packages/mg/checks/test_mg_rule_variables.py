"""Check that no chart rule writes a variable spelled like an atom in its scope.

A capitalized identifier in a rule is a variable unless an atom of that name is
in scope where the rule is written, in which case it is that atom. A rule that
means a variable but is spelled like an inherited atom thus matches only the
atom, and the compiler accepts it without comment. The test below collects the
capitalized atoms of the base signatures, including the standard library's
``Chart``, which ``grammar`` re-exports, and of the chart modules. It fails if a
rule of a chart module uses one of them bare, that is, not applied to
arguments.
"""

from __future__ import annotations

import re
from importlib.resources import files
from pathlib import Path

_PACKAGES = Path(__file__).resolve().parents[2]
_ATOMS = re.compile(r"^\s+atoms\s+(.*)$", re.MULTILINE)
_RULE = re.compile(r"^\s+rule\s+(\w+)\s*:\s*(.*)$")
_BARE = re.compile(r"\b([A-Z]\w*)\b(?!\s*\()")


def chart_modules() -> list[Path]:
    """List the chart modules of mg.

    Returns
    -------
    list of Path
        The base chart and every module under ``chart/``.
    """
    source = _PACKAGES / "mg" / "src" / "mg"
    return [source / "chart.qvr.md", *sorted((source / "chart").glob("*.qvr.md"))]


def scope_atoms() -> set[str]:
    """Collect the capitalized atoms that the chart modules can see.

    Returns
    -------
    set of str
        The capitalized atoms declared by ``std.grammar``, the grammar root,
        the mg root, and the chart modules.
    """
    modules = [
        files("quivers") / "stdlib" / "std" / "grammar.qvr",
        _PACKAGES / "grammar" / "src" / "grammar.qvr.md",
        _PACKAGES / "mg" / "src" / "mg.qvr.md",
        *chart_modules(),
    ]
    found: set[str] = set()
    for module in modules:
        for match in _ATOMS.finditer(module.read_text()):
            found |= {name.strip() for name in match.group(1).split(",") if name.strip()[:1].isupper()}
    return found


def test_scope_includes_the_goal_category() -> None:
    """Confirm that the scan sees the inherited goal category ``S``."""
    assert "S" in scope_atoms()
    assert "Cat" in scope_atoms()


def test_no_rule_variable_is_spelled_like_an_atom() -> None:
    """Fail on any bare capitalized identifier in a chart rule that names an atom in scope."""
    atoms = scope_atoms()
    clashes: list[str] = []
    for module in chart_modules():
        for number, line in enumerate(module.read_text().splitlines(), start=1):
            rule = _RULE.match(line)
            if rule is None:
                continue
            hits = set(_BARE.findall(rule.group(2))) & atoms
            if hits:
                clashes.append(f"{module.name}:{number} {rule.group(1)} {sorted(hits)}")
    assert not clashes, clashes

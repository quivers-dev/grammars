"""Check that the licensee generator refuses an inventory with a repeated name.

A module that splices ``M.declare`` on two distinct names loads and declares
one slot type per name; a module that splices it on a repeated name fails at
the splice with the generator's refusal, before any declaration is made.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from quivers.dsl import QiecDiagnosticError, load

from ._grammar_roots import module_roots


def _module(tmp_path: Path, names: tuple[str, ...], body: str = "") -> Path:
    """Write a module that splices the generator on the given names.

    Parameters
    ----------
    tmp_path
        The directory to write the module in.
    names
        The licensee names, in order.
    body
        Declarations that follow the splice.

    Returns
    -------
    Path
        The module file.
    """
    sequence = "SeqNil"
    for name in reversed(names):
        sequence = f'SeqCons("{name}", {sequence})'
    source = tmp_path / "inventory.qvr"
    source.write_text(f"import mg as M\n\n$M.declare({sequence})\n\n{body}", encoding="utf-8")
    return source


def test_distinct_names_declare_one_slot_type_each(tmp_path: Path) -> None:
    """Splice the generator on two distinct names and use both slot types.

    The module checks only if the splice declared ``SlotWh``, ``SlotCase`` and
    ``Movers`` with the constructors the definition builds.

    Parameters
    ----------
    tmp_path
        A directory for the module.
    """
    body = (
        "define displaced() : Movers !{} =\n"
        "    return Slots(CarryWh(0, 1), EmptyCase)\n"
    )
    source = _module(tmp_path, ("Wh", "Case"), body)
    program = load(source, roots=(*module_roots("mg"), tmp_path))
    assert program is not None


def test_a_repeated_name_is_refused_at_the_splice(tmp_path: Path) -> None:
    """Splice the generator on a repeated name and expect its refusal.

    Parameters
    ----------
    tmp_path
        A directory for the module.
    """
    source = _module(tmp_path, ("Wh", "Case", "Wh"))
    with pytest.raises(QiecDiagnosticError) as refused:
        load(source, roots=(*module_roots("mg"), tmp_path))
    message = str(refused.value)
    assert "qiec-splice" in message
    assert "a licensee name occurs twice" in message

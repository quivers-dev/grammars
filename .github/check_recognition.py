"""Check that each MG recognition example detects its intended rule change."""

from pathlib import Path
from shutil import copytree
import sys
from tempfile import TemporaryDirectory
from typing import NamedTuple

from quivers.testing import run_module


class Change(NamedTuple):
    """A replacement in an imported module and the assertion it must falsify."""

    module: str
    original: str
    replacement: str
    title: str
    assertion: str


# QVR's built-in drop-rule, drop-entry, swap-category and constant mutations
# do not express a replacement of an interpretation clause or policy.
CHANGES = {
    "E1": Change(
        "recognizer",
        "    rule fixed_right = fixed",
        "    rule fixed_right = joined",
        "an object pronounced where it is merged",
        'expect in_place(covert=true, first="S", second="V", third="O")',
    ),
    "E2": Change(
        "recognizer",
        "    rule fixed_left = fixed",
        "    rule fixed_left = joined",
        "a specifier pronounced where it is merged",
        'expect specifier_in_place(covert=true, first="S", second="V", third="O")',
    ),
    "E3": Change(
        "recognizer",
        "    rule pronounce_high = attracted_fixed",
        "    rule pronounce_high = through_first",
        "intermediate landing site",
        'expect pronounced_high(covert=true, first="O", second="V")',
    ),
    "E4": Change(
        "chart",
        "rule flexible_derived_right : |- direction(derived, on_right, right)",
        "rule flexible_derived_right : |- direction(derived, on_right, left)",
        "each order signature",
        "expect states_the_table(FlexibleTable, Flexible)",
    ),
    "E5": Change(
        "chains",
        "(Directional, OnRight) =>\n            if simple then",
        "(Directional, OnRight) =>\n            if true then",
        "each order signature",
        "expect states_the_table(DirectionalTable, Directional)",
    ),
    "E6": Change(
        "recognizer/facts",
        "Shared =>\n            return D.None",
        "Shared =>\n            return D.Some(Search.specifiers(Search.transparent))",
        "outside the search",
        "expect shared(tokens=",
    ),
}


def check(root: Path, name: str) -> None:
    """Require a passing baseline and a failed assertion for each variant."""
    page = root / "mg/examples/recognition.qvr.md"
    lines = page.read_text().splitlines()
    probes = CHANGES.values() if name == "baseline" else [CHANGES[name]]
    if name != "baseline":
        change = CHANGES[name]
        file = root / "mg" / f"{change.module}.qvr.md"
        text = file.read_text()
        assert text.count(change.original) == 1, (file, change.original)
        file.write_text(text.replace(change.original, change.replacement))

    report = run_module(
        page,
        roots=(Path("packages/grammar/src").resolve(), root),
        select=lambda test: any(probe.title in test.name for probe in probes),
    )
    assert not report.error, report.error
    for probe in probes:
        (result,) = [r for r in report.results if probe.title in r.name]
        (expected,) = [
            index
            for index, line in enumerate(lines, 1)
            if line.strip().startswith(probe.assertion)
        ]
        print(name, result.name, result.status, result.message, flush=True)
        assert not result.cached
        assert result.status == ("passed" if name == "baseline" else "failed")
        (outcome,) = [item for item in result.expectations if item.line == expected]
        assert outcome.passed == (name == "baseline"), outcome


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        check(copytree("packages/mg/src", Path(directory) / "src"), sys.argv[1])

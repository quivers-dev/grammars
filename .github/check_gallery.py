"""Exercise the Quivers gallery against the local Grammars source roots."""

from math import isclose, log, tanh
from pathlib import Path
import sys

from quivers.dsl import load

SOURCE = Path(sys.argv[1])
MEMBERS = Path("packages")


def example(name, *packages):
    """Load the client's own QVR against the named local members."""
    source = SOURCE / name.split("/")[0]
    roots = (source, *(MEMBERS / package / "src" for package in packages))
    return load(source / f"{name}.qvr", roots=roots)


def montague_nli():
    """Check that the determiner selects the corresponding logical form."""
    grammar = example("montague_nli", "ccg", "categorial", "grammar").deductions[
        "Montague"
    ]
    for word, force in (("every", "Every"), ("some", "Some")):
        goals = grammar([word, "dog", "barks"]).goal_items
        assert [item[4][0] for item, _ in goals] == [force], goals


def quantifier_scope():
    """Check that the two orders of evaluation have distinct normal forms."""
    program = example("quantifier_scope", "ccg", "categorial", "grammar")
    parse = program.deductions["QScope"]
    chart = parse("every linguist admires some model".split())
    assert isclose(float(chart.goal_weight().detach()), log(2.0), abs_tol=1e-7)
    readings = []
    for item, _ in chart.goal_items:
        value = program.chart_item("QScope", item)
        (term,) = program.run("reading", value).value.fields
        readings.append(term)
    assert len(readings) == 2 and readings[0] != readings[1]


def minimalist_parsing_tenure():
    """Recover the published lexical tenure vector from the checked proof."""
    program = example("minimalist_parsing_tenure/tenure", "mg", "grammar")
    values = program.run("figure_one_tenure").value
    assert tuple(map(float, values)) == (1.0, 7.0, 1.0, 2.0, 8.0)


def term_autoencoder():
    """Compare the tree fold to the two local reconstruction errors."""
    program = example("term_autoencoder/reconstruction", "grammar")
    x, y, z = 0.2, 0.6, -0.3

    def reconstruct(a, b):
        parent = tanh(a + 0.5 * b)
        error = 0.5 * ((a - 0.75 * parent) ** 2 + (b - 0.25 * parent) ** 2)
        return parent, error

    first, inner = reconstruct(x, y)
    _, outer = reconstruct(first, z)
    value = program.run("reconstruction_error", data={"datum": [x, y, z]}).value
    assert isclose(float(value), inner + outer, abs_tol=1e-7)


if __name__ == "__main__":
    {
        "montague_nli": montague_nli,
        "quantifier_scope": quantifier_scope,
        "minimalist_parsing_tenure": minimalist_parsing_tenure,
        "term_autoencoder": term_autoencoder,
    }[sys.argv[2]]()

"""Compare the chain functions of mg with the chart and an independent recognizer.

The checks write a page under a temporary directory, load it with the example
pages of mg on the module path, and run its one test. They compare
(i) the proof interpreter ``realize`` on the copy grammar of
``examples/recognition.qvr.md`` with every pairing of verbal and nominal
classes up to length two; (ii) the ``Remnant`` chart of
``examples/charts.qvr.md`` with ``remnant`` of ``examples/recognition.qvr.md``
on every permutation of Harkema's four words; (iii) the recognizer
``mg.recognizer.recognize`` and ``realize`` with the independent recognizer of
``_minimalist.py`` on every string of up to three words over enumerated
lexicons; and (iv) ``ranked`` of ``examples/persistence.qvr.md`` with a
stable sort by case rank.
"""

from __future__ import annotations

from functools import cache
from itertools import permutations, product
from pathlib import Path
from typing import cast

from quivers.dsl import load
from quivers.stochastic import DeductionSystem
from quivers.testing.runner import run_paths

from ._grammar_roots import module_roots
from ._minimalist import Feature, count_derivations, grammar, subsets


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
    """Run one generated test that calls the definitions of an example page.

    Parameters
    ----------
    tmp_path : Path
        The directory in which the generated test page is written.
    title : str
        The heading and the name of the generated test.
    expectations : list of str
        The indented ``expect`` lines of the generated test, which call the
        page's definitions through the alias ``R``.
    module : str
        The example page, under ``mg.examples``, imported as ``R``.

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


_POOL = (
    "=A B",
    "=A +F B",
    "=B +F C",
    "=B C",
    "=A =A B",
    "A",
    "A -F",
    "A -F -F",
    "B -F",
    "=B +F +F C",
)

_REPLAY = """define replay(lexicon : D.List[Entry], tokens : D.List[String]) : D.Option[String] !{} =
    let rules = {order = Structural, locality = UniqueAtMove, specifiers = Transparent, heads = false, covert = false, rightward = false}
    let answer <- R.recognize(rules, lexicon, "C", tokens)
    case answer
        R.Parsed(proof) =>
            realize(rules, lexicon, "C", proof)
        R.Rejected =>
            return D.None
        R.Unsupported =>
            return D.Some("unsupported")
        R.Incomplete(reason) =>
            return D.Some("incomplete " + reason)
        R.Invalid(reason) =>
            return D.Some("invalid " + reason)
"""


def _stack(features: tuple[Feature, ...]) -> str:
    """Write a feature sequence of the independent recognizer as a ``Stack``.

    Parameters
    ----------
    features : tuple of Feature
        Selectors by status and overt licensors, then a category, then
        licensees.

    Returns
    -------
    str
        The QVR expression of the same feature stack.

    Raises
    ------
    ValueError
        If a feature has a kind that the comparison does not use.
    """
    tail = "End"
    for feature in reversed(features):
        if feature.kind == "lce":
            tail = f'Lce("{feature.name}", {tail})'
        elif feature.kind == "cat":
            tail = f'Cat("{feature.name}", {tail})'
        elif feature.kind == "sel":
            tail = f'Sel(ByStatus, Separate, "{feature.name}", {tail})'
        elif feature.kind == "lic":
            tail = f'Lic(Overt, "{feature.name}", {tail})'
        else:
            raise ValueError(f"unused feature kind {feature.kind!r}")
    return tail


def _words(words: tuple[str, ...]) -> str:
    """Write a list of words as a QVR list.

    Parameters
    ----------
    words : tuple of str
        The words.

    Returns
    -------
    str
        The ``D.Cons`` chain of string literals.
    """
    written = "D.Nil"
    for word in reversed(words):
        written = f'D.Cons("{word}", {written})'
    return written


def test_recognizer_and_independent_recognizer_agree_on_enumerated_lexicons(
    tmp_path: Path,
) -> None:
    """Replay every short string over enumerated lexicons with the chain functions.

    The lexicons are sets of three entries from a pool, taken in the order of
    ``itertools.combinations`` whenever the independent recognizer derives a
    string of up to four words that uses an entry no earlier choice has used,
    until every entry of the pool has been used; the entry ``=A =A B`` thus
    brings a specifier into the comparison. For every string of up to four
    words over each, ``recognize`` must return a proof exactly when the
    independent recognizer derives the string, and ``realize`` must spell that
    proof as the string.

    Parameters
    ----------
    tmp_path : Path
        The directory in which the generated test page is written.
    """
    chosen: list[dict[str, str]] = []
    used: set[str] = set()
    for lexicon in subsets(_POOL, 3):
        entries = {f"w{index}": text for index, text in enumerate(lexicon)}
        independent = grammar(entries, "C")
        derived = {
            entries[word]
            for length in range(1, 5)
            for sentence in product(tuple(entries), repeat=length)
            if count_derivations(independent, sentence)
            for word in sentence
        }
        if derived - used:
            chosen.append(entries)
            used |= derived
        if used == set(_POOL):
            break
    assert used == set(_POOL), set(_POOL) - used
    definitions = []
    expectations = []
    accepted = 0
    for number, entries in enumerate(chosen):
        independent = grammar(entries, "C")
        written = "D.Nil"
        for entry in reversed(independent.lexicon):
            written = f'D.Cons(Item("{entry.word}", {_stack(entry.features)}), {written})'
        definitions.append(f"define lexicon{number}() : D.List[Entry] !{{}} =\n    return {written}\n")
        for length in range(1, 5):
            for sentence in product(tuple(entries), repeat=length):
                derivable = count_derivations(independent, sentence) > 0
                accepted += derivable
                answer = f'D.Some("{"".join(sentence)}")' if derivable else "D.None"
                expectations.append(
                    f"    expect replay(lexicon=lexicon{number}(), tokens={_words(sentence)}) == {answer}"
                )
    assert accepted
    source = tmp_path / "functions.qvr.md"
    lines = [
        "# The chain functions against an independent recognizer",
        "",
        "```qvr",
        "import std.data as D",
        "import mg.chains as M",
        "import mg.derivations as T",
        "import mg.recognizer as R",
        "open M",
        "open T",
        "",
        _REPLAY,
        *definitions,
        'test "the chain functions derive the strings that the independent recognizer derives" =',
        *expectations,
        "```",
    ]
    source.write_text("\n".join(lines) + "\n")
    report = run_paths([source], roots=(*_roots(), tmp_path))
    assert report.ok, [module.to_data() for module in report.modules]
    assert report.counts()["passed"] == 1

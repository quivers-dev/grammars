---
title: "Readings of the sources that the chart does not follow"
description: "Two places where the chart signatures refuse a derivation that a reading of their sources admits, each pinned by a test with a control."
---

In two places the [chart signatures](../chart.qvr.md) refuse a derivation that a reading of
their sources admits. The test of each pairs a string that both readings accept
with one that only the other reading accepts, so that the test fails if the
signatures adopt that reading. Four further tests concern coordination and
head movement, where the chart follows its source.

```qvr
import mg.chart as C
import mg.chart.spellout as Spellout
import mg.chart.attachment as Attachment
import std.semiring

object Word : FinSet 32
```

## Two departures

1. Covert movement after [Stabler (1997)](https://doi.org/10.1007/BFb0052152), as
   [Torr & Stabler (2016, §2.3.4)](https://aclanthology.org/W16-3301/) adopt
   it, moves features and not phonetic material, and the licensor determines
   whether a movement is overt. On one reading, a chain whose material
   has been placed can thus still move overtly, with nothing pronounced at the
   landing site. In the chart, an overt licensor always places the phrase that
   it attracts, and so a phrase whose material is already placed has nothing
   for it to do: after a weak licensor has checked a licensee of a chain, the
   chain is `fixed`, and `move_final` and `move_again` attract only `pending`
   chains. In *o w v x*, *w* checks the wh licensee of *x*
   covertly, and *o* cannot then check its topic licensee overtly. With the
   weak topic licensor of *p* in place of *o*, the string is accepted.
2. The optional licensor of Torr & Stabler (2016, footnote 33), printed
   ${+}F?$, attracts a licensee without checking it. The footnote introduces
   it for successive-cyclic wh movement, with the capital that §2.3.4 uses for
   overt licensors, and states no condition on how the chain is pronounced.
   We take its purpose to be to carry a phrase that is still to be pronounced
   through an intermediate position, and so the chart lets it attract what an
   overt licensor attracts. Neither `raise` nor
   `vacated` applies when the only such chain is `fixed`, and so *q k v y*,
   where *y* is pronounced in place and *k* is the optional licensor, is
   rejected. When *y* stays pending, *k* raises it and *r* lands it.

Coordination is not among the departures. Torr & Stabler (2016, §4.1) drop a
mover of the first conjunct when its features exactly match those of a mover
of the second. Their Appendix A lets the mover of the second conjunct be
pronounced in place and move covertly, which is their focus analysis of right
node raising, and it bars dropping a covertly moving element, which excludes
*Pete's sister, Jack likes Pete's sister and Mary hates*. The chart follows
both through [`CovertCoordination`](../chart/attachment.qvr.md#conjuncts).
*y e v and v*, with one wh phrase moved across the board, and *c v and v y*,
with right node raising, are accepted. *y e v y and v*, which has the structure
of the excluded sentence, and *c v y and v y* are rejected.

Nor is head movement. Torr & Stabler (2016, §2.3.3) keep the head string of
an expression separate from its dependent strings until the expression has
itself been merged as a dependent, and `merge_hm1` and `merge_hm2` of their
Figure 7 thus apply whatever arguments the head has taken. The chart
[keeps a head apart](../chart/attachment.qvr.md#the-domain-of-head-movement)
from the rest of its phrase until it is incorporated. *subj vt inc ob*, in
which the lower head has taken two arguments, is accepted, as are *vn in
subj*, in which it has checked a licensor, and *subj vi mid high* and *v0 mid
top*, in which a head that has incorporated a head is incorporated in turn.

The independent recognizer of `checks/_minimalist.py` follows the other
reading in each of the two cases and derives every string that the chart
rejects there, which `checks/test_mg_chart_counts.py` checks. On the strings
of coordination and head movement the recognizer and the chart agree. The grammar
`Readings` holds the entries, and its tests use the helpers `three_words` to `six_words`,
which report whether a string of that length is accepted.

```qvr
deduction Readings[W = std.semiring.Boolean] : Word -> Word [start=S]
    extends C.Structural, C.Transparent, C.Shortest, C.Movement, Spellout.Covert, Spellout.Cycles, Attachment.CovertCoordination, Attachment.CovertIncorporation
    rule requested_goal : |- goal_category(S)
    atoms D, V, Tns, Nom, Wh, Top, lexeme
    lexicon
        "x" : next(Cat(D), next(Lce(Wh), next(Lce(Top), end))) = lexeme
        "v" : next(Sel(D), next(Cat(V), end)) = lexeme
        "w" : next(Sel(V), next(Weak(Wh), next(Cat(Tns), end))) = lexeme
        "o" : next(Sel(Tns), next(Lic(Top), next(Cat(S), end))) = lexeme
        "p" : next(Sel(Tns), next(Weak(Top), next(Cat(S), end))) = lexeme
        "y" : next(Cat(D), next(Lce(Wh), end)) = lexeme
        "k" : next(Sel(V), next(Cycle(Wh), next(Cat(Tns), end))) = lexeme
        "q" : next(Sel(Tns), next(Weak(Wh), next(Cat(S), end))) = lexeme
        "r" : next(Sel(Tns), next(Lic(Wh), next(Cat(S), end))) = lexeme
        "and" : Conj(V) = lexeme
        "c" : next(Sel(V), next(Weak(Wh), next(Cat(S), end))) = lexeme
        "e" : next(Sel(V), next(Lic(Wh), next(Cat(S), end))) = lexeme
        "subj" : next(Cat(D), next(Lce(Nom), end)) = lexeme
        "ob" : next(Cat(D), end) = lexeme
        "vt" : next(Sel(D), next(Sel(D), next(Cat(V), end))) = lexeme
        "vi" : next(Sel(D), next(Cat(V), end)) = lexeme
        "dd" : next(Sel(D), next(Cat(D), end)) = lexeme
        "inc" : next(Sel(Prefix(V)), next(Lic(Nom), next(Cat(S), end))) = lexeme
        "enc" : next(Sel(Suffix(V)), next(Lic(Nom), next(Cat(S), end))) = lexeme
        "inw" : next(Sel(Prefix(V)), next(Weak(Wh), next(Cat(S), end))) = lexeme
        "enw" : next(Sel(Suffix(V)), next(Weak(Wh), next(Cat(S), end))) = lexeme
        "vn" : next(Sel(D), next(Lic(Nom), next(Cat(V), end))) = lexeme
        "in" : next(Sel(Prefix(V)), next(Cat(S), end)) = lexeme
        "mid" : next(Sel(Prefix(V)), next(Cat(Tns), end)) = lexeme
        "high" : next(Sel(Prefix(Tns)), next(Lic(Nom), next(Cat(S), end))) = lexeme
        "v0" : next(Cat(V), end) = lexeme
        "top" : next(Sel(Prefix(Tns)), next(Cat(S), end)) = lexeme

define admitted(rows : Readings.WeightedItems) : Bool !{} =
    case rows
        Readings.weighted_cons(_, weight, _) =>
            return weight
        _ =>
            return false

define three_words(a : String, b : String, c : String) : Bool !{} =
    let goals <- Readings.goals([a, b, c], Readings.weighted_nil)
    admitted(goals)

define four_words(a : String, b : String, c : String, d : String) : Bool !{} =
    let goals <- Readings.goals([a, b, c, d], Readings.weighted_nil)
    admitted(goals)

define five_words(a : String, b : String, c : String, d : String, e : String) : Bool !{} =
    let goals <- Readings.goals([a, b, c, d, e], Readings.weighted_nil)
    admitted(goals)

define six_words(a : String, b : String, c : String, d : String, e : String, f : String) : Bool !{} =
    let goals <- Readings.goals([a, b, c, d, e, f], Readings.weighted_nil)
    admitted(goals)

test "an overt licensor cannot check a chain after a weak one" [fuel=12000000] =
    expect four_words(a="p", b="w", c="v", d="x")
    expect not four_words(a="o", b="w", c="v", d="x")

test "an optional licensor neither raises nor deletes itself for a chain whose pronunciation is fixed" [fuel=12000000] =
    expect four_words(a="y", b="r", c="k", d="v")
    expect not four_words(a="q", b="k", c="v", d="y")

test "one phrase fills the gap of the first conjunct from either side of the coordination" [fuel=30000000] =
    expect five_words(a="y", b="e", c="v", d="and", e="v")
    expect five_words(a="c", b="v", c="and", d="v", e="y")

test "no mover pronounced in place in the first conjunct is dropped" [fuel=30000000] =
    expect not six_words(a="y", b="e", c="v", d="y", e="and", f="v")
    expect not six_words(a="c", b="v", c="y", d="and", e="v", f="y")

test "a head incorporates with its arguments, in place or moving" [fuel=12000000] =
    expect four_words(a="subj", b="vi", c="inc", d="dd")
    expect three_words(a="subj", b="vi", c="inc")
    expect three_words(a="subj", b="enc", c="vi")
    expect three_words(a="v", b="inw", c="y")
    expect three_words(a="enw", b="v", c="y")
    expect four_words(a="subj", b="vt", c="inc", d="ob")
    expect not four_words(a="subj", b="vt", c="ob", d="inc")

test "a head that has incorporated a head or checked a licensor is incorporated in turn" [fuel=12000000] =
    expect three_words(a="v0", b="mid", c="top")
    expect four_words(a="subj", b="vi", c="mid", d="high")
    expect three_words(a="vn", b="in", c="subj")
```

## References

- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

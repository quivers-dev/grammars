---
title: "Heads kept apart from their phrase"
description: "Counts the derivations of strings in which a head is incorporated after further steps of Merge and Move."
---

A head can be incorporated after it has taken several arguments, checked a
licensor, or hosted an adjunct, and a chart must then keep the head apart from
the rest of its phrase through each of those steps. The
[rules of head movement](../chart/attachment.qvr.md#the-domain-of-head-movement)
do so, and this example counts the derivations of strings that depend on
them. The counts are those of the three small grammars below and illustrate
the use of the signatures.

The grammar `Detached` has no marks. Its verbs differ in the arguments they
take and the licensors they bear, and its incorporating heads differ in their
affix and in the side of their selector: *in* is `Sel(Prefix(V))`, *sfx* is
`Sel(Suffix(V))`, *inl* is `LeftSel(Prefix(V))`, and *inr* is
`RightSel(Prefix(V))`. `MarkedHeads` extends
[`MarkedHeadMovement`](../chart/subcategories.qvr.md) and `Incorporation`, and
its incorporating selectors bear requirements or variables. `Attached`
extends `CovertHeadMovement` and `MarkedHeadMovement` without `Incorporation`
or `CovertIncorporation`, and so it lacks the fact `enabled(heads)`.

The six tests check the following.

1. A head is incorporated after further steps. In *vn in subj*, the verb has
   taken its argument and checked the nominative licensee. The mover lands in
   the part of the phrase that the head leaves behind, which follows the two
   heads, and so *subj vn in* has no derivation. In *subj vt inc ob*, the verb has taken two
   arguments, and the string has two derivations.
2. Without the fact there is no head movement. `Attached` derives *above vi
   ob* and *over vx pl*, whose higher heads select without incorporating, and
   it derives neither *vi in ob* nor *vx ts pl*.
3. An adjunct stays with what the head leaves behind. *vi in al ob* and *vi in
   ob ar* have one derivation each, and *al vi in ob* has none.
4. The material left behind stands on the side of the selection. With
   `LeftSel`, *ob vi inl* is derived and *vi inl ob* is not, and with `Sel`
   on a lexical head, *vi in ob* is derived. When the union of two heads is
   incorporated in turn, the side is that of the last selector: *vi midl top
   ob* is derived and *ob vi midl top* is not.
5. A coordinator heads its phrase and is incorporated from it. *and in v0 vi
   ob* has one derivation, and *v0 in and vi ob* has none.
6. A selector tests the marks of the head that it incorporates and copies
   them to its variables. *vx ts pl* is derived and *vx ts sg* is not, since
   *ts* requires the plural property that the verb receives from its argument,
   and in *vx mx cs pl* the variable of *mx* passes that property on to *cs*.

```qvr
import mg.chart as C
import mg.chart.attachment as Attachment
import mg.chart.spellout as Spellout
import mg.chart.subcategories as Sub
import std.semiring

object Word : FinSet 48
object Count : Real 1

deduction Detached[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends C.Flexible, C.Transparent, C.Shortest, C.Movement, Spellout.Covert, Spellout.Cycles, Spellout.Rightward, Attachment.AdjunctIsland, Attachment.Hypotheses, Attachment.CovertCoordination, Attachment.CovertIncorporation
    rule requested_goal : |- goal_category(S)
    atoms D, V, Tns, Nom, Wh, lexeme
    lexicon
        "subj" : next(Cat(D), next(Lce(Nom), end)) = lexeme
        "y" : next(Cat(D), next(Lce(Wh), end)) = lexeme
        "ob" : next(Cat(D), end) = lexeme
        "dd" : next(Sel(D), next(Cat(D), end)) = lexeme
        "vi" : next(Sel(D), next(Cat(V), end)) = lexeme
        "vt" : next(Sel(D), next(Sel(D), next(Cat(V), end))) = lexeme
        "vn" : next(Sel(D), next(Lic(Nom), next(Cat(V), end))) = lexeme
        "vnt" : next(Sel(D), next(Sel(D), next(Lic(Nom), next(Cat(V), end)))) = lexeme
        "in" : next(Sel(Prefix(V)), next(Cat(S), end)) = lexeme
        "inc" : next(Sel(Prefix(V)), next(Lic(Nom), next(Cat(S), end))) = lexeme
        "inw" : next(Sel(Prefix(V)), next(Weak(Wh), next(Cat(S), end))) = lexeme
        "sfx" : next(Sel(Suffix(V)), next(Cat(S), end)) = lexeme
        "e" : next(Sel(V), next(Lic(Wh), next(Cat(S), end))) = lexeme
        "t" : next(Sel(V), next(Cat(S), end)) = lexeme
        "mid" : next(Sel(Prefix(V)), next(Cat(Tns), end)) = lexeme
        "msp" : next(Sel(Prefix(V)), next(Lic(Nom), next(Cat(Tns), end))) = lexeme
        "top" : next(Sel(Prefix(Tns)), next(Cat(S), end)) = lexeme
        "v0" : next(Cat(V), end) = lexeme
        "k" : next(Cat(D), end) = lexeme
        "vrl" : next(RightSel(D), next(LeftSel(D), next(Cat(V), end))) = lexeme
        "vrr" : next(RightSel(D), next(RightSel(D), next(Cat(V), end))) = lexeme
        "vlr" : next(LeftSel(D), next(RightSel(D), next(Cat(V), end))) = lexeme
        "vc" : next(Sel(D), next(Cycle(Wh), next(Cat(V), end))) = lexeme
        "ino" : next(Sel(Prefix(V)), next(Lic(Wh), next(Cat(S), end))) = lexeme
        "vw" : next(Sel(D), next(Weak(Wh), next(Cat(V), end))) = lexeme
        "al" : next(AdjLeft(V), end) = lexeme
        "ar" : next(AdjRight(V), end) = lexeme
        "am" : next(AdjLeft(V), next(Lce(Wh), end)) = lexeme
        "gv" : next(Gap(D, next(Lce(Wh), end)), next(Cat(V), end)) = lexeme
        "gn" : next(Gap(D, next(Lce(Nom), end)), next(Lic(Nom), next(Cat(V), end))) = lexeme
        "gc" : next(Gap(D, next(Lce(Nom), next(Lce(Wh), end))), next(Lic(Nom), next(Cat(V), end))) = lexeme
        "yy" : next(Cat(D), next(Lce(Nom), next(Lce(Wh), end))) = lexeme
        "yp" : next(Cat(D), next(Lce(Post(V)), end)) = lexeme
        "and" : Conj(V) = lexeme
        "inl" : next(LeftSel(Prefix(V)), next(Cat(S), end)) = lexeme
        "sfl" : next(LeftSel(Suffix(V)), next(Cat(S), end)) = lexeme
        "midl" : next(LeftSel(Prefix(V)), next(Cat(Tns), end)) = lexeme
        "inr" : next(RightSel(Prefix(V)), next(Cat(S), end)) = lexeme

deduction MarkedHeads[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends C.Structural, C.Transparent, C.Shortest, C.Movement, Sub.MarkedHeadMovement, Attachment.Incorporation
    rule requested_goal : |- goal_category(S)
    atoms D, V, Tns, Case, Foc, nom, acc, sg3, pl3, pres, past, wh, x, lexeme
    lexicon
        "he" : next(Marked(Cat(D), bare), next(Marked(Lce(Case), mark(property(nom), mark(property(sg3), bare))), end)) = lexeme
        "him" : next(Marked(Cat(D), bare), next(Marked(Lce(Case), mark(property(acc), mark(property(sg3), bare))), end)) = lexeme
        "sg" : next(Marked(Cat(D), mark(property(sg3), bare)), end) = lexeme
        "pl" : next(Marked(Cat(D), mark(property(pl3), bare)), end) = lexeme
        "it" : next(Marked(Cat(D), bare), end) = lexeme
        "helps" : next(Marked(Sel(D), bare), next(Marked(Lic(Case), mark(require(present(acc)), bare)), next(Marked(Cat(V), mark(property(pres), bare)), end))) = lexeme
        "tr" : next(Marked(Sel(D), bare), next(Marked(Lic(Case), mark(require(present(acc)), bare)), next(Marked(Sel(D), bare), next(Marked(Cat(V), mark(property(pres), bare)), end)))) = lexeme
        "vx" : next(Marked(Sel(D), mark(variable(x), bare)), next(Marked(Cat(V), mark(property(pres), mark(variable(x), bare))), end)) = lexeme
        "vf" : next(Marked(Sel(D), bare), next(Marked(Cat(V), mark(property(pres), bare)), next(Marked(Lce(Foc), mark(property(wh), bare)), end))) = lexeme
        "v1" : next(Marked(Cat(V), mark(property(pres), bare)), end) = lexeme
        "tp" : next(Marked(Sel(Prefix(V)), mark(require(present(pres)), bare)), next(Marked(Cat(S), bare), end)) = lexeme
        "tq" : next(Marked(Sel(Prefix(V)), mark(require(present(past)), bare)), next(Marked(Cat(S), bare), end)) = lexeme
        "ts" : next(Marked(Sel(Prefix(V)), mark(require(present(pl3)), bare)), next(Marked(Cat(S), bare), end)) = lexeme
        "sfs" : next(Marked(Sel(Suffix(V)), mark(require(present(pl3)), bare)), next(Marked(Cat(S), bare), end)) = lexeme
        "tn" : next(Marked(Sel(Prefix(V)), mark(require(present(pres)), bare)), next(Marked(Lic(Case), mark(require(present(nom)), bare)), next(Marked(Cat(S), bare), end))) = lexeme
        "tf" : next(Marked(Sel(Prefix(V)), bare), next(Marked(Lic(Foc), mark(require(present(wh)), bare)), next(Marked(Cat(S), bare), end))) = lexeme
        "mx" : next(Marked(Sel(Prefix(V)), mark(variable(x), bare)), next(Marked(Cat(Tns), mark(variable(x), bare)), end)) = lexeme
        "cs" : next(Marked(Sel(Prefix(Tns)), mark(require(present(pl3)), bare)), next(Marked(Cat(S), bare), end)) = lexeme
        "vb" : next(Marked(Cat(V), mark(property(pres), bare)), next(Marked(Lce(Foc), mark(property(wh), bare)), end)) = lexeme

# Both kinds of head movement without the fact that turns their rules on.
deduction Attached[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends C.Flexible, C.Transparent, C.Shortest, C.Movement, Spellout.Covert, Attachment.CovertHeadMovement, Sub.MarkedHeadMovement
    rule requested_goal : |- goal_category(S)
    atoms D, V, pl3, pres, x, lexeme
    lexicon
        "ob" : next(Cat(D), end) = lexeme
        "vi" : next(Sel(D), next(Cat(V), end)) = lexeme
        "in" : next(Sel(Prefix(V)), next(Cat(S), end)) = lexeme
        "above" : next(Sel(V), next(Cat(S), end)) = lexeme
        "pl" : next(Marked(Cat(D), mark(property(pl3), bare)), end) = lexeme
        "vx" : next(Marked(Sel(D), mark(variable(x), bare)), next(Marked(Cat(V), mark(property(pres), mark(variable(x), bare))), end)) = lexeme
        "ts" : next(Marked(Sel(Prefix(V)), mark(require(present(pl3)), bare)), next(Marked(Cat(S), bare), end)) = lexeme
        "over" : next(Marked(Sel(V), mark(require(present(pl3)), bare)), next(Marked(Cat(S), bare), end)) = lexeme

program detached_count : Word -> Count
    let chart = parse(Detached, sentence)
    score count = chart.goal_weight()
    return count

program attached_count : Word -> Count
    let chart = parse(Attached, sentence)
    score count = chart.goal_weight()
    return count

program marked_count : Word -> Count
    let chart = parse(MarkedHeads, sentence)
    score count = chart.goal_weight()
    return count

test "a head is incorporated after it has taken two arguments or checked a licensor" [numbers=float64, fuel=30000000] =
    expect detached_count(sentence=["vn", "in", "subj"]) == 1 within 1e-9
    expect detached_count(sentence=["subj", "vt", "inc", "ob"]) == 2 within 1e-9
    expect detached_count(sentence=["subj", "vn", "in"]) == 0 within 1e-9

test "without the fact that enables it there is no head movement" [numbers=float64, fuel=30000000] =
    expect attached_count(sentence=["above", "vi", "ob"]) == 1 within 1e-9
    expect attached_count(sentence=["over", "vx", "pl"]) == 1 within 1e-9
    expect attached_count(sentence=["vi", "in", "ob"]) == 0 within 1e-9
    expect attached_count(sentence=["vx", "ts", "pl"]) == 0 within 1e-9

test "an adjunct stays with what the head leaves behind" [numbers=float64, fuel=30000000] =
    expect detached_count(sentence=["vi", "in", "al", "ob"]) == 1 within 1e-9
    expect detached_count(sentence=["vi", "in", "ob", "ar"]) == 1 within 1e-9
    expect detached_count(sentence=["al", "vi", "in", "ob"]) == 0 within 1e-9

test "the material left behind is on the side of the selection" [numbers=float64, fuel=30000000] =
    expect detached_count(sentence=["ob", "vi", "inl"]) == 1 within 1e-9
    expect detached_count(sentence=["vi", "inl", "ob"]) == 0 within 1e-9
    expect detached_count(sentence=["vi", "in", "ob"]) == 1 within 1e-9
    expect detached_count(sentence=["vi", "midl", "top", "ob"]) == 1 within 1e-9
    expect detached_count(sentence=["ob", "vi", "midl", "top"]) == 0 within 1e-9

test "a coordinator heads its phrase and is incorporated from it" [numbers=float64, fuel=30000000] =
    expect detached_count(sentence=["and", "in", "v0", "vi", "ob"]) == 1 within 1e-9
    expect detached_count(sentence=["v0", "in", "and", "vi", "ob"]) == 0 within 1e-9

test "a selector tests the marks of the head that it incorporates and copies them" [numbers=float64, fuel=30000000] =
    expect marked_count(sentence=["vx", "ts", "pl"]) == 1 within 1e-9
    expect marked_count(sentence=["vx", "ts", "sg"]) == 0 within 1e-9
    expect marked_count(sentence=["vx", "mx", "cs", "pl"]) == 1 within 1e-9
```

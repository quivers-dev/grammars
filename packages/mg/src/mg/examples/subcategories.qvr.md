---
title: "Case and agreement in a chart"
description: "Torr's he helps him in a chart with subcategorized features: an object case requirement at selection, and a subject agreement requirement that reaches tense through variables."
---

A chart grammar with [subcategories](../chart/subcategories.qvr.md) checks case
and agreement where Torr's analysis checks them and nowhere else. This example
counts the derivations of *he helps him* and of the strings in which one
requirement fails. The tests check the strings they list.

The fence below imports the signatures and declares the vocabulary object
`Word` and the object `Count` in which a count is returned.

```qvr
import mg.chart as C
import mg.chart.subcategories as Sub
import std.semiring

object Word : FinSet 9
object Count : Real 1
```

## The grammar

The lexicon follows
[Torr (2018, §3)](https://doi.org/10.18653/v1/P18-1055). The verb requires an
accusative complement and bears the requirement $+\mathrm{3SG}$ (for *helps*)
or $-\mathrm{3SG}$ (for *help*) and the property $\mathrm{PRES}$ on its
category. The transitive head *trans* selects the verb phrase and a subject,
and the variable $x$ on its selector and on its category passes the verb's
marks to its category. Tense, *pres*, requires $\mathrm{PRES}$ of the phrase
it selects, and the variable $x$ passes that phrase's marks, the agreement
requirement among them, to its case licensor and its category. Its licensor
thus requires of the subject's case licensee both $\mathrm{NOM}$ and the
verb's agreement value. The declarative head *decl* selects the tense phrase.
In Torr's lexicon *trans*, *pres*, and *decl* are silent and the verb raises to
*trans*; here they are pronounced and the verb stays in place, so that the
order of the words shows the structure:

$$
\textit{decl} :: t\{x\}{=}\ s\{\mathrm{DECL}.x\}
\quad
\textit{pres} :: \mathit{lv}\{{+}\mathrm{PRES}.x\}{=}\ {+}\mathit{case}\{{+}\mathrm{NOM}.x\}\ t\{\mathrm{FIN}.x\}
\quad
\textit{trans} :: v\{x\}{=}\ {=}d\ \mathit{lv}\{x\}
$$

A pronoun has two entries, one with the case licensee that a subject checks
by moving to tense, and one, an object, whose category bears its case. The
grammar has the order of selection `Structural` and the Shortest Move
Constraint.

```qvr
deduction Agreement[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends C.Structural, C.Transparent, C.Shortest, C.Movement, Sub.Percolation
    rule requested_goal : |- goal_category(S)
    atoms D, V, Lv, Tense, Case, nom, acc, sg3, pl3, pres, fin, decl, x, word
    lexicon
        "he" : next(Marked(Cat(D), bare), next(Marked(Lce(Case), mark(property(nom), mark(property(sg3), bare))), end)) = word
        "he" : next(Marked(Cat(D), mark(property(nom), mark(property(sg3), bare))), end) = word
        "him" : next(Marked(Cat(D), bare), next(Marked(Lce(Case), mark(property(acc), mark(property(sg3), bare))), end)) = word
        "him" : next(Marked(Cat(D), mark(property(acc), mark(property(sg3), bare))), end) = word
        "they" : next(Marked(Cat(D), bare), next(Marked(Lce(Case), mark(property(nom), mark(property(pl3), bare))), end)) = word
        "they" : next(Marked(Cat(D), mark(property(nom), mark(property(pl3), bare))), end) = word
        "helps" : next(Marked(Sel(D), mark(require(present(acc)), bare)), next(Marked(Cat(V), mark(require(present(sg3)), mark(property(pres), bare))), end)) = word
        "help" : next(Marked(Sel(D), mark(require(present(acc)), bare)), next(Marked(Cat(V), mark(require(absent(sg3)), mark(property(pres), bare))), end)) = word
        "trans" : next(Marked(Sel(V), mark(variable(x), bare)), next(Marked(Sel(D), bare), next(Marked(Cat(Lv), mark(variable(x), bare)), end))) = word
        "pres" : next(Marked(Sel(Lv), mark(require(present(pres)), mark(variable(x), bare))), next(Marked(Lic(Case), mark(require(present(nom)), mark(variable(x), bare))), next(Marked(Cat(Tense), mark(property(fin), mark(variable(x), bare))), end))) = word
        "decl" : next(Marked(Sel(Tense), mark(variable(x), bare)), next(Marked(Cat(S), mark(property(decl), mark(variable(x), bare))), end)) = word

program agreement : Word -> Count
    let chart = parse(Agreement, sentence)
    score count = chart.goal_weight()
    return count
```

## Case at selection and agreement at tense

*Decl he pres trans helps him* has one derivation. Exchanging the pronouns
leaves no derivation, since the object *he* is not accusative and the subject
*him* is not nominative, and an accusative subject alone fails as well. The
agreement requirement $+\mathrm{3SG}$ of *helps* is checked only at tense, two
heads above the verb, and so *they* fails it there; *help*, whose requirement
$-\mathrm{3SG}$ holds of *they* and fails of *he*, reverses both outcomes.

```qvr
test "the verb's case requirement holds at selection and its agreement requirement at tense" [numbers=float64, fuel=60000000] =
    expect agreement(sentence=["decl", "he", "pres", "trans", "helps", "him"]) == 1 within 1e-9
    expect agreement(sentence=["decl", "him", "pres", "trans", "helps", "he"]) == 0 within 1e-9
    expect agreement(sentence=["decl", "him", "pres", "trans", "helps", "him"]) == 0 within 1e-9
    expect agreement(sentence=["decl", "they", "pres", "trans", "helps", "him"]) == 0 within 1e-9
    expect agreement(sentence=["decl", "they", "pres", "trans", "help", "him"]) == 1 within 1e-9
    expect agreement(sentence=["decl", "he", "pres", "trans", "help", "him"]) == 0 within 1e-9
```

## References

- Torr, J. (2018). Constraining MGbank: Agreement, l-selection and supertagging in Minimalist Grammars. *Proceedings of the 56th Annual Meeting of the Association for Computational Linguistics (Volume 1: Long Papers)*, 590–600. [doi:10.18653/v1/P18-1055](https://doi.org/10.18653/v1/P18-1055)

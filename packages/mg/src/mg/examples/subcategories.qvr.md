---
title: "Case and agreement in a chart"
description: "Torr's he helps him in a chart with subcategorized features: an accusative requirement at the verb's case licensor, and a subject agreement requirement that reaches tense through variables."
---

A chart grammar with [subcategories](../chart/subcategories.qvr.md) checks case
and agreement where Torr's analysis checks them and nowhere else. This example
counts the derivations of *he helps him*, which it pronounces as *decl he pres
trans him helps*, and of the strings in which one requirement fails. The tests below check the four strings named on this
page, and a separate check in `checks/test_mg_chart_counts.py` compares every
ordering of their words with an independent recognizer.

`Word` indexes the vocabulary, and `Count` holds the number of derivations.

```qvr
import mg.chart as C
import mg.chart.subcategories as Sub
import std.semiring

object Word : FinSet 9
object Count : Real 1
```

## The grammar

The lexicon follows
[Torr (2018, §§3.1–3.3)](https://doi.org/10.18653/v1/P18-1055). Torr's verb is
$\textit{helps} :: d{=}\ {+}\mathit{case}\{{+}\mathrm{ACC}\}\ v\{{+}\mathrm{3SG}.\mathrm{PRES}\}$.
It selects its object and then attracts the object's case licensee to its own
case licensor, which requires $\mathrm{ACC}$. Its category bears the agreement
requirement $+\mathrm{3SG}$ and the property $\mathrm{PRES}$, and in his
Figure 4 the property $\mathrm{TRANS}$ as well. A present-tense verb that is
not third person singular bears $-\mathrm{3SG}$ (his footnote 15), as *help*
does here. The transitive head *trans* requires $\mathrm{TRANS}$ of the verb
phrase it selects and then selects a subject, and the variable $x$ on its
selector and on its category passes the verb's marks to its category. Tense,
*pres*, requires $\mathrm{PRES}$ of the phrase it selects, and the variable
$x$ passes that phrase's marks, the agreement requirement among them, to its
case licensor and its category. Its licensor thus requires of the subject's
case licensee both $\mathrm{NOM}$ and the verb's agreement value. The
declarative head *decl* selects the tense phrase:

$$
\textit{decl} :: t\{x\}{=}\ s\{\mathrm{DECL}.x\}
\quad
\textit{pres} :: \mathit{lv}\{{+}\mathrm{PRES}.x\}{=}\ {+}\mathit{case}\{{+}\mathrm{NOM}.x\}\ t\{\mathrm{FIN}.x\}
\quad
\textit{trans} :: v\{{+}\mathrm{TRANS}.x\}{=}\ {=}d\ \mathit{lv}\{x\}
$$

A pronoun has one entry, a category followed by a case licensee that bears
its case and agreement properties, as in Torr's
$\textit{him} :: d\ {-}\mathit{case}\{\mathrm{ACC}.\mathrm{3SG}\}$.

In Torr's lexicon *trans*, *pres*, and *decl* are silent, the verb raises to
*trans*, which gives the order *helps him*, and the clause has the category
$c$. Here the three heads are pronounced, the verb stays in place, and the
start category is $S$. The object moves to the verb's case licensor and thus
precedes the verb, so the sentence is *decl he pres trans him helps*. The
grammar has the order of selection `Structural` and the Shortest Move
Constraint.

```qvr
deduction Agreement[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends C.Structural, C.Transparent, C.Shortest, C.Movement, Sub.Percolation
    rule requested_goal : |- goal_category(S)
    atoms D, V, Lv, Tense, Case, nom, acc, sg3, pl3, pres, transitive, fin, decl, x, word
    lexicon
        "he" : next(Marked(Cat(D), bare), next(Marked(Lce(Case), mark(property(nom), mark(property(sg3), bare))), end)) = word
        "him" : next(Marked(Cat(D), bare), next(Marked(Lce(Case), mark(property(acc), mark(property(sg3), bare))), end)) = word
        "they" : next(Marked(Cat(D), bare), next(Marked(Lce(Case), mark(property(nom), mark(property(pl3), bare))), end)) = word
        "helps" : next(Marked(Sel(D), bare), next(Marked(Lic(Case), mark(require(present(acc)), bare)), next(Marked(Cat(V), mark(require(present(sg3)), mark(property(pres), mark(property(transitive), bare)))), end))) = word
        "help" : next(Marked(Sel(D), bare), next(Marked(Lic(Case), mark(require(present(acc)), bare)), next(Marked(Cat(V), mark(require(absent(sg3)), mark(property(pres), mark(property(transitive), bare)))), end))) = word
        "trans" : next(Marked(Sel(V), mark(require(present(transitive)), mark(variable(x), bare))), next(Marked(Sel(D), bare), next(Marked(Cat(Lv), mark(variable(x), bare)), end))) = word
        "pres" : next(Marked(Sel(Lv), mark(require(present(pres)), mark(variable(x), bare))), next(Marked(Lic(Case), mark(require(present(nom)), mark(variable(x), bare))), next(Marked(Cat(Tense), mark(property(fin), mark(variable(x), bare))), end))) = word
        "decl" : next(Marked(Sel(Tense), mark(variable(x), bare)), next(Marked(Cat(S), mark(property(decl), mark(variable(x), bare))), end)) = word

program agreement : Word -> Count
    let chart = parse(Agreement, sentence)
    score count = chart.goal_weight()
    return count
```

## Case at two licensors and agreement at tense

Each of the four tests checks one sentence. *Decl he pres trans him helps* has
one derivation, in which *him* checks its case at the licensor of the verb and
*he* at that of tense. Exchanging the pronouns leaves no derivation: the step
at the verb's case licensor fails, since *he* is not accusative. The agreement
requirement $+\mathrm{3SG}$ of *helps* is checked only at tense, two heads
above the verb, and so *they* fails it there. *Help*, whose requirement
$-\mathrm{3SG}$ holds of *they*, has one derivation with that subject.

```qvr
test "a clause whose requirements all hold has one derivation" [numbers=float64, fuel=60000000] =
    expect agreement(sentence=["decl", "he", "pres", "trans", "him", "helps"]) == 1 within 1e-9

test "each case licensor requires its own case" [numbers=float64, fuel=60000000] =
    expect agreement(sentence=["decl", "him", "pres", "trans", "he", "helps"]) == 0 within 1e-9

test "the agreement requirement of the verb fails at tense" [numbers=float64, fuel=60000000] =
    expect agreement(sentence=["decl", "they", "pres", "trans", "him", "helps"]) == 0 within 1e-9

test "a verb that excludes a third person singular subject accepts a plural one" [numbers=float64, fuel=60000000] =
    expect agreement(sentence=["decl", "they", "pres", "trans", "him", "help"]) == 1 within 1e-9
```

## References

- Torr, J. (2018). Constraining MGbank: Agreement, l-selection and supertagging in Minimalist Grammars. *Proceedings of the 56th Annual Meeting of the Association for Computational Linguistics (Volume 1: Long Papers)*, 590–600. [doi:10.18653/v1/P18-1055](https://doi.org/10.18653/v1/P18-1055)

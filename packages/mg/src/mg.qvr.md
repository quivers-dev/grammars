---
title: "Minimalist grammars"
description: "The formalism, the feature notation shared by the chart signatures, and a generator of typed slots for licensees."
---

In a minimalist grammar, everything particular to a language is stated in its lexicon. A [minimalist grammar](https://en.wikipedia.org/wiki/Minimalist_grammar) (MG;
[Stabler, 1997](https://doi.org/10.1007/BFb0052152)) derives sentences from lexical items
that pair a pronunciation with an ordered sequence of features and with two
operations, Merge and Move, that are the same for every grammar and check
those features one at a time. What a phrase combines with, where it moves, and
where it is pronounced all follow from the order of the features on the items
it contains.

The `mg` package states these operations three ways, each suited to a different
use: (i) as rules of a [deduction system](https://quivers.dev/guides/deduction/)
over positions in an input, which a chart parser can run under any
[semiring](https://quivers.dev/reference/qvr/semirings/); (ii) as functions on
expressions, which apply one rule at a time and return `D.None` when a
condition on that rule fails, and which carry the pronounced string of each
phrase, since a rule of a deduction can locate a phrase in the input but cannot
build a string by concatenation; and (iii) as an interpreter and a recognizer for
explicit derivation trees over a finite lexicon. This module declares the
feature notation that every chart grammar shares and a generator of typed
slots for movers. The next two sections state the formalism and say where the
rest of the package states each of the three.

## The formalism

Let $B$ be a finite set of base features such as $d$, $v$, and $\mathit{wh}$.
A lexical item bears a sequence of features drawn from four kinds: a category
$f$, a selector ${=}f$ that Merge checks against a category, a licensor ${+}f$
that Move checks against a licensee, and a licensee ${-}f$. In the item

$$
\textit{who} :: d\ {-}\mathit{wh},
$$

the category $d$ lets a verb select *who*, and the licensee ${-}\mathit{wh}$
requires the resulting phrase to move to the specifier of a head that bears
${+}\mathit{wh}$. A derivation *converges* when the start category is the only
feature that remains unchecked on the head and no phrase is still waiting to
move.

The package relies on two results about this formalism. First, a derived
expression need not be a tree. Since later steps see only the features of its
head and of the phrases that still have to move, an expression can be
represented as a tuple of *chains*, each a string paired with its unchecked
features ([Stabler & Keenan, 2003](https://doi.org/10.1016/S0304-3975(01)00351-6)).
[`mg.chains`](mg/chains.qvr.md) defines such tuples, and
[`mg.operations`](mg/operations.qvr.md) states Merge and Move over them.

Second, when the Shortest Move Constraint bounds the number of chains, the
string languages of MGs are exactly those of the multiple context-free grammars
of [Seki, Matsumura, Fujii, & Kasami (1991)](https://doi.org/10.1016/0304-3975(91)90374-B)
([Michaelis, 2001a](https://doi.org/10.1007/3-540-45738-0_11),
[Michaelis, 2001b](https://doi.org/10.1007/3-540-48199-0_14);
[Harkema, 2001](https://doi.org/10.1007/3-540-48199-0_12)). MGs are thus
[mildly context-sensitive](https://en.wikipedia.org/wiki/Mildly_context-sensitive_grammar_formalism),
and they can be recognized in polynomial time by a chart parser whose items
record one interval per chain
([Harkema, 2000](https://aclanthology.org/2000.iwpt-1.13/)). The chart of
[`mg.chart`](mg/chart.qvr.md) is of that kind. The package cites these results
and does not prove them.

## Choosing a module

The modules are grouped by the three statements of Merge and Move.

The chart statement is in [`mg.chart`](mg/chart.qvr.md), whose rules apply
Merge and Move over a store that holds any number of movers, bounded by the
Shortest Move Constraint, with signatures for selection order and specifier
islands. The signatures range over input positions and can be weighted in any
[semiring](https://quivers.dev/reference/qvr/semirings/). [`mg.chart.spellout`](mg/chart/spellout.qvr.md) adds covert,
rightward, and successive-cyclic movement, and
[`mg.chart.attachment`](mg/chart/attachment.qvr.md) adds adjunction,
coordination, head movement, and slash features.
[`mg.chart.ordered`](mg/chart/ordered.qvr.md) adds ordered adjunction,
[`mg.chart.subcategories`](mg/chart/subcategories.qvr.md) subcategorized
features, [`mg.chart.secondary`](mg/chart/secondary.qvr.md) Third Merge, and
[`mg.chart.persistence`](mg/chart/persistence.qvr.md) persistent features. The
[worked grammars](mg/examples/charts.qvr.md) extend a signature with a lexicon,
a local rule, or a different semiring.

The statement over chains starts from [`mg.chains`](mg/chains.qvr.md), which
defines features and expressions and collects the choices among published
variants of the formalism in a `Rules` record,
[`mg.locality`](mg/locality.qvr.md),
which defines the conditions on stores, and
[`mg.operations`](mg/operations.qvr.md), which defines the functions `merge`
and `move_at`. [`mg.selection`](mg/selection.qvr.md) adds agreement and lexical
selection, [`mg.adjunction`](mg/adjunction.qvr.md) ordered and unordered
adjunction, [`mg.coordination`](mg/coordination.qvr.md) across-the-board
movement, [`mg.hypotheses`](mg/hypotheses.qvr.md) missing expressions, and
[`mg.third`](mg/third.qvr.md) a third structure-building operation. With
[`mg.notation`](mg/notation.qvr.md), a feature sequence can be written as
`[| ="d" +"wh" "c" |]` as well as with constructors.

The statement over derivations is in
[`mg.derivations`](mg/derivations.qvr.md), which checks an explicit proof
against a lexicon, projects it to a shared tree that can be inspected and
aligned with an input, and interprets a checked proof with a semantics that
the caller provides, and in [`mg.recognizer`](mg/recognizer.qvr.md), which
finds a checked proof of a token list with the chart rules on a lexicon given
at run time. [`mg.memory`](mg/memory.qvr.md) locates the leaves of a proof in
the string, computes the order in which a top-down parser visits its nodes,
and reports the tenure and size measures of the memory that the parser would
need to build it
([Graf, Monette, & Zhang, 2017](https://doi.org/10.15398/jlm.v5i1.157)), and [`mg.dependencies`](mg/dependencies.qvr.md) interprets
dependency trees with persistent features.

A client makes three kinds of choice. The first is the `Rules` record or, in a
chart, the signatures that the grammar extends, which fix the order of
selection, the bound on competing movers, and the extraction policy. The
second is the lexicon, and the third is the semiring for the weights of a
chart.

A chart grammar is a deduction that extends one of the signatures, adds
lexical entries, declares its goal category with a `goal_category` fact, and
provides a semiring. An entry pairs a word with a feature sequence, written
with constructors or in the [feature notation](mg/notation.qvr.md):
`[| ="d" +"wh" "c" |]`, for instance, describes a head that selects a `d`,
attracts a wh phrase, and projects a `c`.

The [movement example](mg/examples/movement.qvr.md) develops a grammar of this
kind and counts its derivations, and the
[chart examples](mg/examples/charts.qvr.md) extend the signatures with
remnant movement, covert movement, and coordination. To work with individual
steps without a chart, call `merge` and `move` from
[`mg.operations`](mg/operations.qvr.md) directly, as the
[minimal pairs](mg/examples/conformance.qvr.md) do, or write a proof and check
it with [`realize`](mg/derivations.qvr.md#one-grammar-for-the-entire-tree).

The module's one import is the `grammar` package, whose `Chart` signature the
feature signature [below](#features-in-the-chart) extends.

```qvr
import grammar as G
```

## A typed inventory of movers

A grammar that keeps at most one mover per licensee in its store still
distinguishes the movers by kind: a phrase waiting to check case is not interchangeable with one
waiting to check wh. The
[meta-level definition](https://quivers.dev/reference/qvr/meta-and-deriving/)
`declare` takes a sequence of licensee names and returns one declaration per
name, followed by a declaration of the entire store. For each name it
generates a type with two constructors, one for an empty slot and one for a
slot that records the two integer endpoints of a constituent. For the name
`Wh`, these are `EmptyWh` and `CarryWh(i, j)` of type `SlotWh`. The last
declaration is the type `Movers`, whose single constructor `Slots` takes one
slot of each type in the order of the names.

The licensee names must be distinct, since each is the suffix of its type and
of its constructors. `declare` therefore refuses a sequence in which a name
occurs twice, and the splice fails with the message "a licensee name occurs
twice" before any declaration is made. With the generated types, a computation
can refer to a particular mover without further arguments on the chart rules,
as the [introductory grammar](mg/examples/movement.qvr.md) does.

`declare` makes one fold over the inventory. At each name, `prepend` adds
the declaration of the slot type to the front of one sequence and the type
itself to the front of another, so the declarations occur in the order of
the argument types of `Slots`, which is the order of the names. The fold
also keeps the names it has passed and records whether any name recurs among
those that follow it, and `declare` consults that record before it returns a
declaration.

```qvr
#! Generate a typed slot for each licensee in the order in which it occurs in
#! the inventory, refusing an inventory in which a name occurs twice.
export meta define declare(licensees : Seq[String]) : Seq[SynDecl] !{refusal} =
    let inventory <- slots_for(licensees)
    if inventory[1] then
        let types = inventory[2]
        let fields = inventory[3]
        let slots = ConstructorSig("Slots", SeqNil, fields, TypeName("Movers"))
        let movers = DeclFamily("Movers", SeqNil, SeqNil, SeqCons(slots, SeqNil))
        let declarations <- seq_append[SynDecl](types, SeqCons(movers, SeqNil))
        return declarations
    else
        let refused <- refuse[Seq[SynDecl]]("a licensee name occurs twice")
        return refused

meta define slots_for(names : Seq[String]) : Seq[String] * Bool * Seq[SynDecl] * Seq[SynType] !{} =
    Seq.fold[String, Seq[String] * Bool * Seq[SynDecl] * Seq[SynType]](finish, prepend, names)
where
    define finish(nothing : Unit) : Seq[String] * Bool * Seq[SynDecl] * Seq[SynType] !{} =
        return ((SeqNil : Seq[String]), true, (SeqNil : Seq[SynDecl]), (SeqNil : Seq[SynType]))
    define prepend(fields : String * (Seq[String] * Bool * Seq[SynDecl] * Seq[SynType])) : Seq[String] * Bool * Seq[SynDecl] * Seq[SynType] !{} =
        let name = fields[0]
        let rest = fields[1]
        let repeated <- seq_contains(rest[0], name)
        let ty = TypeName("Slot" + name)
        let empty = ConstructorSig("Empty" + name, SeqNil, SeqNil, ty)
        let endpoints = SeqCons(TypeName("Int"), SeqCons(TypeName("Int"), SeqNil))
        let occupied = ConstructorSig("Carry" + name, SeqNil, endpoints, ty)
        let slot = DeclFamily("Slot" + name, SeqNil, SeqNil, SeqCons(empty, SeqCons(occupied, SeqNil)))
        return (SeqCons(name, rest[0]), not repeated && rest[1], SeqCons(slot, rest[2]), SeqCons(ty, rest[3]))

meta define distinct_licensees(licensees : Seq[String]) : Bool !{} =
    let inventory <- slots_for(licensees)
    return inventory[1]

static assert distinct_licensees(SeqCons("Wh", SeqCons("Case", SeqNil)))
static assert not distinct_licensees(SeqCons("Wh", SeqCons("Case", SeqCons("Wh", SeqNil))))
```

## Features in the chart

The [chart signatures](mg/chart.qvr.md) extend the `Chart` signature of the
[`grammar`](../../grammar/src/grammar.qvr.md)
package, and their items are judgments about intervals of the input. A lexical
entry of a chart grammar is a `span` whose category is a feature sequence built
from the atoms of the signature `Features`: `next(f, rest)` and `end` form the
sequence, `Cat(f)` is a category, `Lce(f)` a licensee, `Lic(f)` a licensor, and
`Sel(f)`, `LeftSel(f)`, and `RightSel(f)` are selectors. A `Sel` selector takes
its argument on the side that the status of its head determines, while
`LeftSel` and `RightSel` state the side themselves. In this notation, the entry
for *who* between positions $i$ and $i + 1$ is

$$
\mathrm{span}(i, i{+}1,\ \texttt{next(Cat(d), next(Lce(wh), end))}).
$$

`Features` declares atoms and no rules, and so it constrains only how a
feature sequence is spelled. [`mg.chart`](mg/chart.qvr.md) states Merge and
Move over these sequences, with a store that holds any number of movers, and
the [introductory grammar](mg/examples/movement.qvr.md) uses them to count the
derivations of a grammar with one mover at a time. The atoms share their names
with constructors of [`mg.chains`](mg/chains.qvr.md#features-and-lexical-items)
but are distinct declarations, used with different arities.

The signature is declared as follows.

```qvr
#! Use the same lexical feature notation in every chart grammar.
export deduction signature Features
    extends G.Chart
    atoms Cat, Sel, LeftSel, RightSel, Lic, Lce, next, end
```

## References

- Graf, T., Monette, J., & Zhang, C. (2017). Relative clauses as a benchmark for Minimalist parsing. *Journal of Language Modelling*, 5(1), 57–106. [doi:10.15398/jlm.v5i1.157](https://doi.org/10.15398/jlm.v5i1.157)
- Harkema, H. (2000). A recognizer for minimalist grammars. *Proceedings of the Sixth International Workshop on Parsing Technologies*, 111–122. [aclanthology.org/2000.iwpt-1.13](https://aclanthology.org/2000.iwpt-1.13/)
- Harkema, H. (2001). A characterization of minimalist languages. *Logical Aspects of Computational Linguistics*, 193–211. [doi:10.1007/3-540-48199-0_12](https://doi.org/10.1007/3-540-48199-0_12)
- Michaelis, J. (2001a). Derivational minimalism is mildly context-sensitive. *Logical Aspects of Computational Linguistics*, 179–198. [doi:10.1007/3-540-45738-0_11](https://doi.org/10.1007/3-540-45738-0_11)
- Michaelis, J. (2001b). Transforming linear context-free rewriting systems into minimalist grammars. *Logical Aspects of Computational Linguistics*, 228–244. [doi:10.1007/3-540-48199-0_14](https://doi.org/10.1007/3-540-48199-0_14)
- Seki, H., Matsumura, T., Fujii, M., & Kasami, T. (1991). On multiple context-free grammars. *Theoretical Computer Science*, 88(2), 191–229. [doi:10.1016/0304-3975(91)90374-B](https://doi.org/10.1016/0304-3975(91)90374-B)
- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
- Stabler, E. P., & Keenan, E. L. (2003). Structural similarity within and among languages. *Theoretical Computer Science*, 293(2), 345–363. [doi:10.1016/S0304-3975(01)00351-6](https://doi.org/10.1016/S0304-3975(01)00351-6)

## Package references

The modules and examples of this package cite the works below. Each entry is
followed by the modules that cite it.

- Fowlie, M. (2013). Order and optionality: Minimalist Grammars with adjunction. *Proceedings of the 13th Meeting on the Mathematics of Language (MoL 13)*, 12–20. [aclanthology.org/W13-3002](https://aclanthology.org/W13-3002/)
  Cited in [`mg.adjunction`](mg/adjunction.qvr.md), [`mg.examples.conformance`](mg/examples/conformance.qvr.md), [`mg.examples.conformance_extensions`](mg/examples/conformance_extensions.qvr.md).
- Fowlie, M., & Koller, A. (2017). Parsing minimalist languages with interpreted regular tree grammars. *Proceedings of the 13th International Workshop on Tree Adjoining Grammars and Related Formalisms*, 11–20. [aclanthology.org/W17-6202](https://aclanthology.org/W17-6202/)
  Cited in [`mg.examples.conformance_extensions`](mg/examples/conformance_extensions.qvr.md), [`mg.examples.rule_profiles`](mg/examples/rule_profiles.qvr.md).
- Graf, T., & Kostyszyn, K. (2021). Multiple wh-movement is not special: The subregular complexity of persistent features in Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2021*, 275–285. [doi:10.7275/2dfv-v219](https://doi.org/10.7275/2dfv-v219)
  Cited in [`mg.dependencies`](mg/dependencies.qvr.md), [`mg.examples.persistence`](mg/examples/persistence.qvr.md).
- Graf, T., & Marcinek, B. (2014). Evaluating evaluation metrics for minimalist parsing. *Proceedings of the Fifth Workshop on Cognitive Modeling and Computational Linguistics*, 28–36. [doi:10.3115/v1/W14-2004](https://doi.org/10.3115/v1/W14-2004)
  Cited in [`mg.memory`](mg/memory.qvr.md).
- Graf, T., Fodor, B., Monette, J., Rachiele, G., Warren, A., & Zhang, C. (2015). A refined notion of memory usage for minimalist parsing. *Proceedings of the 14th Meeting on the Mathematics of Language (MoL 2015)*, 1–14. [doi:10.3115/v1/W15-2301](https://doi.org/10.3115/v1/W15-2301)
  Cited in [`mg.memory`](mg/memory.qvr.md).
- Graf, T., Monette, J., & Zhang, C. (2017). Relative clauses as a benchmark for Minimalist parsing. *Journal of Language Modelling*, 5(1), 57–106. [doi:10.15398/jlm.v5i1.157](https://doi.org/10.15398/jlm.v5i1.157)
  Cited in [`mg`](mg.qvr.md), [`mg.memory`](mg/memory.qvr.md), [`mg.examples.memory`](mg/examples/memory.qvr.md).
- Harkema, H. (2000). A recognizer for minimalist grammars. *Proceedings of the Sixth International Workshop on Parsing Technologies*, 111–122. [aclanthology.org/2000.iwpt-1.13](https://aclanthology.org/2000.iwpt-1.13/)
  Cited in [`mg`](mg.qvr.md), [`mg.chart`](mg/chart.qvr.md), [`mg.recognizer`](mg/recognizer.qvr.md), [`mg.examples.charts`](mg/examples/charts.qvr.md), [`mg.examples.recognition`](mg/examples/recognition.qvr.md).
- Harkema, H. (2001). A characterization of minimalist languages. *Logical Aspects of Computational Linguistics*, 193–211. [doi:10.1007/3-540-48199-0_12](https://doi.org/10.1007/3-540-48199-0_12)
  Cited in [`mg`](mg.qvr.md).
- Kobele, G. M. (2008). Across-the-board extraction in minimalist grammars. *Proceedings of the Ninth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+9)*, 113–120. [aclanthology.org/W08-2315](https://aclanthology.org/W08-2315/)
  Cited in [`mg.chart.attachment`](mg/chart/attachment.qvr.md), [`mg.hypotheses`](mg/hypotheses.qvr.md), [`mg.examples.conformance_extensions`](mg/examples/conformance_extensions.qvr.md).
- Kobele, G. M., Gerth, S., & Hale, J. (2013). Memory resource allocation in top-down minimalist parsing. *Formal Grammar*, 32–51. [doi:10.1007/978-3-642-39998-5_3](https://doi.org/10.1007/978-3-642-39998-5_3)
  Cited in [`mg.memory`](mg/memory.qvr.md).
- Michaelis, J. (2001a). Derivational minimalism is mildly context-sensitive. *Logical Aspects of Computational Linguistics*, 179–198. [doi:10.1007/3-540-45738-0_11](https://doi.org/10.1007/3-540-45738-0_11)
  Cited in [`mg`](mg.qvr.md).
- Michaelis, J. (2001b). Transforming linear context-free rewriting systems into minimalist grammars. *Logical Aspects of Computational Linguistics*, 228–244. [doi:10.1007/3-540-48199-0_14](https://doi.org/10.1007/3-540-48199-0_14)
  Cited in [`mg`](mg.qvr.md).
- Schneider, J. (2023). A third structure building operation for Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2023*, 6–14. [doi:10.7275/vdc6-2286](https://doi.org/10.7275/vdc6-2286)
  Cited in [`mg.third`](mg/third.qvr.md), [`mg.examples.rule_profiles`](mg/examples/rule_profiles.qvr.md), [`mg.examples.secondary`](mg/examples/secondary.qvr.md).
- Seki, H., Matsumura, T., Fujii, M., & Kasami, T. (1991). On multiple context-free grammars. *Theoretical Computer Science*, 88(2), 191–229. [doi:10.1016/0304-3975(91)90374-B](https://doi.org/10.1016/0304-3975(91)90374-B)
  Cited in [`mg`](mg.qvr.md).
- Shieber, S. M., Schabes, Y., & Pereira, F. C. N. (1995). Principles and implementation of deductive parsing. *The Journal of Logic Programming*, 24(1–2), 3–36. [doi:10.1016/0743-1066(95)00035-I](https://doi.org/10.1016/0743-1066(95)00035-I)
  Cited in [`mg.recognizer`](mg/recognizer.qvr.md).
- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
  Cited in [`mg`](mg.qvr.md), [`mg.chains`](mg/chains.qvr.md), [`mg.chart`](mg/chart.qvr.md), [`mg.locality`](mg/locality.qvr.md), [`mg.operations`](mg/operations.qvr.md), [`mg.examples.conformance`](mg/examples/conformance.qvr.md), [`mg.examples.readings`](mg/examples/readings.qvr.md), [`mg.examples.recognition`](mg/examples/recognition.qvr.md).
- Stabler, E. P. (2013). Two models of minimalist, incremental syntactic analysis. *Topics in Cognitive Science*, 5(3), 611–633. [doi:10.1111/tops.12031](https://doi.org/10.1111/tops.12031)
  Cited in [`mg.memory`](mg/memory.qvr.md).
- Stabler, E. P., & Keenan, E. L. (2003). Structural similarity within and among languages. *Theoretical Computer Science*, 293(2), 345–363. [doi:10.1016/S0304-3975(01)00351-6](https://doi.org/10.1016/S0304-3975(01)00351-6)
  Cited in [`mg`](mg.qvr.md), [`mg.chains`](mg/chains.qvr.md), [`mg.operations`](mg/operations.qvr.md).
- Torr, J. (2018). Constraining MGbank: Agreement, l-selection and supertagging in Minimalist Grammars. *Proceedings of the 56th Annual Meeting of the Association for Computational Linguistics (Volume 1: Long Papers)*, 590–600. [doi:10.18653/v1/P18-1055](https://doi.org/10.18653/v1/P18-1055)
  Cited in [`mg.selection`](mg/selection.qvr.md), [`mg.examples.agreement`](mg/examples/agreement.qvr.md).
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)
  Cited in [`mg.adjunction`](mg/adjunction.qvr.md), [`mg.chart.attachment`](mg/chart/attachment.qvr.md), [`mg.chart.spellout`](mg/chart/spellout.qvr.md), [`mg.coordination`](mg/coordination.qvr.md), [`mg.operations`](mg/operations.qvr.md), [`mg.examples.agreement`](mg/examples/agreement.qvr.md), [`mg.examples.conformance_extensions`](mg/examples/conformance_extensions.qvr.md), [`mg.examples.readings`](mg/examples/readings.qvr.md), [`mg.examples.recognition`](mg/examples/recognition.qvr.md), [`mg.examples.rule_profiles`](mg/examples/rule_profiles.qvr.md).

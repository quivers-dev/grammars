---
title: "Minimalist grammars"
description: "The formalism, the feature notation shared by the chart signatures, and a generator of typed slots for licensees."
---

A [minimalist grammar](https://en.wikipedia.org/wiki/Minimalist_grammar) (MG)
puts all of its language-particular content in the lexicon
([Stabler, 1997](https://doi.org/10.1007/BFb0052152)). A lexical item pairs a
pronunciation with an ordered sequence of features, and two operations that are
the same for every grammar, Merge and Move, check those features one at a time.
What a phrase combines with, where it moves, and where it is pronounced all
follow from the order of the features on the items it contains.

The `mg` package states these operations three ways, each suited to a different
use: (i) as rules of a [deduction system](https://quivers.dev/guides/deduction/)
over positions in an input, which a chart parser can run under any
[semiring](https://quivers.dev/reference/qvr/semirings/); (ii) as functions on
expressions, which apply one rule at a time and expose every condition on it;
and (iii) as an interpreter and a recognizer for explicit derivation trees over
a finite lexicon. This module gives the feature notation that every chart
grammar shares, and the sections below say where the rest of the package
states each of the three.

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
${+}\mathit{wh}$. A derivation *converges* when a single feature, the start
category, remains.

Two results about this formalism shape the package. First, a derived
expression need not be a tree. Since later steps see only the features of its
head and of the phrases that still have to move, an expression can be
represented as a tuple of *chains*, each a string paired with its unchecked
features ([Stabler & Keenan, 2003](https://doi.org/10.1016/S0304-3975(01)00351-6)).
[`mg.chains`](mg/chains.qvr.md) states Merge and Move over such tuples. Second,
when the Shortest Move Constraint bounds the number of chains, the string
languages of MGs are exactly those of the multiple context-free grammars of
[Seki, Matsumura, Fujii, & Kasami (1991)](https://doi.org/10.1016/0304-3975(91)90374-B)
([Michaelis, 2001a](https://doi.org/10.1007/3-540-45738-0_11),
[Michaelis, 2001b](https://doi.org/10.1007/3-540-48199-0_14);
[Harkema, 2001](https://doi.org/10.1007/3-540-48199-0_12)), and so MGs are
[mildly context-sensitive](https://en.wikipedia.org/wiki/Mildly_context-sensitive_grammar_formalism)
and can be recognized in polynomial time by a chart parser whose items record
one interval per chain
([Harkema, 2000](https://aclanthology.org/2000.iwpt-1.13/)). The chart of
[`mg.chart`](mg/chart.qvr.md) is of that kind.

## A map of the package

The package is organized around the three statements of Merge and Move.

- **Charts.** [`mg.chart`](mg/chart.qvr.md) states Merge and Move over a
  store that holds any number of movers, bounded by the Shortest Move
  Constraint, with signatures for selection order and specifier islands.
  [`mg.chart.spellout`](mg/chart/spellout.qvr.md) adds covert, rightward, and
  successive-cyclic movement, and
  [`mg.chart.attachment`](mg/chart/attachment.qvr.md) adjunction,
  coordination, head movement, and slash features. The
  [worked grammars](mg/examples/charts.qvr.md) show how to extend a signature
  with a lexicon, a local rule, or a different semiring.
- **Chain operations.** [`mg.chains`](mg/chains.qvr.md) defines expressions and
  a `Rules` record, [`mg.locality`](mg/locality.qvr.md) the conditions on
  stores, and [`mg.operations`](mg/operations.qvr.md) the functions `merge`
  and `move_at`.
  [`mg.selection`](mg/selection.qvr.md) adds agreement and lexical selection,
  [`mg.adjunction`](mg/adjunction.qvr.md) ordered and unordered adjunction,
  [`mg.coordination`](mg/coordination.qvr.md) across-the-board movement,
  [`mg.hypotheses`](mg/hypotheses.qvr.md) missing expressions, and
  [`mg.third`](mg/third.qvr.md) a third structure-building operation.
  [`mg.notation`](mg/notation.qvr.md) lets a lexicon be written as
  `[| ="d" +"wh" "c" |]` instead of with constructors.
- **Derivations.** [`mg.derivations`](mg/derivations.qvr.md) checks an explicit
  proof against a lexicon and projects it to a shared tree,
  [`mg.recognizer`](mg/recognizer.qvr.md) finds a checked proof of a token
  list with the chart rules,
  [`mg.memory`](mg/memory.qvr.md) locates the leaves of a proof in the string
  and measures the memory that a top-down parser would need to build it, and
  [`mg.dependencies`](mg/dependencies.qvr.md) interprets dependency trees with
  persistent features.

```qvr
import grammar as G
```

## A typed inventory of movers

A grammar with one live mover still distinguishes kinds of mover: a phrase
waiting to check case is not interchangeable with one waiting to check wh. For
each licensee name in its argument, the
[meta-level definition](https://quivers.dev/reference/qvr/meta-and-deriving/)
`declare` generates a type with two constructors, one for an empty slot and one
for a slot that records the endpoints of a constituent. For the name `Wh`,
these are `EmptyWh` and `CarryWh(i, j)` of type `SlotWh`. The product of the
slot types, with the single constructor `Slots`, is the type `Movers` of the
entire store.

Licensee names must be distinct, since each is the suffix of its constructors.
The resulting types let a computation refer to a particular mover, as the
[introductory grammar](mg/examples/movement.qvr.md) does, without adding
arguments to the chart rules.

```qvr
#! Generate a typed slot for each licensee in the order in which it occurs in
#! the inventory.
export meta define declare(licensees : Seq[String]) : Seq[SynDecl] !{} =
    let types <- slot_types(licensees)
    let fields <- slot_fields(licensees)
    let slots = ConstructorSig("Slots", SeqNil, fields, TypeName("Movers"))
    let movers = DeclFamily("Movers", SeqNil, SeqNil, SeqCons(slots, SeqNil))
    let declarations <- seq_append[SynDecl](types, SeqCons(movers, SeqNil))
    return declarations

meta define slot_types(names : Seq[String]) : Seq[SynDecl] !{} =
    case names
        SeqNil =>
            return SeqNil
        SeqCons(name, tail) =>
            let ty = TypeName("Slot" + name)
            let empty = ConstructorSig("Empty" + name, SeqNil, SeqNil, ty)
            let endpoints = SeqCons(TypeName("Int"), SeqCons(TypeName("Int"), SeqNil))
            let occupied = ConstructorSig("Carry" + name, SeqNil, endpoints, ty)
            let slot = DeclFamily("Slot" + name, SeqNil, SeqNil, SeqCons(empty, SeqCons(occupied, SeqNil)))
            let more <- slot_types(tail)
            return SeqCons(slot, more)

meta define slot_fields(names : Seq[String]) : Seq[SynType] !{} =
    case names
        SeqNil =>
            return SeqNil
        SeqCons(name, tail) =>
            let rest <- slot_fields(tail)
            return SeqCons(TypeName("Slot" + name), rest)
```

## Features in the chart

The [chart signatures](mg/chart.qvr.md) extend the `Chart` signature of the
[`grammar`](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/grammar.qvr.md)
package, and their items are judgments about intervals of the input. A lexical
entry of a chart grammar is a `span` whose category is a feature sequence built
from the atoms below: `next(f, rest)` and `end` form the sequence, `Cat(f)` is a
category, `Lce(f)` a licensee, `Lic(f)` a licensor, and `Sel(f)`, `LeftSel(f)`,
and `RightSel(f)` are selectors. A `Sel` selector takes its argument on the side
that the status of its head determines, while `LeftSel` and `RightSel` state
the side themselves. In this notation, the entry for *who* is

$$
\mathrm{span}(i, i{+}1,\ \texttt{next(Cat(d), next(Lce(wh), end))}).
$$

[`mg.chart`](mg/chart.qvr.md) states Merge and Move over these sequences, with
a store that holds any number of movers, and the
[introductory grammar](mg/examples/movement.qvr.md) uses them to count the
derivations of a grammar with one mover at a time.

```qvr
#! Use the same lexical feature notation in every chart grammar.
export deduction signature Features
    extends G.Chart
    atoms Cat, Sel, LeftSel, RightSel, Lic, Lce, next, end
```

## References

- Harkema, H. (2000). A recognizer for minimalist grammars. *Proceedings of the Sixth International Workshop on Parsing Technologies*, 111–122. [aclanthology.org/2000.iwpt-1.13](https://aclanthology.org/2000.iwpt-1.13/)
- Harkema, H. (2001). A characterization of minimalist languages. *Logical Aspects of Computational Linguistics*, 193–211. [doi:10.1007/3-540-48199-0_12](https://doi.org/10.1007/3-540-48199-0_12)
- Michaelis, J. (2001a). Derivational minimalism is mildly context-sensitive. *Logical Aspects of Computational Linguistics*, 179–198. [doi:10.1007/3-540-45738-0_11](https://doi.org/10.1007/3-540-45738-0_11)
- Michaelis, J. (2001b). Transforming linear context-free rewriting systems into minimalist grammars. *Logical Aspects of Computational Linguistics*, 228–244. [doi:10.1007/3-540-48199-0_14](https://doi.org/10.1007/3-540-48199-0_14)
- Seki, H., Matsumura, T., Fujii, M., & Kasami, T. (1991). On multiple context-free grammars. *Theoretical Computer Science*, 88(2), 191–229. [doi:10.1016/0304-3975(91)90374-B](https://doi.org/10.1016/0304-3975(91)90374-B)
- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
- Stabler, E. P., & Keenan, E. L. (2003). Structural similarity within and among languages. *Theoretical Computer Science*, 293(2), 345–363. [doi:10.1016/S0304-3975(01)00351-6](https://doi.org/10.1016/S0304-3975(01)00351-6)

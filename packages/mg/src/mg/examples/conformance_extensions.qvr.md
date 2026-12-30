---
title: "Minimal pairs for coordination, remnants, proofs, and hypotheses"
description: "Sets convergent derivations beside ones differing in a single rule setting or lexical item, for across-the-board extraction, remnants, adjuncts, proof checking, and hypotheses."
---

These minimal pairs continue those of the
[first set](conformance.qvr.md), with the same baseline verb and the same
helper functions. Each pair sets a derivation that converges beside one that
differs from it in a single property of the grammar or the lexicon, and each
test supports its claim for the derivations it lists.

```qvr
import mg.chains as M
import mg.operations as O
import mg.examples.rule_profiles as Profiles
import mg.derivations as T
import mg.adjunction as A
import mg.coordination as C
import mg.hypotheses as H
import std.data as D
import mg.examples.conformance as Pairs
import mg.selection as P
open M
open O
open Pairs
```

## Across-the-board extraction

Each conjunct is a clause whose subject has checked case and whose object
still bears ${-}\mathit{wh}$. [`coordinate`](../coordination.qvr.md#phrasal-and-head-movement)
identifies the two object chains, and the single remaining copy moves, as in
[Torr & Stabler (2016, Figures 9 and 13)](https://aclanthology.org/W16-3301/).
Under `Excorporating`, one tense head likewise stands for both conjuncts and
incorporates into the complementizer, while under `Phrasal` each conjunct
keeps its own. The second test gives the left conjunct a tense head with a
different string. Excorporation compares the features of the two heads and
not their strings, and it pronounces the right one.

The three controls change the left conjunct only. They remove its gap, give
its chain a further licensee, and give it a different licensee, and each
change leaves the two stores without a bijection.

```qvr
define gap_clause(rules : Rules, subject : String, verb : String, tense : String, tail : Tail) : D.Option[Expression] !{} =
    let v <- lexical(verb, Sel(OnRight, Separate, "d", Sel(OnLeft, Separate, "d", Cat("v", End))))
    let obj <- d("W", tail)
    let subj <- d(subject, Lce("k", End))
    let vp <- merge(rules, Pending, v, obj)
    let sentence <- merge(rules, Pending, vp, subj)
    let t <- lexical(tense, Sel(OnRight, Separate, "v", Lic(Overt, "k", Cat("t", End))))
    let tp <- merge(rules, Pending, t, sentence)
    move(rules, tp)

define atb(kind : C.Coordination, tail : Tail) : D.Option[String] !{} =
    atb_heads(kind, "T", tail)

define atb_heads(kind : C.Coordination, left_tense : String, tail : Tail) : D.Option[String] !{} =
    let rules <- options(Directional, Capacity(1), Island)
    let left <- gap_clause(rules, "a", "v", left_tense, tail)
    let right <- gap_clause(rules, "b", "u", "T", Lce("wh", End))
    let coord <- C.coordinate(rules, kind, "&", "t", "t", left, right)
    let c <- lexical("C", Sel(OnRight, Prefix, "t", Lic(Overt, "wh", Cat("c", End))))
    let clause <- merge(rules, Pending, c, coord)
    let raised <- move(rules, clause)
    complete("c", raised)

test "excorporation leaves one mobile head and ATB leaves one mobile phrase" =
    expect atb(kind=C.Excorporating, tail=Lce("wh", End)) == D.Some("WTCav&bu")
    expect atb(kind=C.Phrasal, tail=Lce("wh", End)) == D.Some("W&CaTvbTu")
    expect atb(kind=C.Excorporating, tail=End) == D.None
    expect atb(kind=C.Excorporating, tail=Lce("wh", Lce("f", End))) == D.None
    expect atb(kind=C.Excorporating, tail=Lce("f", End)) == D.None

test "excorporation requires feature identity of the two heads and keeps the right one" =
    expect atb_heads(kind=C.Excorporating, left_tense="Will", tail=Lce("wh", End)) == D.Some("WTCav&bu")
    expect atb_heads(kind=C.Phrasal, left_tense="Will", tail=Lce("wh", End)) == D.Some("W&CaWillvbTu")
```

## Movement of a remnant

The noun *N* selects *M* and bears ${-}\mathit{wh}$. Without incorporation,
the entire phrase moves: *N M V*. When *N* incorporates into the verb, the
phrase that later moves contains only *M*, a remnant. Reversing the direction
of incorporation changes the relative order of the two heads and leaves the
remnant where it was, which gives *M N V* and *M V N*. A covert licensor
cannot check a remnant that is awaiting pronunciation, which is the fourth
case of the test.

```qvr
define remnant(incorporate : Incorporation, mode : Strength) : D.Option[String] !{} =
    let rules <- options(Structural, Capacity(1), Transparent)
    let noun <- lexical("N", Sel(ByStatus, Separate, "m", Cat("n", Lce("wh", End))))
    let rem <- lexical("M", Cat("m", End))
    let phrase <- merge(rules, Pending, noun, rem)
    let verb <- lexical("V", Sel(ByStatus, incorporate, "n", Lic(mode, "wh", Cat("s", End))))
    let vp <- merge(rules, Pending, verb, phrase)
    let clause <- move(rules, vp)
    complete("s", clause)

test "head movement separates the remnant before phrasal movement" =
    expect remnant(incorporate=Separate, mode=Overt) == D.Some("NMV")
    expect remnant(incorporate=Prefix, mode=Overt) == D.Some("MNV")
    expect remnant(incorporate=Suffix, mode=Overt) == D.Some("MVN")
    expect remnant(incorporate=Prefix, mode=Covert) == D.None
```

## Requirements on an adjunct

A silent focus head attaches to a modified noun and then attracts a phrase with
the licensee ${-}f$, which is the configuration of
[Fowlie (2013, Figure 10)](https://aclanthology.org/W13-3002/). In its entry,
[`Deferred`](../adjunction.qvr.md#requirements-following-the-category) marks the
licensor as a requirement that follows attachment. The attracted phrase can be
the adjective or the noun, which yields the two orders. The focus head must
still be high enough in the partial order to attach, and with an ordinary
licensor in initial position it cannot attach at all, since the licensor would
have to be checked first.

The second test follows the fifth case of
[Fowlie (2013, Definition 5.3)](https://aclanthology.org/W13-3002/).
A modifier takes a specifier after attaching, and then both the host and the
modifier move, with the level preserved at each step by `select_specifier`
and `attract`. The test checks the derived string of this one derivation.

```qvr
define focus(level : String, host_tail : Tail, adj_tail : Tail, delayed : Bool) : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let n <- lexical("n", Cat("n", host_tail))
    let mod <- lexical("a", Cat("small", adj_tail))
    let base <- A.begin(n)
    let inner <- A.ordered(rules, Transparent, ByStatus, type_allowed, above, mod, base)
    let stack = Lic(Overt, "f", Cat(level, End))
    let foc <- modifier(delayed, stack)
    let outer <- A.ordered(rules, Transparent, ByStatus, type_allowed, above, foc, inner)
    let moved <- A.attract(rules, outer)
    let finished <- A.project(moved)
    complete("n", finished)
where
    define modifier(defer : Bool, requirements : Stack) : D.Option[Expression] !{} =
        if defer then
            lexical("", Deferred(requirements))
        else
            lexical("", requirements)

test "an adjunct can attract a mover only with an explicit postcategory licensor" =
    expect focus(level="small", host_tail=End, adj_tail=Lce("f", End), delayed=true) == D.Some("an")
    expect focus(level="small", host_tail=Lce("f", End), adj_tail=End, delayed=true) == D.Some("na")
    expect focus(level="green", host_tail=End, adj_tail=Lce("f", End), delayed=true) == D.None
    expect focus(level="small", host_tail=End, adj_tail=Lce("f", End), delayed=false) == D.None

define suspended() : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let n <- lexical("n", Cat("n", Lce("i", End)))
    let a <- lexical("a", Deferred(Sel(ByStatus, Separate, "d", Lic(Overt, "i", Lic(Overt, "j", Cat("green", Lce("j", End)))))))
    let spec <- d("s", End)
    let base <- A.begin(n)
    let first <- A.ordered(rules, Transparent, ByStatus, type_allowed, above, a, base)
    let second <- A.select_specifier(rules, first, spec)
    let third <- A.attract(rules, second)
    let fourth <- A.attract(rules, third)
    let final <- A.project(fourth)
    complete("n", final)

test "both modifier and host can move after the modifier takes a specifier" =
    expect suspended() == D.Some("ans")
```

## A shared subcategorization frame

Two lexical verbs that select the same argument in the same direction can be
coordinated by [`lexical_heads`](../coordination.qvr.md#unsaturated-lexical-heads)
before either has combined with it, and the coordinated head then takes one
object for both. If the second verb selects in the other direction, or is
intransitive, the feature sequences differ, and coordination is undefined.

```qvr
define lexical_coordination(other : Stack) : D.Option[String] !{} =
    let rules <- options(Flexible, Capacity(1), Island)
    let v <- lexical("v", Sel(OnRight, Separate, "d", Cat("v", End)))
    let w <- lexical("w", other)
    let joint <- C.lexical_heads(rules, "&", v, w)
    let obj <- d("x", End)
    let vp <- merge(rules, Pending, joint, obj)
    complete("v", vp)

test "type saturation preserves the whole valency of a coordinated head" =
    expect lexical_coordination(other=Sel(OnRight, Separate, "d", Cat("v", End))) == D.Some("v&wx")
    expect lexical_coordination(other=Sel(OnLeft, Separate, "d", Cat("v", End))) == D.None
    expect lexical_coordination(other=Cat("v", End)) == D.None
```

## Proof checking

The remaining sections test the [derivation interpreter](../derivations.qvr.md),
whose proofs correspond to the derivation trees of
[Fowlie & Koller (2017, Figures 2–4)](https://aclanthology.org/W17-6202/). The
proof of *who laughed* has three leaves, of which the complementizer is
silent. The controls show the two halves of acceptance separately. First, a
proof can be well formed at every step and fail to converge: the root has the
wrong category, a mover is left in the store, or a lexical item still has a
licensee or a selector to check. Second, a proof can fail at a step, because a
leaf gives an index outside the lexicon (too large or negative) or because
Merge is undefined for its daughters.

```qvr
define closed(proof : T.Tree, start : String) : D.Option[String] !{} =
    let rules <- Profiles.head_initial()
    let who = T.Item("who", Cat("d", Lce("wh", End)))
    let laugh = T.Item("laughed", Sel(ByStatus, Separate, "d", Cat("v", End)))
    let comp = T.Item("", Sel(ByStatus, Separate, "v", Lic(Overt, "wh", Cat("c", End))))
    let lexicon = D.Cons(who, D.Cons(laugh, D.Cons(comp, D.Nil)))
    T.realize(rules, lexicon, start, proof)

test "a proof over a finite lexicon must converge and use licensed leaves" =
    expect closed(proof=T.Attract(0, Pending, T.Join(Pending, T.Leaf(2), T.Join(Pending, T.Leaf(1), T.Leaf(0)))), start="c") == D.Some("wholaughed")
    expect closed(proof=T.Attract(0, Pending, T.Join(Pending, T.Leaf(2), T.Join(Pending, T.Leaf(1), T.Leaf(0)))), start="v") == D.None
    expect closed(proof=T.Join(Pending, T.Leaf(1), T.Leaf(0)), start="v") == D.None
    expect closed(proof=T.Leaf(0), start="d") == D.None
    expect closed(proof=T.Leaf(1), start="v") == D.None
    expect closed(proof=T.Leaf(3), start="c") == D.None
    expect closed(proof=T.Leaf(-1), start="c") == D.None
    expect closed(proof=T.Join(Pending, T.Leaf(1), T.Leaf(2)), start="v") == D.None
```

## A subset outside coordination

Under the `Shared` policy, a specifier's chains are identified with matching
chains of its governor, and the governor may have chains that the specifier
lacks. In the first derivation, both contain a wh chain, and one copy is
pronounced: *w n v*. In the second, only the governor does, and the
specifier's *w* is pronounced in place. In the third, the specifier's chain
has a further licensee, no chain of the governor matches it, and the
derivation is undefined.

Coordination would reject the second derivation, since it requires the stores
to match in full, though the test here does not call `coordinate`. The two
other policies reject the first: `Transparent` pools the stores and obtains
two wh chains, and `Island` does not admit a specifier that has a mover.

```qvr
define nonconjunct(policy : Extraction, tail : Tail) : D.Option[String] !{} =
    let rules <- options(Directional, Capacity(1), policy)
    let v <- lexical("v", Sel(OnRight, Separate, "d", Sel(OnLeft, Separate, "n", Lic(Overt, "wh", Cat("s", End)))))
    let n <- lexical("n", Sel(OnRight, Separate, "d", Cat("n", End)))
    let projected <- d("w", Lce("wh", End))
    let parallel <- d("w", tail)
    let predicate <- merge(rules, Pending, v, projected)
    let specifier <- merge(rules, Pending, n, parallel)
    let result <- merge(rules, Pending, predicate, specifier)
    let attracted <- move(rules, result)
    complete("s", attracted)

test "a shared dependency in a nonconjunct needs only a subset of the governor's movers" =
    expect nonconjunct(policy=Shared, tail=Lce("wh", End)) == D.Some("wnv")
    expect nonconjunct(policy=Shared, tail=End) == D.Some("wnwv")
    expect nonconjunct(policy=Shared, tail=Lce("wh", Lce("k", End))) == D.None
    expect nonconjunct(policy=Transparent, tail=Lce("wh", End)) == D.None
    expect nonconjunct(policy=Island, tail=Lce("wh", End)) == D.None
```

## A second head-initial argument

With the vocabulary and the order of Merge held constant, `head_initial()`
places every argument to the right of the head, and the baseline *s v o*
becomes *v o s*.

```qvr
define headfirst() : D.Option[String] !{} =
    let rules <- Profiles.head_initial()
    let v <- verb()
    let obj <- d("o", End)
    let subj <- d("s", End)
    let vp <- merge(rules, Pending, v, obj)
    let result <- merge(rules, Pending, vp, subj)
    complete("s", result)

test "head-initial selection orders a second argument differently from structural selection" =
    expect headfirst() == D.Some("vos")
    expect svo() == D.Some("svo")
```

## Identifying two missing expressions

Both objects are [hypotheses](../hypotheses.qvr.md): each verb assumes a
nominal with the licensees ${-}k\ {-}\mathit{wh}$ and checks case locally.
When the two verb phrases are coordinated, both assumptions expose
${-}\mathit{wh}$, and they are identified because the features they started
with agree as well, as in
[Kobele (2008, Figure 2)](https://aclanthology.org/W08-2315/). A filler with
the same licensees then
[discharges](../hypotheses.qvr.md#discharging-a-hypothesis) the assumption.
The last test repeats one gap with
[selectional marks](../selection.qvr.md) on the selector, the licensor, the
filler and the assumed licensee. The derivation converges when the
licensor's requirement holds of the filler's marks and fails when it does
not.

The controls change the history of one participant. If the second verb
assumes a nominal without case, the two assumptions differ in type, and if
the filler lacks case, it does not match the assumption.

```qvr
define missing(rules : Rules, head : String, with_case : Bool, result : Stack) : D.Option[Expression] !{} =
    let wh = Lce("wh", End)
    if with_case then
        let v <- lexical(head, Sel(ByStatus, Separate, "d", Lic(Overt, "k", result)))
        let gap <- H.assume(rules, v, "d", Lce("k", wh))
        move(rules, gap)
    else
        let v <- lexical(head, Sel(ByStatus, Separate, "d", result))
        H.assume(rules, v, "d", wh)

define conjoined(right_case : Bool, filler : Tail) : D.Option[String] !{} =
    let rules <- Profiles.head_initial()
    let left <- missing(rules, "v", true, Cat("v", End))
    let right <- missing(rules, "u", right_case, Cat("v", End))
    let pair <- C.coordinate(rules, C.Phrasal, "&", "v", "v", left, right)
    let comp <- lexical("c", Sel(ByStatus, Separate, "v", Lic(Overt, "wh", Cat("s", End))))
    let combined <- merge(rules, Pending, comp, pair)
    let who <- d("w", filler)
    let checked <- H.discharge(rules, combined, who)
    complete("s", checked)

test "the two gaps and the filler must share a complete history" =
    expect conjoined(right_case=true, filler=Lce("k", Lce("wh", End))) == D.Some("wcv&u")
    expect conjoined(right_case=false, filler=Lce("k", Lce("wh", End))) == D.None
    expect conjoined(right_case=true, filler=Lce("wh", End)) == D.None

define marked_gap(required : String) : D.Option[String] !{} =
    let rules <- Profiles.head_initial()
    let licensee = Lce("k", Specified(P.Mark(P.Property("wh"), P.Bare), Lce("wh", End)))
    let v <- lexical("v", Annotated(P.Mark(P.Variable("x"), P.Bare), Sel(ByStatus, Separate, "d", Lic(Overt, "k", Cat("v", End)))))
    let gap <- H.assume(rules, v, "d", licensee)
    let moved <- move(rules, gap)
    let comp <- lexical("c", Sel(ByStatus, Separate, "v", Annotated(P.Mark(P.Require(P.Present(required)), P.Bare), Lic(Overt, "wh", Cat("s", End)))))
    let combined <- merge(rules, Pending, comp, moved)
    let who <- lexical("w", Annotated(P.Mark(P.Property("animate"), P.Bare), Cat("d", licensee)))
    let checked <- H.discharge(rules, combined, who)
    complete("s", checked)

test "marked selectors, licensors, and fillers assume and discharge a hypothesis" =
    expect marked_gap(required="wh") == D.Some("wcv")
    expect marked_gap(required="acc") == D.None
```

## Identifying hypotheses at ordinary Merge

In Kobele's analysis of control (2008, §3.1), ordinary Merge identifies two
identical hypotheses, and one filler then discharges the result. The first
derivation does this with one overt nominal for the arguments of both *h* and
*v*. Replacing the lower hypothesis with an actual mover gives two chains
with the same exposed licensee, which is the collision of his Figure 3, and
the derivation is rejected whether the mover is overt or silent. A hypothesis
that is never discharged leaves the final licensor without a mover.

```qvr
define controller(hypothetical : Bool, overt : String, fill : Bool) : D.Option[String] !{} =
    let rules <- Profiles.head_initial()
    let req = Lce("k", End)
    let h <- lexical("h", Sel(ByStatus, Separate, "d", Sel(ByStatus, Separate, "v", Lic(Overt, "k", Cat("s", End)))))
    let matrix <- H.assume(rules, h, "d", req)
    let v <- lexical("v", Sel(ByStatus, Separate, "d", Cat("v", End)))
    let other <- argument(rules, v, req)
    let joint <- merge(rules, Pending, matrix, other)
    if fill then
        let who <- d("w", req)
        let raised <- H.discharge(rules, joint, who)
        complete("s", raised)
    else
        let raised <- move(rules, joint)
        complete("s", raised)
where
    define argument(rules : Rules, v : D.Option[Expression], req : Tail) : D.Option[Expression] !{} =
        if hypothetical then
            H.assume(rules, v, "d", req)
        else
            let actual <- d(overt, req)
            merge(rules, Pending, v, actual)

test "a mover and a gap never unify by virtue of a shared exposed feature" =
    expect controller(hypothetical=true, overt="", fill=true) == D.Some("whv")
    expect controller(hypothetical=false, overt="w", fill=true) == D.None
    expect controller(hypothetical=false, overt="", fill=true) == D.None
    expect controller(hypothetical=true, overt="", fill=false) == D.None
```

The [chart examples](charts.qvr.md) repeat several of these contrasts over
input positions, and the [agreement examples](agreement.qvr.md) add
selectional marks and case values to the comparison of chains.

## References

- Fowlie, M. (2013). Order and optionality: Minimalist Grammars with adjunction. *Proceedings of the 13th Meeting on the Mathematics of Language (MoL 13)*, 12–20. [aclanthology.org/W13-3002](https://aclanthology.org/W13-3002/)
- Fowlie, M., & Koller, A. (2017). Parsing minimalist languages with interpreted regular tree grammars. *Proceedings of the 13th International Workshop on Tree Adjoining Grammars and Related Formalisms*, 11–20. [aclanthology.org/W17-6202](https://aclanthology.org/W17-6202/)
- Kobele, G. M. (2008). Across-the-board extraction in minimalist grammars. *Proceedings of the Ninth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+9)*, 113–120. [aclanthology.org/W08-2315](https://aclanthology.org/W08-2315/)
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

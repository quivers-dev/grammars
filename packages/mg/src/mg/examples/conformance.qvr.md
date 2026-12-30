---
title: "Minimal pairs for Merge and Move"
description: "Sets convergent derivations beside ones differing in a single rule setting or lexical item, for word order, locality, extraction, and adjunction."
---

Each setting of a [`Rules`](../chains.qvr.md#choosing-the-rules) record, and
each operation that the other modules add to Merge and Move, makes a claim
about which derivations converge. This example tests those claims as minimal
pairs: a derivation that converges is set beside one that differs from it in a
single property of the grammar or the lexicon and does not converge. The
strings are schematic, with *s*, *v*, and *o* standing for a subject, a verb,
and an object, and the lexical entries determine everything else. Each test
supports its claim for the derivations it lists and for no others.

The baseline is a verb that selects two nominals under the
[`standard()`](rule_profiles.qvr.md) rules. As a lexical head it takes its
first argument, the complement, on the right, and as a derived head it takes
the second, the specifier, on the left. The block below defines the verb and
the derivation of *s v o*, both of which the
[second set of minimal pairs](conformance_extensions.qvr.md) reuses.

```qvr
import mg.chains as M
import mg.operations as O
import mg.examples.rule_profiles as Profiles
import mg.adjunction as A
import mg.coordination as C
import std.data as D
open M
open O

export define verb() : D.Option[Expression] !{} =
    lexical("v", Sel(ByStatus, Separate, "d", Sel(ByStatus, Separate, "d", Cat("s", End))))

export define svo() : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let v <- verb()
    let obj <- lexical("o", Cat("d", End))
    let subj <- lexical("s", Cat("d", End))
    let vp <- merge(rules, Pending, v, obj)
    let clause <- merge(rules, Pending, vp, subj)
    complete("s", clause)

test "lexical complements follow and specifiers precede" =
    expect svo() == D.Some("svo")
```

## Overt and covert checking

[Stabler (1997)](https://doi.org/10.1007/BFb0052152) derives
subject-verb-object, subject-object-verb, and verb-subject-object orders from
one underlying structure by varying the strength of features. The function
`order_example` holds the overt vocabulary fixed and varies (i) whether the
licensor that checks the object's case is strong, in which case the object is
pronounced in the position to which it moves, and (ii) whether the verb
incorporates into the heads above it. A weak licensor with the object in place
gives *S V O*, a strong one gives *S O V*, and incorporation into the silent
heads above the subject gives *V S O*.

In the last two derivations of the test, the pronunciation chosen for the
object's chain at Merge is incompatible with the licensor that has to check
it: a chain already pronounced in place cannot be attracted overtly, and a
chain awaiting pronunciation cannot be checked covertly.

The block below also defines three helpers that later sections use: `options`
builds a `Rules` record with head movement, covert movement, and rightward
movement all enabled; `d` builds a lexical nominal with a given sequence of
licensees; and `accepted` tests whether an operation was defined.

```qvr
export define options(order : Order, locality : Locality, extraction : Extraction) : Rules !{} =
    return {order = order, locality = locality, specifiers = extraction, heads = true, covert = true, rightward = true}

export define d(text : String, tail : Tail) : D.Option[Expression] !{} =
    lexical(text, Cat("d", tail))

define accepted(tree : D.Option[Expression]) : Bool !{} =
    case tree
        D.None =>
            return false
        D.Some(_) =>
            return true

# Hold the pronounced roots fixed across Stabler's three word orders.
define order_example(strength : Strength, spell : Pronunciation, action : Incorporation) : D.Option[String] !{} =
    let rules <- options(Structural, UniqueAtMove, Transparent)
    let v <- lexical("V", Sel(ByStatus, Separate, "d", Lic(strength, "k", Sel(ByStatus, Separate, "d", Cat("v", End)))))
    let obj <- d("O", Lce("k", End))
    let subj <- d("S", Lce("k", End))
    let vp <- merge(rules, spell, v, obj)
    let checked <- move(rules, vp)
    let phrase <- merge(rules, Pending, checked, subj)
    let tense <- lexical("", Sel(ByStatus, action, "v", Lic(Overt, "k", Cat("t", End))))
    let tp <- merge(rules, Pending, tense, phrase)
    let raised <- move(rules, tp)
    let c <- lexical("", Sel(ByStatus, action, "t", Cat("c", End)))
    let clause <- merge(rules, Pending, c, raised)
    complete("c", clause)

test "overt case and incorporation change order independently" =
    expect order_example(strength=Covert, spell=Fixed, action=Separate) == D.Some("SVO")
    expect order_example(strength=Overt, spell=Pending, action=Separate) == D.Some("SOV")
    expect order_example(strength=Covert, spell=Fixed, action=Suffix) == D.Some("VSO")
    expect order_example(strength=Overt, spell=Fixed, action=Separate) == D.None
    expect order_example(strength=Covert, spell=Pending, action=Separate) == D.None
```

## Choosing a complement

Under `Structural` order, whether the head is lexical or derived determines
the side of its argument, and a selector that states a side is rejected. Under
`Directional` order the selector must state the side, and one that does not is
rejected. The first four assertions of the test below check these two
conditions on a lexical head.

The last three assertions concern incorporation. It requires `heads = true`,
and when a head incorporates its complement's head as a prefix or a suffix,
the affix determines the order of the two heads, whichever side the selector
states.

```qvr
family Setup : Type
    constructor Basic : Setup
    constructor Direct : Setup
    constructor Options : Order, Locality, Extraction -> Setup

define config(profile : Setup) : Rules !{} =
    case profile
        Basic =>
            Profiles.standard()
        Direct =>
            Profiles.directional()
        Options(order, limit, extraction) =>
            options(order, limit, extraction)

define complement(profile : Setup, side : Side, action : Incorporation) : D.Option[String] !{} =
    let rules <- config(profile)
    let h <- lexical("H", Sel(side, action, "d", Cat("s", End)))
    let item <- d("D", End)
    let done <- merge(rules, Pending, h, item)
    complete("s", done)

test "structural and directional selectors have distinct domains" =
    expect complement(profile=Basic, side=OnLeft, action=Separate) == D.None
    expect complement(profile=Direct, side=ByStatus, action=Separate) == D.None
    expect complement(profile=Direct, side=OnLeft, action=Separate) == D.Some("DH")
    expect complement(profile=Direct, side=OnRight, action=Separate) == D.Some("HD")
    expect complement(profile=Direct, side=OnRight, action=Prefix) == D.None
    expect complement(profile=Options(Directional, Capacity(1), Island), side=OnRight, action=Prefix) == D.Some("DH")
    expect complement(profile=Options(Directional, Capacity(1), Island), side=OnLeft, action=Suffix) == D.Some("HD")
```

## Two simultaneous movers

The object bears ${-}\mathit{wh}$ and the subject ${-}k$. Since the licensees
differ, both chains wait in the store, and two higher heads attract them in
separate steps, giving *O S V*.

The other two assertions test a restriction on direction that is independent
of movement, and so their arguments have no licensees. Under `Directional`
order a derived head cannot take an argument on its right, and under
`Flexible` order it can.

```qvr
define double(rules : Rules, first : Tail, other : Tail, second_side : Side) : D.Option[Expression] !{} =
    let verb <- lexical("V", Sel(OnRight, Separate, "d", Sel(second_side, Separate, "d", Cat("v", End))))
    let object_item <- d("O", first)
    let subject_item <- d("S", other)
    let vp <- merge(rules, Pending, verb, object_item)
    merge(rules, Pending, vp, subject_item)

# Both chains remain available until the higher head attracts the subject.
define two_movers() : D.Option[String] !{} =
    let rules <- Profiles.directional()
    let phrase <- double(rules, Lce("wh", End), Lce("k", End), OnLeft)
    let tense <- lexical("", Sel(OnRight, Separate, "v", Lic(Overt, "k", Cat("t", End))))
    let tp <- merge(rules, Pending, tense, phrase)
    let checked <- move(rules, tp)
    let c <- lexical("", Sel(OnRight, Separate, "t", Lic(Overt, "wh", Cat("c", End))))
    let cp <- merge(rules, Pending, c, checked)
    let done <- move(rules, cp)
    complete("c", done)

define possible(profile : Setup, first : Tail, other : Tail, second_side : Side) : Bool !{} =
    let rules <- config(profile)
    let result <- double(rules, first, other, second_side)
    accepted(result)

test "two movers with different licensees wait together, and only flexible order lets a derived head select on the right" =
    expect two_movers() == D.Some("OSV")
    expect not possible(profile=Direct, first=End, other=End, second_side=OnRight)
    expect possible(profile=Options(Flexible, Capacity(1), Island), first=End, other=End, second_side=OnRight)
```

## When uniqueness matters

Suppose that two chains both expose $k$. The two forms of the
[Shortest Move Constraint](../locality.qvr.md#locality) treat them differently.
Under `Capacity(1)`, the Merge step that would bring them into one store is
undefined. Under `UniqueAtMove`, they can coexist after Merge, but a licensor
for $k$ cannot attract either.

With `Capacity(2)`, either can move, and a derivation has to say which:
`move_at` takes the index of the chain among those in the store that match
the licensor, and the two choices yield *O S V* and *S O V*. An index beyond
the matching chains is rejected.
[Fowlie (2013, §2, footnote 2)](https://aclanthology.org/W13-3002/) notes that
the constraint could be modified to allow up to a finite number of movers.
Her definition of Move assumes a unique matching mover, and so with more than
one the index states which chain moves.

```qvr
define competing(limit : Locality, which : Int) : D.Option[String] !{} =
    let rules <- options(Directional, limit, Island)
    let phrase <- double(rules, Lce("k", End), Lce("k", End), OnLeft)
    let h <- lexical("", Sel(OnRight, Separate, "v", Lic(Overt, "k", Lic(Overt, "k", Cat("s", End)))))
    let selected <- merge(rules, Pending, h, phrase)
    let first <- move_at(rules, selected, which, Pending)
    let second <- move(rules, first)
    complete("s", second)

test "unique attraction differs from bounded indexed choice" =
    expect not possible(profile=Direct, first=Lce("k", End), other=Lce("k", End), second_side=OnLeft)
    expect possible(profile=Options(Directional, UniqueAtMove, Island), first=Lce("k", End), other=Lce("k", End), second_side=OnLeft)
    expect competing(limit=UniqueAtMove, which=0) == D.None
    expect competing(limit=Capacity(2), which=0) == D.Some("OSV")
    expect competing(limit=Capacity(2), which=1) == D.Some("SOV")
    expect competing(limit=Capacity(2), which=2) == D.None
```

## A collision created by movement

One mover bears ${-}k\ {-}\mathit{wh}$ and the other ${-}\mathit{wh}$. After
Merge, their exposed licensees differ. It is the checking of $k$ that exposes
a second ${-}\mathit{wh}$, and so a grammar that examined the store only at
Merge would not detect the violation. Under `Capacity(1)`, the Move step is
undefined. Under `UniqueAtMove`, it is defined, and the violation would arise
only when a licensor for wh tried to attract one of the two. The test below
stops at the Move step that checks $k$ and does not include that later
licensor.

```qvr
define collision(limit : Locality) : Bool !{} =
    let rules <- options(Directional, limit, Island)
    let phrase <- double(rules, Lce("k", Lce("wh", End)), Lce("wh", End), OnLeft)
    let h <- lexical("", Sel(OnRight, Separate, "v", Lic(Overt, "k", Cat("s", End))))
    let selected <- merge(rules, Pending, h, phrase)
    let checked <- move(rules, selected)
    accepted(checked)

test "intermediate Move can create a new collision" =
    expect not collision(limit=Capacity(1))
    expect collision(limit=UniqueAtMove)
```

## Subextraction and extraposition

The first test builds a specifier that contains a wh phrase and attracts that
phrase from the head that selects the specifier. The derivation converges
when specifiers are `Transparent`. It is undefined under `Island`, where a
specifier with a nonempty store cannot merge, and under `Shared`, where each
chain of the specifier needs a counterpart in the store of its governor (see
[extraction across a boundary](../locality.qvr.md#extraction-across-a-boundary)).

The second test concerns rightward movement. A phrase with the licensee
`Extrapose("s")` is placed at the right edge of a constituent of category
$s$, and that category is still present afterward, so the result is accepted
as a sentence. With `rightward = false`, nothing checks the licensee.

```qvr
define nested(policy : Extraction) : D.Option[String] !{} =
    let rules <- options(Directional, Capacity(1), policy)
    let outer <- lexical("V", Sel(OnRight, Separate, "d", Sel(OnLeft, Separate, "n", Lic(Overt, "wh", Cat("s", End)))))
    let inner <- lexical("N", Sel(OnRight, Separate, "d", Cat("n", End)))
    let arg <- d("A", End)
    let gap <- d("W", Lce("wh", End))
    let vp <- merge(rules, Pending, outer, arg)
    let np <- merge(rules, Pending, inner, gap)
    let phrase <- merge(rules, Pending, vp, np)
    let raised <- move(rules, phrase)
    complete("s", raised)

test "only a transparent specifier permits subextraction" =
    expect nested(policy=Transparent) == D.Some("WNVA")
    expect nested(policy=Island) == D.None
    expect nested(policy=Shared) == D.None

define rightward(profile : Setup) : D.Option[String] !{} =
    let rules <- config(profile)
    let v <- lexical("V", Sel(OnLeft, Separate, "d", Cat("s", End)))
    let phrase <- d("D", Extrapose("s"))
    let vp <- merge(rules, Pending, v, phrase)
    let raised <- move(rules, vp)
    complete("s", raised)

test "rightward movement retains its target category" =
    expect rightward(profile=Options(Directional, Capacity(1), Island)) == D.Some("VD")
    expect rightward(profile=Direct) == D.None
```

## A partial order on modifiers

The order used here has $\mathit{small} > \mathit{green} > n$ and leaves the
category of prepositional phrases incomparable with all three, following
[Fowlie (2013, Definitions 5.2–5.4)](https://aclanthology.org/W13-3002/).
A *small* modifier can thus attach outside a *green* one, and the reverse
order is undefined, as with *small green ball* and the degraded
*green small ball*. A prepositional phrase attaches on the right after an
adjective and, by the definition of
[`ordered`](../adjunction.qvr.md#the-partial-order), leaves the level
unchanged; forcing it to the left is also possible. A category that is not
eligible to modify nouns cannot attach at all.

In each converging case the determiner selects the modified noun as an $n$,
since the order constrains adjunction and is invisible to Merge. The block
below defines the two relations that `ordered` takes from its caller,
`type_allowed` for eligibility and `above` for the order, and the first test
checks the five cases in the order of the preceding paragraph. Its last two
expectations add a third modifier: *small* can still attach outside *green*
after a prepositional phrase has attached between them, and *green* cannot
attach outside *small* in the same configuration, which shows that the
incomparable modifier leaves the level unchanged. The second test gives the
host a licensee. The host then enters the store and the modifier is
pronounced in place, which is the third case of Fowlie's Definition 5.3.

```qvr
export define type_allowed(w : String, y : String) : Bool !{} =
    return (w == "small" || w == "green" || w == "pp") && y == "n"

export define above(w : String, z : String) : Bool !{} =
    return w == z || (w == "small" && (z == "n" || z == "green")) || (w == "green" && z == "n")

define ranked(first : String, second : String, side : Side) : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let n <- lexical("n", Cat("n", End))
    let a <- lexical("a", Cat(first, End))
    let b <- lexical("b", Cat(second, End))
    let base <- A.begin(n)
    let inner <- A.ordered(rules, Transparent, side, type_allowed, above, a, base)
    let outer <- A.ordered(rules, Transparent, side, type_allowed, above, b, inner)
    let item <- A.project(outer)
    let det <- lexical("d", Sel(ByStatus, Separate, "n", Cat("d", End)))
    let phrase <- merge(rules, Pending, det, item)
    complete("d", phrase)

define ranked_three(first : String, second : String, third : String) : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let n <- lexical("n", Cat("n", End))
    let a <- lexical("a", Cat(first, End))
    let b <- lexical("b", Cat(second, End))
    let c <- lexical("c", Cat(third, End))
    let base <- A.begin(n)
    let inner <- A.ordered(rules, Transparent, ByStatus, type_allowed, above, a, base)
    let middle <- A.ordered(rules, Transparent, ByStatus, type_allowed, above, b, inner)
    let outer <- A.ordered(rules, Transparent, ByStatus, type_allowed, above, c, middle)
    let item <- A.project(outer)
    let det <- lexical("d", Sel(ByStatus, Separate, "n", Cat("d", End)))
    let phrase <- merge(rules, Pending, det, item)
    complete("d", phrase)

# The host bears a licensee, so it enters the store and the modifier is
# pronounced in place, as in the third case of Fowlie's Definition 5.3.
define moving_host() : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let ball <- lexical("ball", Cat("n", Lce("wh", End)))
    let green <- lexical("green", Cat("green", End))
    let base <- A.begin(ball)
    let modified <- A.ordered(rules, Transparent, ByStatus, type_allowed, above, green, base)
    let item <- A.project(modified)
    let det <- lexical("the", Sel(ByStatus, Separate, "n", Cat("d", End)))
    let phrase <- merge(rules, Pending, det, item)
    let c <- lexical("C", Sel(ByStatus, Separate, "d", Lic(Overt, "wh", Cat("c", End))))
    let clause <- merge(rules, Pending, c, phrase)
    let raised <- move(rules, clause)
    complete("c", raised)

test "ordered adjunction tracks the last comparable level while Merge sees the host" =
    expect ranked(first="green", second="small", side=ByStatus) == D.Some("dban")
    expect ranked(first="small", second="green", side=ByStatus) == D.None
    expect ranked(first="green", second="pp", side=ByStatus) == D.Some("danb")
    expect ranked(first="green", second="pp", side=OnLeft) == D.Some("dban")
    expect ranked(first="green", second="other", side=ByStatus) == D.None
    expect ranked_three(first="green", second="pp", third="small") == D.Some("dcanb")
    expect ranked_three(first="small", second="pp", third="green") == D.None

test "an ordered modifier stays in place when its host bears a licensee" =
    expect moving_host() == D.Some("ballCthegreen")
```

## Iterating an asymmetric operation

[`adjoin`](../adjunction.qvr.md#asymmetric-adjunction) is applied twice to one
host. The first adjunct is pronounced to the right of the host. The second
bears a licensee, and so it is stored and pronounced where a higher licensor
attracts it. The derivation uses the `Island` policy throughout, and so it
shows, for this one case, that the restriction on extraction from an adjunct
does not limit movement of the adjunct.

```qvr
define moving_adjunct() : D.Option[String] !{} =
    let rules <- Profiles.directional()
    let v <- lexical("v", Cat("v", End))
    let right <- lexical("r", Adj(OnRight, "v", End))
    let raised <- lexical("a", Adj(OnRight, "v", Lce("f", End)))
    let modified <- A.adjoin(rules, Island, Pending, right, v)
    let phrase <- A.adjoin(rules, Island, Pending, raised, modified)
    let h <- lexical("h", Sel(OnRight, Separate, "v", Lic(Overt, "f", Cat("s", End))))
    let selected <- merge(rules, Pending, h, phrase)
    let done <- move(rules, selected)
    complete("s", done)

test "asymmetric adjunction can iterate and the adjunct itself can move" =
    expect moving_adjunct() == D.Some("ahvr")
```

The [second set of minimal pairs](conformance_extensions.qvr.md) continues
with across-the-board extraction, remnants, requirements on adjuncts, proof
checking, and hypotheses.

## References

- Fowlie, M. (2013). Order and optionality: Minimalist Grammars with adjunction. *Proceedings of the 13th Meeting on the Mathematics of Language (MoL 13)*, 12–20. [aclanthology.org/W13-3002](https://aclanthology.org/W13-3002/)
- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)

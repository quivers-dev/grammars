---
title: "Extending the chart signatures"
description: "Three grammars built from the chart signatures: remnant-movement counts, Boolean membership with a local rule, and unification of hypotheses."
---

A grammar chooses among the chart signatures, and each choice changes what it derives. The [chart signatures](../chart.qvr.md) state rules without a
lexicon. A grammar is a deduction that extends the signatures it needs, adds
its lexical entries, declares its goal category with a `goal_category` fact,
and chooses a [semiring](https://quivers.dev/reference/qvr/semirings/) for the
weights.

This example builds three such grammars. The first counts the derivations of a
sentence with remnant movement. The second combines most of the signatures,
adds a local rule of its own, and uses Boolean weights to test membership. The
third changes the order of selection and the extraction policy to locate the
step at which two hypotheses can be identified. Each test checks the strings
it lists, and none is a claim about the language of its grammar as a whole.

The fence below imports the signatures and declares the vocabulary object
`Word` and the one-dimensional object `Count` in which a count is returned.

```qvr
import mg.chart as C
import mg.chart.spellout as Spellout
import mg.chart.attachment as Attachment
import std.semiring

object Word : FinSet 24
object Count : Real 1
```

## Remnant movement

The first grammar is that of
[Harkema (2000, Examples 1–2)](https://aclanthology.org/2000.iwpt-1.13/),
whose four words are the numerals *1* to *4*, with the following entries:

$$
1 :: {=}b\ a\ {-}p
\qquad
2 :: b\ {-}q
\qquad
3 :: {=}a\ {+}q\ d
\qquad
4 :: {=}d\ {+}p\ s
$$

Item *1* selects *2*, and both still have a licensee when *3* selects the
phrase they form, so two chains are waiting at once. Moving *2* to the
specifier of *3* yields *2 3* and leaves *1*, a phrase out of which *2* has
moved, in the store. Once *4* has selected the result, moving that remnant
yields *1 4 2 3*. In the chart, *3* selects the phrase headed by *1* with
`merge_moving`, which places an entry for *1* in front of the entry for *2*,
and so the store of the result records the two intervals separately.

The grammar is declared under the counting semiring, and its test expects
one derivation of *1 4 2 3*. The two controls expect none. The
first interchanges the middle two tokens, which violates the adjacency that
`move_final` requires, and the second removes one token. The
[recognizer](recognition.qvr.md) parses the same string with the same lexicon,
and a separate check in `checks/test_mg_formalisms.py` compares the chart and
the recognizer on all 24 permutations of the four words, of which only
*1 4 2 3* is accepted.

```qvr
# In Harkema's derivation, moving the remnant strands the material extracted at
# the first step, separating the two original categories.
deduction Remnant[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends C.Structural, C.Transparent, C.Shortest, C.Movement
    rule requested_goal : |- goal_category(S)
    atoms A, B, D, P, Q, one, two, three, four
    lexicon
        "1" : next(Sel(B), next(Cat(A), next(Lce(P), end))) = one
        "2" : next(Cat(B), next(Lce(Q), end)) = two
        "3" : next(Sel(A), next(Lic(Q), next(Cat(D), end))) = three
        "4" : next(Sel(D), next(Lic(P), next(Cat(S), end))) = four

program remnant : Word -> Count
    let chart = parse(Remnant, sentence)
    score count = chart.goal_weight()
    return count

test "remnant movement requires two distinct live chains" [numbers=float64, fuel=12000000] =
    expect remnant(sentence=["1", "4", "2", "3"]) == 1 within 1e-9
    expect remnant(sentence=["1", "2", "4", "3"]) == 0 within 1e-9
    expect remnant(sentence=["1", "4", "3"]) == 0 within 1e-9
```

## Specifiers and subextraction

A derived selector takes its specifier on the left under `Structural`, and a
specifier that holds a mover lets that mover out only under `Transparent`.
The two grammars below share one lexicon and differ only in the extraction
signature. The verb *v* selects the object *o* as its complement and then a
subject as its specifier, and the noun *pic* selects the wh word *wh*, which
must move to the clausal head *c*:

$$
\textit{wh} :: d\ {-}\mathit{wh}
\qquad
\textit{pic} :: {=}d\ d
\qquad
\textit{o} :: d
\qquad
\textit{v} :: {=}d\ {=}d\ v
\qquad
\textit{c} :: {=}v\ {+}\mathit{wh}\ s
\qquad
\textit{t} :: {=}v\ s
$$

Each grammar counts derivations. Below the declarative head *t*, the
saturated subject *o* precedes *v o* in *t o v o*, with one derivation, and
never follows it, as in *t v o o*. In
*wh c pic v o*, the subject *pic* holds the mover *wh*, which *c* attracts
out of it: `Open`, with transparent specifiers, derives the string once, and
`Closed`, with specifier islands, does not derive it. Both grammars still
derive *wh c v o*, in which the wh word is the object and moves out of a
complement, which neither policy restricts.

```qvr
deduction Open[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends C.Structural, C.Transparent, C.Shortest, C.Movement
    rule requested_goal : |- goal_category(S)
    atoms D, V, Wh, word
    lexicon
        "wh" : next(Cat(D), next(Lce(Wh), end)) = word
        "pic" : next(Sel(D), next(Cat(D), end)) = word
        "o" : next(Cat(D), end) = word
        "v" : next(Sel(D), next(Sel(D), next(Cat(V), end))) = word
        "c" : next(Sel(V), next(Lic(Wh), next(Cat(S), end))) = word
        "t" : next(Sel(V), next(Cat(S), end)) = word

deduction Closed[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends C.Structural, C.SpecifierIsland, C.Shortest, C.Movement
    rule requested_goal : |- goal_category(S)
    atoms D, V, Wh, word
    lexicon
        "wh" : next(Cat(D), next(Lce(Wh), end)) = word
        "pic" : next(Sel(D), next(Cat(D), end)) = word
        "o" : next(Cat(D), end) = word
        "v" : next(Sel(D), next(Sel(D), next(Cat(V), end))) = word
        "c" : next(Sel(V), next(Lic(Wh), next(Cat(S), end))) = word
        "t" : next(Sel(V), next(Cat(S), end)) = word

program open_count : Word -> Count
    let chart = parse(Open, sentence)
    score count = chart.goal_weight()
    return count

program closed_count : Word -> Count
    let chart = parse(Closed, sentence)
    score count = chart.goal_weight()
    return count

test "a saturated specifier precedes a derived selector" [numbers=float64, fuel=12000000] =
    expect open_count(sentence=["t", "o", "v", "o"]) == 1 within 1e-9
    expect open_count(sentence=["t", "v", "o", "o"]) == 0 within 1e-9

test "only a transparent specifier lets its mover out" [numbers=float64, fuel=30000000] =
    expect open_count(sentence=["wh", "c", "pic", "v", "o"]) == 1 within 1e-9
    expect closed_count(sentence=["wh", "c", "pic", "v", "o"]) == 0 within 1e-9
    expect open_count(sentence=["wh", "c", "o", "v"]) == 1 within 1e-9
    expect closed_count(sentence=["wh", "c", "o", "v"]) == 1 within 1e-9
```

## Extending a signature

The second grammar combines directional selection and specifier islands and
adds the signatures for covert and rightward movement, adjunct islands,
hypotheses, and incorporation. It also adds a rule that no signature
has, which turns a `Pronoun` into a nominal:

$$
\frac{\mathrm{span}(i, j, \mathrm{Pronoun})}{\mathrm{span}(i, j, d)}\ \texttt{pronoun}
$$

A lexical entry of type `Pronoun` has no feature sequence, and so it can take
part in a derivation only through this rule, which turns it into a saturated
nominal. A grammar can add rules of this kind without changing the signatures
it extends.

The weights are Boolean, and a goal thus records only whether some derivation
exists. We do not count readings under this grammar, since a count would first
require determining whether the additional rules introduce spurious
ambiguity, that is, several chart derivations of one analysis.

The deduction `Consumer` declares this grammar. Its entries are introduced
with the tests that use them.

```qvr
deduction Consumer[W = std.semiring.Boolean] : Word -> Word [start=S]
    extends C.Directional, C.SpecifierIsland, C.Shortest, C.Movement, Spellout.Covert, Spellout.Rightward, Attachment.AdjunctIsland, Attachment.Hypotheses, Attachment.Incorporation
    rule requested_goal : |- goal_category(S)
    atoms D, V, Case, Wh, Pronoun, lexeme
    rule pronoun : span(I, J, Pronoun) |- span(I, J, next(Cat(D), end))
    lexicon
        "d" : Pronoun = lexeme
        "left" : next(LeftSel(D), next(Cat(S), end)) = lexeme
        "object" : next(Cat(D), next(Lce(Case), end)) = lexeme
        "weak" : next(RightSel(D), next(Weak(Case), next(Cat(S), end))) = lexeme
        "strong" : next(RightSel(D), next(Lic(Case), next(Cat(S), end))) = lexeme
        "wh" : next(Cat(D), next(Lce(Case), next(Lce(Wh), end))) = lexeme
        "raise" : next(RightSel(D), next(Lic(Case), next(Weak(Wh), next(Cat(S), end)))) = lexeme
        "post" : next(Cat(D), next(Lce(Post(S)), end)) = lexeme
        "adv" : next(AdjRight(S), end) = lexeme
        "clause" : next(Cat(S), end) = lexeme
        "and" : Conj(S) = lexeme
        "prefix" : next(Prefix(V), next(Cat(S), end)) = lexeme
        "suffix" : next(Suffix(V), next(Cat(S), end)) = lexeme
        "v" : next(RightSel(D), next(Cat(V), end)) = lexeme
        "which" : next(Cat(D), next(Lce(Wh), end)) = lexeme
        "both" : next(RightSel(D), next(LeftSel(D), next(Lic(Case), next(Lic(Wh), next(Cat(S), end))))) = lexeme
        "andv" : Conj(V) = lexeme
        "gap" : next(Gap(D, next(Lce(Case), next(Lce(Wh), end))), next(Lic(Case), next(Cat(V), end))) = lexeme
        "bare" : next(Gap(D, next(Lce(Wh), end)), next(Cat(V), end)) = lexeme
        "c" : next(RightSel(V), next(Lic(Wh), next(Cat(S), end))) = lexeme
        "dup" : next(RightSel(D), next(LeftSel(D), next(Lic(Case), next(Lic(Case), next(Cat(S), end))))) = lexeme
```

## Reading the Boolean goals

Since the grammar has one goal category, at most one goal spans the input,
and it suffices to inspect the first weighted item that `Consumer.goals`
returns. An empty list means that the grammar rejects the string. The fence
below defines `accepted`, which reads that item, and the helpers `two` and
`three`, which return whether a string of two or three tokens is accepted.

```qvr
define accepted(rows : Consumer.WeightedItems) : Bool !{} =
    case rows
        Consumer.weighted_cons(_, weight, _) =>
            return weight
        _ =>
            return false

define two(a : String, b : String) : Bool !{} =
    let goals <- Consumer.goals([a, b], Consumer.weighted_nil)
    accepted(goals)

define three(a : String, b : String, c : String) : Bool !{} =
    let goals <- Consumer.goals([a, b, c], Consumer.weighted_nil)
    accepted(goals)
```

## Pronunciation sites

The entries *weak* and *strong* select an object and check its case with a
covert (`Weak`) and an overt licensor, respectively. The object is pronounced
after *weak*, in its Merge position, and before *strong*, in the position to
which it moves; each of the reversed orders is rejected. When the object has
two licensees, as *wh* does, it can also be pronounced at the intermediate
position: *raise* checks its case overtly and its wh feature covertly.

The entry *post* has a rightward licensee for the start category. It is
pronounced to the right of the clause that *left* projects, and the clause is
still accepted as a sentence, as it could not be if the category targeted by
[rightward movement](../chart/spellout.qvr.md#rightward-movement) were
consumed.

Three tests follow. The first checks the `pronoun` rule with *d left* and its
reversal, and the other two check the pronunciation sites just described.

```qvr
test "a downstream Boolean chart extends selection with a local pronoun rule" [fuel=12000000] =
    expect two(a="d", b="left")
    expect not two(a="left", b="d")

test "the licensor determines where a chain can be pronounced" [fuel=12000000] =
    expect two(a="weak", b="object")
    expect not two(a="object", b="weak")
    expect two(a="object", b="strong")
    expect not two(a="strong", b="object")
    expect two(a="wh", b="raise")

test "a rightward mover targets the retained category" [fuel=12000000] =
    expect two(a="left", b="post")
    expect not two(a="post", b="left")
```

## Maintaining the category and the mover store

The next three tests concern operations that leave part of an item unchanged.
The adverb *adv* attaches only on the right of a clause, and the result is
still a clause; two saturated clauses coordinate. When *v* incorporates into
*prefix* or *suffix*, its complement *d* remains where it was, and the order
in which the complement precedes the incorporating head is rejected.

The last pair isolates the contribution of the exposed features to the
[combination](../chart.qvr.md#items-and-stores) of stores. Both strings
have two movers. In *which object both*, the movers expose different
licensees, and the head attracts each in turn. In *object object dup*, both
expose case, and no state with both in its store can be built. Without the
bound, the two case licensors of *dup* could attract the two objects in turn.

Three tests state these expectations.

```qvr
test "adjunction and saturated coordination preserve their host category" [fuel=12000000] =
    expect two(a="clause", b="adv")
    expect not two(a="adv", b="clause")
    expect three(a="clause", b="and", c="clause")

test "only the selected head incorporates" [fuel=12000000] =
    expect three(a="v", b="prefix", c="d")
    expect three(a="suffix", b="v", c="d")
    expect not three(a="v", b="d", c="prefix")

test "two matching case features cannot occupy distinct mover slots" [fuel=30000000] =
    expect three(a="which", b="object", c="both")
    expect not three(a="object", b="object", c="dup")
```

## A single wh phrase for two gaps

The string in (1) is an across-the-board question in miniature: each
occurrence of *v* selects the same overt occurrence of *which*.

1. *which c v andv v*

Each conjunct has a store with one wh chain whose interval is that of *which*,
and [coordination](../chart/attachment.qvr.md#conjuncts) keeps one copy of
the chain because the two intervals coincide. The clausal head thus attracts
*which* once. Pooling the two stores as Merge does would require two chains
that expose the same licensee, in violation of the Shortest Move Constraint.

The fence below defines `shared`, which places a filler and the head *c*
before two conjuncts joined by *andv*, and tests the string in (1).

```qvr
define shared(filler : String, left : String, right : String) : Bool !{} =
    let goals <- Consumer.goals([filler, "c", left, "andv", right], Consumer.weighted_nil)
    accepted(goals)

test "one overt wh phrase discharges a gap in each conjunct" [fuel=30000000] =
    expect shared(filler="which", left="v", right="v")
```

## Stores in different orders

Two conjuncts can hold the same movers and still list them in different
orders. The verb *vdn* selects its D argument before its N argument and *vnd*
selects them in the reverse order, so with two wh arguments the stores of the
two verb phrases contain the same pair of movers in opposite orders. Under a
capacity of two, the [walk](../chart/attachment.qvr.md#conjuncts) that
compares the stores should pair each mover with its counterpart wherever it
stands. The test counts one derivation for each of three strings: one with
two conjuncts in the same order, and two with conjuncts in opposite orders.

```qvr
deduction Paired[W = std.semiring.Counting] : Word -> Word [start=S, tolerance=0.0]
    extends C.Structural, C.Transparent, C.Movement, Attachment.Coordination
    rule requested_goal : |- goal_category(S)
    rule two_slots : |- capacity(succ(succ(zero)))
    atoms D, N, V, Wh, item
    lexicon
        "dwh" : next(Cat(D), next(Lce(Wh), end)) = item
        "nwh" : next(Cat(N), next(Lce(Wh), end)) = item
        "vdn" : next(Sel(D), next(Sel(N), next(Cat(V), end))) = item
        "vnd" : next(Sel(N), next(Sel(D), next(Cat(V), end))) = item
        "andv" : Conj(V) = item
        "c" : next(Sel(V), next(Lic(Wh), next(Lic(Wh), next(Cat(S), end)))) = item

program paired : Word -> Count
    let chart = parse(Paired, sentence)
    score count = chart.goal_weight()
    return count

test "coordination pairs two stores that hold the same movers in opposite orders once" [numbers=float64, fuel=30000000] =
    expect paired(sentence=["dwh", "nwh", "c", "vdn", "andv", "vdn"]) == 1 within 1e-9
    expect paired(sentence=["dwh", "nwh", "c", "vdn", "andv", "vnd"]) == 1 within 1e-9
    expect paired(sentence=["dwh", "nwh", "c", "vnd", "andv", "vdn"]) == 1 within 1e-9
```

## Requiring the same history at both gaps

The entries *gap* and *bare* both introduce a
[hypothesis](../chart/attachment.qvr.md#slash-features). By the time coordination
applies, both expose ${-}\mathit{wh}$, but they differ in type: *gap* assumed
an argument with ${-}\mathit{case}\ {-}\mathit{wh}$ and has checked its case,
while *bare* assumed an argument with ${-}\mathit{wh}$ alone.

The test first varies the filler. The phrase *wh*, which has both licensees,
discharges two *gap* hypotheses, and *which*, which lacks case, does not. It
then pairs a *gap* conjunct with a *bare* one, whose hypotheses cannot be
identified since their marks differ. The
[chain derivations](conformance_extensions.qvr.md#identifying-two-missing-expressions)
make the same contrasts over strings.

```qvr
test "a filler must match the full type of both hypotheses" [fuel=60000000] =
    expect shared(filler="wh", left="gap", right="gap")
    expect not shared(filler="which", left="gap", right="gap")
    expect not shared(filler="wh", left="gap", right="bare")
```

## Where hypotheses may unify

The third grammar is head-initial with transparent specifiers. Its two verbs
each introduce a hypothesis and select a verb phrase that contains another,
and they differ in when they check case:

$$
\textit{early} :: \mathrm{Gap}\ {+}\mathit{case}\ {=}v\ {+}\mathit{wh}\ s
\qquad
\textit{late} :: \mathrm{Gap}\ {=}v\ {+}\mathit{case}\ {+}\mathit{wh}\ s
$$

With *early*, the verb's own hypothesis has checked case before the embedded
clause is selected, and so the two hypotheses are identical when the stores
are pooled and `identify` merges them. With *late*, the verb's hypothesis
still exposes case at that point, and the two differ. Checking case afterward
would bring a second wh licensee into the store, and since identification is
not available at Move, the derivation is excluded. A grammar that identified
hypotheses at an intermediate Move would accept the string, and the test
detects this difference. The
[test of control](conformance_extensions.qvr.md#identifying-hypotheses-at-ordinary-merge)
gives the corresponding chain derivations.

The deduction `Control` declares the grammar, and its test parses the string
*w* verb *v* with each of the two verbs.

```qvr
deduction Control[W = std.semiring.Boolean] : Word -> Word [start=S]
    extends C.HeadInitial, C.Transparent, C.Shortest, Attachment.Hypotheses
    rule requested_goal : |- goal_category(S)
    atoms D, V, Case, Wh, lexeme
    lexicon
        "w" : next(Cat(D), next(Lce(Case), next(Lce(Wh), end))) = lexeme
        "v" : next(Gap(D, next(Lce(Case), next(Lce(Wh), end))), next(Lic(Case), next(Cat(V), end))) = lexeme
        "early" : next(Gap(D, next(Lce(Case), next(Lce(Wh), end))), next(Lic(Case), next(Sel(V), next(Lic(Wh), next(Cat(S), end))))) = lexeme
        "late" : next(Gap(D, next(Lce(Case), next(Lce(Wh), end))), next(Sel(V), next(Lic(Case), next(Lic(Wh), next(Cat(S), end))))) = lexeme

define control(verb : String) : Bool !{} =
    let goals <- Control.goals(["w", verb, "v"], Control.weighted_nil)
    case goals
        Control.weighted_cons(_, weight, _) =>
            return weight
        _ =>
            return false

test "hypotheses unify at Merge but not when intermediate Move creates a collision" [fuel=18000000] =
    expect control(verb="early")
    expect not control(verb="late")
```

For the same remnant-movement grammar parsed by search over strings, with a
proof returned, see the [recognition examples](recognition.qvr.md).

## References

- Harkema, H. (2000). A recognizer for minimalist grammars. *Proceedings of the Sixth International Workshop on Parsing Technologies*, 111–122. [aclanthology.org/2000.iwpt-1.13](https://aclanthology.org/2000.iwpt-1.13/)

---
title: "One lexicon under several calculi"
description: "Holds one lexicon fixed across NL, L, and LP charts to isolate association and exchange, then counts derivations."
---

A claim that a construction requires a particular structural rule is a claim about a pair of grammars: the same lexical entries derive the
construction with the rule and fail to derive it without. Such a pair supports
the claim only if the lexicon is held fixed, since otherwise a difference in
the derivable strings could be due to a difference in the entries.

This example makes the comparison with the
[sequent chart signatures](../chart.qvr.md), which let several grammars inherit
one lexicon. The entries below are used under the nonassociative calculus
$\mathbf{NL}$, the associative calculus $\mathbf{L}$, and the calculus
$\mathbf{LP}$ with exchange. Later sections add a structural rule for one mode,
test the unit, the additives, and the modalities within a single enriched
grammar, and finally count derivations in an application grammar. Each test
checks the strings it names, and the grammars are constructed for these tests.
They are not a fragment of English.

## Lexical choices

To use the same lexicon in several grammars, the atomic categories are declared
in a signature extending `Sequents`. Each grammar inherits the entries in
`Words` in the same order. Enclosing a lexical category in `Lex` distinguishes
an $S$ introduced by the lexicon from an $S$ derived in the chart, so that the
latter cannot serve as a further lexical axiom.

The entries include the name *Kim* of category $N$, the intransitive verb
*runs* of category $N \backslash S$, and a word *lift* of category
$(S/(N \backslash S)) \backslash S$, which seeks a type-lifted subject on its
left. The entries *ab*, *bz*, and *take* have the categories $A/B$, $B/Z$, and
$(A/Z) \backslash S$, and *flip* has $S/N$. The signature `Sentences` declares
$S$ as the goal category.

```qvr
import tlg as T
import tlg.chart as H
import tlg.multimodal as M
import std.semiring

object Word : FinSet 16
object Answer : Real 1

deduction signature Vocabulary
    extends H.Sequents
    atoms N, A, B, Z

deduction signature Sentences
    extends Vocabulary, H.Goals
    rule requested_goal : |- goal_category(S)

lexicon Words for Vocabulary
    atoms kim, runs, lifted, ab, bz, take, flip
    "Kim" : Lex(N) = kim
    "runs" : Lex(Bwd(S, N)) = runs
    "lift" : Lex(Bwd(S, Fwd(S, Bwd(S, N)))) = lifted
    "ab" : Lex(Fwd(A, B)) = ab
    "bz" : Lex(Fwd(B, Z)) = bz
    "take" : Lex(Bwd(S, Fwd(A, Z))) = take
    "flip" : Lex(Fwd(S, N)) = flip
```

## Two grammars

The two grammars differ in whether they admit reassociation, with `Tree`
extending $\mathbf{NL}$ and `Sequence` adding association. Since several paths
through the chart may lead to the same sequent, both grammars use
[Boolean saturation](../chart.qvr.md#saturation), and the program `tree`
encodes the Boolean result as 1 or 0. A third grammar, `Nouns`, declares $N$ in
place of $S$ as its goal category, so that *Kim* alone is accepted by `Nouns`
and not by `Tree`, while *Kim runs* shows the opposite pattern.

```qvr
deduction Tree[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Sentences, H.NL
    lexicon Words

deduction Sequence[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Sentences, H.L
    lexicon Words

deduction Nouns[W = std.semiring.Boolean] : Word -> Word [start=N, depth=16]
    extends Vocabulary, H.NL
    rule requested_goal : |- goal_category(N)
    lexicon Words

program tree : Word -> Answer
    let chart = parse(Tree, sentence)
    let ok = select(chart, 1.0, 0.0)
    return ok

program noun : Word -> Answer
    let chart = parse(Nouns, sentence)
    let ok = select(chart, 1.0, 0.0)
    return ok

test "the caller chooses the goal category" [numbers=float64] =
    expect noun(sentence=["Kim"]) == 1 within 1e-9
    expect tree(sentence=["Kim"]) == 0 within 1e-9
    expect noun(sentence=["Kim", "runs"]) == 0 within 1e-9
    expect tree(sentence=["Kim", "runs"]) == 1 within 1e-9
```

## Querying the checked chart

Pass an empty list of additional facts to `goals` to retrieve the complete goals
for an input. The two grammars generate distinct item types, so the constructors
are qualified by their grammar. In each test, `n` fixes the length of the word
tensor. The helpers `closed` and `flexible` report whether `Tree` and
`Sequence`, respectively, derive a goal for the whole input.

```qvr
define closed[n : Nat](words : String[Fin n]) : Bool !{} =
    let goals <- Tree.goals(words, Tree.weighted_nil)
    case goals
        Tree.weighted_cons(_, yes, _) =>
            return yes
        Tree.weighted_nil =>
            return false

define flexible[n : Nat](words : String[Fin n]) : Bool !{} =
    let goals <- Sequence.goals(words, Sequence.weighted_nil)
    case goals
        Sequence.weighted_cons(_, yes, _) =>
            return yes
        Sequence.weighted_nil =>
            return false
```

## Hypothetical reasoning

In *Kim runs*, the verb applies directly to the $N$ on its left. A derivation
of *Kim lift* must show that *Kim* has the lifted category that *lift* seeks,
by the following proof.

$$
\frac{\dfrac{N \vdash N \qquad S \vdash S}{N \circ N \backslash S \vdash S}\ {\backslash}L}{N \vdash S/(N \backslash S)}\ {/}R
$$

The $N$ first combines with a hypothetical $N \backslash S$ on its right to
give $S$, and discharging the hypothesis yields $S/(N \backslash S)$ from *Kim*
alone. The inference uses a right rule but no structural rule, and so it is
available in $\mathbf{NL}$. Neither derivation licenses reversing the order of
*Kim* and *runs*.

```qvr
test "a lexicon can require right introduction under NL" [numbers=float64] =
    expect tree(sentence=["Kim", "runs"]) == 1 within 1e-9
    expect closed(n=2, words=["Kim", "lift"])
    expect tree(sentence=["runs", "Kim"]) == 0 within 1e-9
```

## Isolating association

To satisfy the requirement that the last word take an $A/Z$ on its left, the
grammar must derive $A/Z$ from $A/B$ and $B/Z$. Introducing a hypothetical $Z$
gives $(A/B \circ B/Z) \circ Z$, which reassociates to
$A/B \circ (B/Z \circ Z)$ in $\mathbf{L}$. This makes $B/Z$ and $Z$ sisters
while preserving the order of the two functors. The string *ab bz take* is thus
derivable under `Sequence` and not under `Tree`, and reversing the two functors
fails under `Sequence` as well.

```qvr
test "the same lexicon distinguishes L from NL" [numbers=float64] =
    expect not closed(n=3, words=["ab", "bz", "take"])
    expect flexible(n=3, words=["ab", "bz", "take"])
    expect not flexible(n=3, words=["bz", "ab", "take"])
```

## An extension owned by the grammar

A grammar can add structural rules of its own to those of the package. The rule
`borrow_mobile` allows a conclusion at a plain fork to follow from a premise in
the mobile mode. The second lexicon adds entries for both the mobile and fixed
modes, which test the effect of a link restricted to one mode
([Hepple, 1995, §5](https://doi.org/10.3115/976973.976992)). It also adds entries that exercise the
unit, an empty argument, the additives, and the unary modalities. The helper
`admitted` reports whether the grammar `Enriched` derives a goal for the whole
input.

```qvr
deduction signature Extended
    extends Sentences, H.L, H.Modes, H.Brackets, H.Additives, H.Unit
    atoms mobile, fixed
    rule borrow_mobile : node(fork(plain, X, Y)) |- rewrite(fork(plain, X, Y), fork(mobile, X, Y))

lexicon Extra for Extended
    atoms mover, locked, unit_word, empty_arg, both_readings, choice, np, projected, protected, wrong, read_pair, makes_pair, fits, boxed_arg, unboxed_arg
    "mobile" : Lex(ModeFwd(mobile, S, N)) = mover
    "fixed" : Lex(ModeFwd(fixed, S, N)) = locked
    "unit" : Lex(Times(S, One)) = unit_word
    "empty" : Lex(Fwd(S, Fwd(A, A))) = empty_arg
    "both" : Lex(Meet(N, A)) = both_readings
    "choice" : Lex(Join(N, A)) = choice
    "also" : Lex(Join(N, N)) = np
    "some" : Lex(Bwd(S, Join(N, A))) = projected
    "ok" : Lex(Diamond(mobile, Boxed(mobile, S))) = protected
    "bad" : Lex(Diamond(mobile, Boxed(fixed, S))) = wrong
    "pair" : Lex(Fwd(S, Times(N, A))) = read_pair
    "a" : Lex(A) = makes_pair
    "fits" : Lex(Bwd(S, A)) = fits
    "boxed" : Lex(Bwd(S, Boxed(mobile, Diamond(mobile, N)))) = boxed_arg
    "unboxed" : Lex(Bwd(S, Boxed(mobile, N))) = unboxed_arg

lexicon Reach for Extended
    atoms mover_left, locked_left, lifts_right, lifts_left, packed, wants_packed, protected_meet, wants_meet, either_verb, mixed_verb, protected_join, wrong_join, empty_left_arg, unit_first, empty_second
    "mleft" : Lex(ModeBwd(mobile, S, N)) = mover_left
    "fleft" : Lex(ModeBwd(fixed, S, N)) = locked_left
    "lifts" : Lex(Bwd(S, ModeFwd(mobile, S, ModeBwd(mobile, S, N)))) = lifts_right
    "lifts-left" : Lex(Bwd(S, ModeBwd(mobile, S, ModeFwd(mobile, S, N)))) = lifts_left
    "mpair" : Lex(ModeTimes(mobile, N, ModeBwd(mobile, S, N))) = packed
    "wants-mpair" : Lex(Bwd(S, ModeTimes(mobile, N, A))) = wants_packed
    "ok-meet" : Lex(Diamond(mobile, Meet(Boxed(mobile, S), A))) = protected_meet
    "wants-meet" : Lex(Bwd(S, Meet(Join(N, A), N))) = wants_meet
    "either" : Lex(Join(Bwd(S, N), Bwd(S, N))) = either_verb
    "mixed" : Lex(Join(Bwd(S, N), Bwd(S, A))) = mixed_verb
    "ok-join" : Lex(Diamond(mobile, Join(Boxed(mobile, S), Boxed(mobile, S)))) = protected_join
    "bad-join" : Lex(Diamond(mobile, Join(Boxed(mobile, S), Boxed(fixed, S)))) = wrong_join
    "empty-left" : Lex(Bwd(S, Bwd(A, A))) = empty_left_arg
    "one-pair" : Lex(Fwd(S, Times(One, N))) = unit_first
    "pair-empty" : Lex(Fwd(S, Times(N, Fwd(A, A)))) = empty_second

deduction Enriched[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Extended
    lexicon Words, Extra, Reach

define admitted[n : Nat](words : String[Fin n]) : Bool !{} =
    let goals <- Enriched.goals(words, Enriched.weighted_nil)
    case goals
        Enriched.weighted_cons(_, yes, _) =>
            return yes
        Enriched.weighted_nil =>
            return false
```

## Checking the mode

Given `borrow_mobile`, the mobile slash should be able to take its argument at a
plain fork, provided the argument occurs on the appropriate side. The fixed
slash should still fail there. For the unary counit
$\Diamond_m \Box_m^{\downarrow} S \vdash S$, the test varies whether the two
modal indices agree: the entry *ok* has matching modes and derives $S$, while
*bad* pairs a mobile diamond with a fixed box and does not. A box on the goal
puts a bracket around the antecedent: *boxed* requires
$\Box_m^{\downarrow}\Diamond_m N$, which $N$ derives because
$\langle N \rangle^m \vdash \Diamond_m N$, and *unboxed* requires
$\Box_m^{\downarrow} N$, which $N$ does not derive, since nothing removes the
bracket from $\langle N \rangle^m$.

```qvr
test "a downstream mode postulate enables just the chosen residual" =
    expect admitted(n=2, words=["mobile", "Kim"])
    expect not admitted(n=2, words=["fixed", "Kim"])
    expect not admitted(n=2, words=["Kim", "mobile"])
    expect admitted(n=1, words=["ok"])
    expect not admitted(n=1, words=["bad"])
    expect admitted(n=2, words=["Kim", "boxed"])
    expect not admitted(n=2, words=["Kim", "unboxed"])
```

## Empty subproofs

The entry for *empty* requires an argument of type $A/A$, which is derivable
from the empty antecedent. The entry for *unit* has type $S \bullet \mathbf{1}$,
so that the unit must be eliminated to obtain $S$. The two longer strings
differ only in the order of the factors of the product that *pair* selects.

```qvr
test "empty proofs, product and unit are available inside a nonempty input" =
    expect admitted(n=1, words=["empty"])
    expect admitted(n=1, words=["unit"])
    expect admitted(n=3, words=["pair", "Kim", "a"])
    expect not admitted(n=3, words=["pair", "a", "Kim"])
```

## Sharing the context

If *runs* requires an $N$, an expression of category $N \wedge A$ can satisfy
that requirement by projection. An expression of category $N \vee A$ would
require the verb to accept $A$ as well, and so *choice runs* is not derivable.
Substituting $N \vee N$ checks that the difficulty lies with the second
disjunct.

When $N \vee A$ is itself the category that a functor requires, as with *some*,
an $N$ suffices to establish the disjunction by introduction, and so does an
$A$, through the right disjunct. *fits* requires an $A$, which $N \wedge A$
provides through its second conjunct.

```qvr
test "a join on the left requires both readings of the lexical item" =
    expect admitted(n=2, words=["both", "runs"])
    expect admitted(n=2, words=["also", "runs"])
    expect not admitted(n=2, words=["choice", "runs"])
    expect admitted(n=2, words=["Kim", "some"])
    expect admitted(n=2, words=["a", "some"])
    expect admitted(n=2, words=["both", "fits"])
```

## Every rule of the extension

The lexicon `Reach` gives each remaining rule of `Modes`, `Brackets`,
`Additives`, `EmptyAntecedents` and `Unit` an entry that derives $S$ only
through that rule. *mleft* is a leftward functor in the mobile mode, *lifts*
and *lifts-left* require a mode-specific division, and *mpair* and
*wants-mpair* hold and require a mode-specific product. *ok-meet* and *ok-join*
put an additive inside a bracket, *wants-meet* requires a conjunction, and
*either* and *mixed* put a disjunction on the right of a fork. *empty-left*,
*one-pair* and *pair-empty* saturate a leftward argument, the left factor and
the right factor of a product with the empty antecedent.

```qvr
test "each rule of the extension is reached by an entry" =
    expect admitted(n=2, words=["Kim", "mleft"])
    expect not admitted(n=2, words=["Kim", "fleft"])
    expect not admitted(n=2, words=["mleft", "Kim"])
    expect admitted(n=2, words=["Kim", "lifts"])
    expect admitted(n=2, words=["Kim", "lifts-left"])
    expect admitted(n=1, words=["mpair"])
    expect admitted(n=3, words=["Kim", "a", "wants-mpair"])
    expect not admitted(n=3, words=["a", "Kim", "wants-mpair"])
    expect admitted(n=1, words=["ok-meet"])
    expect admitted(n=2, words=["Kim", "wants-meet"])
    expect not admitted(n=2, words=["a", "wants-meet"])
    expect admitted(n=2, words=["Kim", "either"])
    expect not admitted(n=2, words=["Kim", "mixed"])
    expect admitted(n=1, words=["ok-join"])
    expect not admitted(n=1, words=["bad-join"])
    expect admitted(n=1, words=["empty-left"])
    expect admitted(n=2, words=["one-pair", "Kim"])
    expect admitted(n=2, words=["pair-empty", "Kim"])
```

## Adding exchange

The entry for *flip* takes an $N$ to its right by ordinary application. Holding
the two lexical assignments fixed while adding exchange should thus make *Kim
flip* derivable under `Free`, the grammar with exchange, and leave it
underivable under `Sequence`.

```qvr
deduction Free[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Sentences, H.LP
    lexicon Words

define commuting(words : String[Fin 2]) : Bool !{} =
    let goals <- Free.goals(words, Free.weighted_nil)
    case goals
        Free.weighted_cons(_, yes, _) =>
            return yes
        Free.weighted_nil =>
            return false

test "exchange is opt-in" =
    expect commuting(words=["Kim", "flip"])
    expect not flexible(n=2, words=["Kim", "flip"])
```

## Association and exchange as laws

A grammar can also add the structural laws directly to `H.NL`. `Lawful` extends
it with the view `H.associative_plain`, which contributes the law of
association, and `Permuted` extends it with `H.free_plain`, which contributes
both association and exchange. `Sequence` and `Free` inherit the same laws
through a [chart signature](../chart.qvr.md#association-and-permutation).

The test checks that `Lawful` gives the verdicts of `Sequence` on the two
orders of the composition and on *Kim flip*, and that `Permuted` accepts *Kim
flip* as `Free` does. It also checks three further cases: `Lawful` accepts
*Kim runs*, and `Permuted` accepts the composition and rejects *take* alone.

```qvr
deduction Lawful[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Sentences, H.NL, H.associative_plain
    lexicon Words

deduction Permuted[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Sentences, H.NL, H.free_plain
    lexicon Words

define lawful[n : Nat](words : String[Fin n]) : Bool !{} =
    let goals <- Lawful.goals(words, Lawful.weighted_nil)
    case goals
        Lawful.weighted_cons(_, yes, _) =>
            return yes
        Lawful.weighted_nil =>
            return false

define permuted[n : Nat](words : String[Fin n]) : Bool !{} =
    let goals <- Permuted.goals(words, Permuted.weighted_nil)
    case goals
        Permuted.weighted_cons(_, yes, _) =>
            return yes
        Permuted.weighted_nil =>
            return false

test "association and exchange apply directly through views" =
    expect lawful(n=3, words=["ab", "bz", "take"])
    expect not lawful(n=3, words=["bz", "ab", "take"])
    expect lawful(n=2, words=["Kim", "runs"])
    expect not lawful(n=2, words=["Kim", "flip"])
    expect permuted(n=2, words=["Kim", "flip"])
    expect permuted(n=3, words=["ab", "bz", "take"])
    expect not permuted(n=1, words=["take"])
```

## Counting derivations instead

To count derivations in the application fragment, extend the [weighted
signature](../../tlg.qvr.md#application-and-composition) `NonAssociative` and
assign categories without `Lex`. Application combines two nonempty spans into a
strictly longer span, and the only unary rule maps an alias to $N$, so the
grammar is acyclic and the
[counting semiring](https://quivers.dev/reference/stdlib/semiring.qvr/) yields
a finite number.

*Kim* can receive $N$ from a lexical entry or through `local_name`. This yields
two derivations of *Kim runs*, each of which requires *Kim* to precede *runs*.
The count of two is a property of this constructed lexicon.

```qvr
deduction Counted[W = std.semiring.Counting] : Word -> Word [start=S, depth=5]
    extends T.NonAssociative
    atoms N, alias, named, runs
    rule local_name : span(I, J, alias) |- span(I, J, N)
    lexicon
        "Kim" : N = named
        "Kim" : alias = named
        "runs" : Bwd(S, N) = runs

program count : Word -> Answer
    let chart = parse(Counted, sentence)
    score total = chart.goal_weight()
    return total

test "the same word can contribute through a local lexical rule" [numbers=float64] =
    expect count(sentence=["Kim", "runs"]) == 2 within 1e-9
    expect count(sentence=["runs", "Kim"]) == 0 within 1e-9
```

Composition, currying and product formation also combine spans into longer
ones or remove a product from a category, so the grammars that extend
`Associative` and `Lambek` count finitely as well. Since currying leaves
the span and the size of the category unchanged, `Paired` sets
`tolerance=0.0`, so that the chart stops only when successive counts agree
exactly. The rule `counit_arg` of the
[weighted modal rules](../multimodal.qvr.md) `Control` applies to its own
conclusion on the same span, so a grammar that extends `Control` has
infinitely many items, and `Moved` is finite only through its bound `depth=6`. In `Composed`, at each node of a bracketing of
*Kim must see Lee* exactly one of application and composition applies, so the
sentence has five derivations, one for each bracketing of four words, and
*Kim see Lee* has two. In
`Paired`, a functor that selects the product $N \bullet A$ applies to the
product of its two arguments or, after currying, to each in turn. `Unpaired`
has the lexicon of `Paired` under `Associative`, which has no product rules,
so *gives Kim red* has no derivation there. In `Moved`,
each of the three rules of `Control` lets a clause with a gap meet a pronoun
that selects $N / \Diamond\Box^{\downarrow} B$ on its left: `counit_arg` for a
rightward functor, `perm_arg` for a leftward one, and `x_comp` for a
rightward functor composed with a leftward functor over its result.

```qvr
deduction Composed[W = std.semiring.Counting] : Word -> Word [start=S, depth=6]
    extends T.Associative[n <= 1]
    atoms N, kim, must, see, lee
    lexicon
        "Kim" : Fwd(S, Bwd(S, N)) = kim
        "must" : Fwd(Bwd(S, N), Bwd(S, N)) = must
        "see" : Fwd(Bwd(S, N), N) = see
        "Lee" : N = lee

deduction Paired[W = std.semiring.Counting] : Word -> Word [start=S, depth=6, tolerance=0.0]
    extends T.Lambek[n <= 1]
    atoms N, A, gives, kim, red
    lexicon
        "gives" : Fwd(S, Tns(N, A)) = gives
        "Kim" : N = kim
        "red" : A = red

deduction Unpaired[W = std.semiring.Counting] : Word -> Word [start=S, depth=6]
    extends T.Associative[n <= 1]
    atoms N, A, gives, kim, red
    lexicon
        "gives" : Fwd(S, Tns(N, A)) = gives
        "Kim" : N = kim
        "red" : A = red

deduction Moved[W = std.semiring.Counting] : Word -> Word [start=S, depth=6]
    extends T.NonAssociative, M.Control
    atoms N, B, C, likes, seen, said, which, which_said
    lexicon
        "likes" : Fwd(N, B) = likes
        "seen" : Bwd(N, B) = seen
        "said" : Bwd(C, N) = said
        "which" : Bwd(S, Fwd(N, Dia(Box(B)))) = which
        "which-said" : Bwd(S, Fwd(C, Dia(Box(B)))) = which_said

program composed : Word -> Answer
    let chart = parse(Composed, sentence)
    score total = chart.goal_weight()
    return total

program paired : Word -> Answer
    let chart = parse(Paired, sentence)
    score total = chart.goal_weight()
    return total

program unpaired : Word -> Answer
    let chart = parse(Unpaired, sentence)
    score total = chart.goal_weight()
    return total

program moved : Word -> Answer
    let chart = parse(Moved, sentence)
    score total = chart.goal_weight()
    return total

test "composition, currying and structural control count their derivations" [numbers=float64] =
    expect composed(sentence=["Kim", "must", "see", "Lee"]) == 5 within 1e-9
    expect composed(sentence=["Kim", "see", "Lee"]) == 2 within 1e-9
    expect composed(sentence=["Lee", "Kim", "see"]) == 0 within 1e-9
    expect paired(sentence=["gives", "Kim", "red"]) == 2 within 1e-9
    expect paired(sentence=["gives", "red", "Kim"]) == 0 within 1e-9
    expect unpaired(sentence=["gives", "Kim", "red"]) == 0 within 1e-9
    expect moved(sentence=["likes", "which"]) == 1 within 1e-9
    expect moved(sentence=["seen", "which"]) == 1 within 1e-9
    expect moved(sentence=["likes", "said", "which-said"]) == 1 within 1e-9
    expect moved(sentence=["which", "likes"]) == 0 within 1e-9
    expect moved(sentence=["said", "likes", "which-said"]) == 0 within 1e-9
```

The comparisons above are made over strings. The [conformance tests](conformance.qvr.md) make the corresponding comparisons over
individual sequents with the [proof checker](../proof.qvr.md), where a
certificate shows which rule a derivation depends on.

## References

- Hepple, M. (1995). Mixing modes of linguistic description in categorial grammar. In *Seventh Conference of the European Chapter of the Association for Computational Linguistics*. Association for Computational Linguistics. [doi:10.3115/976973.976992](https://doi.org/10.3115/976973.976992)

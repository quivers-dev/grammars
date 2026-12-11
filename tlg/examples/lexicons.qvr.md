# One lexicon under several calculi

Suppose one word takes an N on its left and another takes an S/(N\S) in the same
position. Could a single lexical entry for *Kim* satisfy either requirement? In
nonassociative Lambek calculus (NL), an N suffices in both cases, though in the
second we need to reason about a hypothetical N\S.

We first ask which strings we can derive when we vary the calculus while keeping
the lexicon fixed. We then add a structural rule to one grammar and consider how
to count derivations in the application fragment.

## Lexical choices

To use the same lexicon in several grammars, we declare the atomic categories in
a signature extending `H.Sequents`. Each grammar inherits the entries in `Words`
in the same order. Enclosing a lexical category in `Lex` distinguishes an S
introduced by the lexicon from an S derived in the chart, so that the latter
cannot serve as a further lexical axiom.

```qvr
import tlg as T
import tlg.chart as H
import std.semiring

object Word : FinSet 16
object Answer : Real 1

deduction signature Vocabulary
    extends H.Sequents
    atoms N, A, B, Z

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
extending NL and `Sequence` adding association. Since a series of rotations can
return us to a previous tree, several paths through the chart may lead to the
same sequent. We thus use Boolean saturation in both grammars and encode this
Boolean result numerically in `tree`.

```qvr
deduction Tree[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Vocabulary, H.NL
    lexicon Words

deduction Sequence[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Vocabulary, H.L
    lexicon Words

program tree : Word -> Answer
    let chart = parse(Tree, sentence)
    let ok = select(chart, 1.0, 0.0)
    return ok
```

## Querying the checked chart

For a larger input, we can retrieve its complete goals by passing an empty list
of additional facts to the generated `goals` computation. The two grammars have
distinct item types, so we qualify the constructors by the grammar that generated
them. In the tests, `n` fixes the length of the word tensor.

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

In *Kim runs*, the verb applies directly to the N on its left. To derive *Kim
lift*, we first combine this same N with a hypothetical N\S on its right to
obtain S. Discharging the hypothesis yields S/(N\S) from *Kim* alone. Neither
derivation licenses reversing the order of *Kim* and *runs*.

```qvr
test "a lexicon can require right introduction under NL" [numbers=float64] =
    expect tree(sentence=["Kim", "runs"]) == 1 within 1e-9
    expect closed(n=2, words=["Kim", "lift"])
    expect tree(sentence=["runs", "Kim"]) == 0 within 1e-9
```

## Isolating association

To satisfy the requirement that the last word take an A/Z, we must be able to
derive A/Z from A/B and B/Z. Introducing a hypothetical Z gives us ((A/B, B/Z),
Z), which we can reassociate as (A/B, (B/Z, Z)) in L. This makes B/Z and Z
sisters while preserving the order of the two functors.

```qvr
test "the same lexicon distinguishes L from NL" [numbers=float64] =
    expect not closed(n=3, words=["ab", "bz", "take"])
    expect flexible(n=3, words=["ab", "bz", "take"])
    expect not flexible(n=3, words=["bz", "ab", "take"])
```

## An extension owned by the grammar

The local rule `borrow_mobile` licenses a premise in the mobile mode at a plain
fork, implementing one direction of the linkage in [Hepple (1995,
§5)](https://aclanthology.org/E95-1018/). A second lexicon adds entries for both
the mobile mode and the fixed mode, allowing us to test whether the latter
remains unaffected.

```qvr
deduction signature Extended
    extends Vocabulary, H.L, H.Modes, H.Brackets, H.Additives, H.Unit
    atoms mobile, fixed
    rule borrow_mobile : node(fork(plain, X, Y)) |- rewrite(fork(plain, X, Y), fork(mobile, X, Y))

lexicon Extra for Extended
    atoms mover, locked, unit_word, empty_arg, both_readings, choice, np, projected, protected, wrong, read_pair, makes_pair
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

deduction Enriched[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Extended
    lexicon Words, Extra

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
plain fork, provided the argument occurs on the appropriate side. The fixed slash
should still fail there. For the unary counit, we vary whether the two modal
indices agree.

```qvr
test "a downstream mode postulate enables just the chosen residual" =
    expect admitted(n=2, words=["mobile", "Kim"])
    expect not admitted(n=2, words=["fixed", "Kim"])
    expect not admitted(n=2, words=["Kim", "mobile"])
    expect admitted(n=1, words=["ok"])
    expect not admitted(n=1, words=["bad"])
```

## Empty subproofs

The entry for *empty* requires an argument of type A/A, which we can derive from
the empty antecedent. The entry for *unit* has type S · 1, so that we must
eliminate the unit to obtain S. In the two longer strings we vary only the order
of the factors of the product that *pair* selects.

```qvr
test "empty proofs, product and unit are available inside a nonempty input" =
    expect admitted(n=1, words=["empty"])
    expect admitted(n=1, words=["unit"])
    expect admitted(n=3, words=["pair", "Kim", "a"])
    expect not admitted(n=3, words=["pair", "a", "Kim"])
```

## Sharing the context

If *runs* requires an N, an expression of category N ∧ A can satisfy that
requirement by projection. An expression of category N ∨ A would require the verb
to accept A as well. Substituting N ∨ N lets us check that the difficulty lies
with the second disjunct.

What if N ∨ A itself occurs in the argument position of the verb’s category, as
it does for *some*? In that case an N suffices to establish the disjunction.

```qvr
test "a join on the left requires both readings of the lexical item" =
    expect admitted(n=2, words=["both", "runs"])
    expect admitted(n=2, words=["also", "runs"])
    expect not admitted(n=2, words=["choice", "runs"])
    expect admitted(n=2, words=["Kim", "some"])
```

## Adding exchange

The entry for *flip* takes an N to its right by ordinary application. Holding the
two lexical assignments fixed while adding exchange should thus make *Kim flip*
available alongside *flip Kim*.

```qvr
deduction Free[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Vocabulary, H.LP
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

## Counting derivations instead

To count derivations in the application fragment, extend `T.NonAssociative` and
assign categories directly, omitting `Lex`. Since application combines two
nonempty spans into a strictly longer span and the only unary rule maps an alias
to N, the resulting grammar is acyclic. Extending `T.Lambek` would also import
currying, in which case the compiler would require a policy for cyclic
dependencies.

In this lexicon *Kim* can receive N either directly or by the local rule for
names. We thus predict two derivations of *Kim runs*, both of which depend on the
order of the words.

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

---
title: "Finding and checking a proof"
description: "Uses the finite Boolean certificates of a CCG chart to find a proof of a sentence, check an offered proof against its input, and check one rule step."
---

A chart can find one proof of a sentence and check a proof that it is offered. The [proof checker](../proof.qvr.md) replays a derivation written as a `Proof` term against a lexical assignment. A Boolean chart provides the corresponding operations for its own rules through [finite Boolean witnesses](https://quivers.dev/reference/qvr/composable-deductions/#finite-boolean-witnesses): it can return a *certificate*, which is a finite proof whose leaves are lexical occurrences and whose nodes are labeled with rule instances, and it can check a certificate supplied from elsewhere. Since Quivers generates these operations from the rules of the chart, a certificate is checked against exactly the rules that the chart uses to parse. The examples below apply them to the first grammar of the [reading examples](readings.qvr.md), weighted in the Boolean semiring.

## A proof of a sentence

`Certificate.search` looks for a proof of a ground item, which here is the sentence category over the whole input. Its arguments are the tokens, a list of further facts (empty here), the goal, a limit on the number of items and a limit on the work. It returns `Proved` with a certificate at the first derivation of the item, and `Refuted` once the closure under the rules is complete without it.

`Certificate.check` replays an offered certificate against the input. A certificate found for one sentence is thus rejected for another, since its leaves refer to lexical entries at token positions and the entry for *Jo* is not an entry for *Mo*.

The fence below declares the grammar `Checked` and two functions. `proved` returns 1 if search finds a proof that replays against the same tokens, 0 if search refutes the sentence and a negative code otherwise. `transferred` finds a proof for one sentence and reports whether it replays against another.

```qvr
import categorial as C
import ccg.raising as G
import std.semiring
import ccg.proof as P
import ccg.rules as R
import ccg.normal_form as N
import grammar.sign as GS
import std.data as D
import std.syntax.lambda as L

object Token : FinSet 3

#! Quote each chart item as its category; a raising marker quotes as the
#! category that it raises, which is the category of the word.
meta define reading : Morph !{} =
    let s = MorphClause("Checked.S", ValueCall("C.Atom", SeqCons(ValueString("S"), SeqNil)))
    let np = MorphClause("Checked.NP", ValueCall("C.Atom", SeqCons(ValueString("NP"), SeqNil)))
    let fwd = MorphClause("Checked.Fwd", ValueCall("C.Forward", SeqCons(ValueCall("C.Plain", SeqNil), SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil)))))
    let bwd = MorphClause("Checked.Bwd", ValueCall("C.Backward", SeqCons(ValueCall("C.Plain", SeqNil), SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil)))))
    let right = MorphClause("Checked.RaiseRight", ValueVar("arg0"))
    let left = MorphClause("Checked.RaiseLeft", ValueVar("arg0"))
    let span = MorphClause("Checked.span", ValueVar("arg2"))
    return Morph(SeqCons(s, SeqCons(np, SeqCons(fwd, SeqCons(bwd, SeqCons(right, SeqCons(left, SeqCons(span, SeqNil))))))))

deduction Checked[W = std.semiring.Boolean] : Token -> Token [start=S] deriving (Quote[C.Category via reading])
    extends C.Application, C.HarmonicComposition[n <= 1], G.TypeRaising
    atoms NP
    lexicon
        "jo" : NP #[entry=jo]
        "jo" : RaiseRight(NP, S) #[entry=jo_raised]
        "likes" : Fwd(Bwd(S, NP), NP) #[entry=likes]
        "mo" : NP #[entry=mo]

#! 1 if search finds a proof that replays against the same tokens, 0 if
#! search refutes the sentence, and a negative code otherwise.
define proved(tokens : String[Fin 3]) : Int !{} =
    let goal = Checked.span(0, 3, Checked.S)
    let found <- Checked.Certificate.search(tokens, Checked.weighted_nil, goal, 1000, 100000)
    case found
        Checked.WitnessResult.Proved(proof) =>
            let replayed <- Checked.Certificate.check(tokens, Checked.weighted_nil, goal, proof)
            case replayed
                Checked.WitnessResult.Valid =>
                    return 1
                _ =>
                    return -1
        Checked.WitnessResult.Refuted =>
            return 0
        _ =>
            return -2

#! Find a proof for one sentence and replay it against another.
define transferred(found_for : String[Fin 3], offered_to : String[Fin 3]) : Bool !{} =
    let goal = Checked.span(0, 3, Checked.S)
    let found <- Checked.Certificate.search(found_for, Checked.weighted_nil, goal, 1000, 100000)
    case found
        Checked.WitnessResult.Proved(proof) =>
            let replayed <- Checked.Certificate.check(offered_to, Checked.weighted_nil, goal, proof)
            case replayed
                Checked.WitnessResult.Valid =>
                    return true
                _ =>
                    return false
        _ =>
            return false

test "search proves the sentence and refutes the verb-initial order" =
    expect proved(tokens=["jo", "likes", "mo"]) == 1
    expect proved(tokens=["likes", "jo", "mo"]) == 0

test "a certificate replays only against its own tokens" =
    expect transferred(found_for=["jo", "likes", "mo"], offered_to=["jo", "likes", "mo"])
    expect not transferred(found_for=["jo", "likes", "mo"], offered_to=["mo", "likes", "jo"])
```

The first test checks that search proves *Jo likes Mo*, that the certificate it returns replays, and that search refutes the verb-initial order *likes Jo Mo*. The second checks that the certificate found for *Jo likes Mo* replays against that sentence and is rejected for *Mo likes Jo*, in which a noun phrase again occupies each argument position.

## One rule step

`Certificate.check_step` checks a single rule application against premises that it takes as hypotheses, without searching for their proofs. It is the chart's counterpart of [licensing a binary step](../licensing.qvr.md). The premises must match the premises of the rule in order, with one substitution for the shared variables, and the conclusion must be the one the rule derives.

The test below applies `check_step` to the verb and object of the sentence above. It accepts forward application of the verb to the object with the verb phrase as conclusion, and it rejects three variants: the premises in the opposite order, the conclusion $S$, and the rule `backward_application` on the same premises.

```qvr
define step_holds(goal : Checked.Item, rule : String, first : Checked.Item, second : Checked.Item) : Bool !{} =
    let verdict <- Checked.Certificate.check_step(goal, rule, [first, second])
    case verdict
        Checked.WitnessResult.Valid =>
            return true
        _ =>
            return false

test "forward application licenses exactly its own conclusion" =
    let verb = Checked.span(1, 2, Checked.Fwd(Checked.Bwd(Checked.S, Checked.NP), Checked.NP))
    let object = Checked.span(2, 3, Checked.NP)
    let phrase = Checked.span(1, 3, Checked.Bwd(Checked.S, Checked.NP))
    expect step_holds(phrase, "forward_application", verb, object)
    expect not step_holds(phrase, "forward_application", object, verb)
    expect not step_holds(Checked.span(1, 3, Checked.S), "forward_application", verb, object)
    expect not step_holds(phrase, "backward_application", verb, object)
```

## The chart and the proof checker

A certificate of `Checked` and a [`Proof`](../proof.qvr.md#proofs-and-judgments)
record the same derivation in two forms. The function `skeleton` reads a
certificate as a proof term by cases on its rule constructors: an application
or a composition of degree one becomes a `Join` with the corresponding
history, a raising step becomes a `Raise` over the target of the category that
the step concludes, and a lexical leaf becomes `Word`. The proof checker then
replays the term against the signs of the words.

The first test below requires the proof checker to accept the proof term of
the certificate that search finds, for the sentence and for the span *jo likes*
of category $S/NP$, which only the raised subject composed with the verb
derives. The second compares the two counts of
derivations. `proofs` builds every proof of three words from the leaves that
the lexicon offers, a `Word` for each entry and a forward raising over $S$
where the lexicon has the raising marker, and from the four binary steps of the
chart under both bracketings. `hand_count` counts the proofs that the checker
accepts with $S$ as the derived category, under the policy `N.All` and a
permission function that admits every step, and `chart_count` counts the
derivations of a counting chart with the rules and lexicon of `Checked`. *Jo
likes Mo* has three derivations in both: the verb applies to the object and the
subject to the verb phrase, or the raised subject applies to the verb phrase,
or it composes with the verb and applies to the object.

```qvr
#! The target T of a raised category T/(T\\X) or T\\(T/X).
define raised_target(c : C.Category) : D.Option[C.Category] !{} =
    case c
        C.Forward(_, t, _) =>
            return D.Some(t)
        C.Backward(_, t, _) =>
            return D.Some(t)
        C.Atom(_) =>
            return D.None
        C.Featured(_, _) =>
            return D.None
        C.Tensor(_, _, _) =>
            return D.None
        C.Diamond(_, _) =>
            return D.None
        C.Boxed(_, _) =>
            return D.None
        C.One =>
            return D.None
        C.Meet(_, _) =>
            return D.None
        C.Join(_, _) =>
            return D.None

define joined(h : N.History, left : D.Option[P.Proof], right : D.Option[P.Proof]) : D.Option[P.Proof] !{} =
    case (left, right)
        (D.Some(x), D.Some(y)) =>
            return D.Some(P.Join(h, x, y))
        (D.Some(_), D.None) =>
            return D.None
        (D.None, _) =>
            return D.None

define raised(d : C.Direction, conclusion : Checked.Item, child : D.Option[P.Proof]) : D.Option[P.Proof] !{} =
    let c <- Checked.Item.quote(conclusion)
    let t <- raised_target(c)
    case (t, child)
        (D.Some(target), D.Some(x)) =>
            return D.Some(P.Raise(d, C.Plain, target, x))
        (D.Some(_), D.None) =>
            return D.None
        (D.None, _) =>
            return D.None

#! The proof term that a certificate of Checked records. A certificate
#! that rests on a caller's fact has no word to replay and gives None.
define skeleton(certificate : Checked.Certificate) : D.Option[P.Proof] !{} =
    case certificate
        Checked.Certificate.rule.forward_application(_, _, _, _, _, _, f, a) =>
            let x <- skeleton(f)
            let y <- skeleton(a)
            joined(N.B(C.Right, 0), x, y)
        Checked.Certificate.rule.backward_application(_, _, _, _, _, _, a, f) =>
            let x <- skeleton(a)
            let y <- skeleton(f)
            joined(N.B(C.Left, 0), x, y)
        Checked.Certificate.rule.forward_harmonic_1_Fwd(_, _, _, _, _, _, _, f, g) =>
            let x <- skeleton(f)
            let y <- skeleton(g)
            joined(N.B(C.Right, 1), x, y)
        Checked.Certificate.rule.backward_harmonic_1_Bwd(_, _, _, _, _, _, _, g, f) =>
            let x <- skeleton(g)
            let y <- skeleton(f)
            joined(N.B(C.Left, 1), x, y)
        Checked.Certificate.rule.raise_forward(conclusion, _, _, _, _, child) =>
            let x <- skeleton(child)
            raised(C.Right, conclusion, x)
        Checked.Certificate.rule.raise_backward(conclusion, _, _, _, _, child) =>
            let x <- skeleton(child)
            raised(C.Left, conclusion, x)
        Checked.Certificate.lexical(_, _, _) =>
            return D.Some(P.Word)
        Checked.Certificate.fact(_, _) =>
            return D.None

define permit(step : N.History, x : C.Category, y : C.Category) : D.Option[R.Crossing] !{} =
    return D.Some(R.Both)

define sign_of(token : String) : GS.Sign[C.Category] !{} =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    if token == "likes" then
        return GS.Paired(C.Forward(C.Plain, C.Backward(C.Plain, s, np), np), L.Const("likes", L.Unknown("v")))
    else
        return GS.Paired(np, L.Const(token, L.Base("e")))

define signs(tokens : String[Fin 3]) : D.List[GS.Sign[C.Category]] !{} =
    let a <- sign_of(tokens[0])
    let b <- sign_of(tokens[1])
    let c <- sign_of(tokens[2])
    return D.Cons(a, D.Cons(b, D.Cons(c, D.Nil)))

#! Whether the proof checker derives the category c from a proof term.
define derives(proof : P.Proof, words : D.List[GS.Sign[C.Category]], c : C.Category) : Bool !{} =
    let result <- P.check(R.Innermost, N.All, permit, proof, words)
    case result
        D.Some(GS.Paired(d, _)) =>
            C.Category.eq(d, c)
        D.None =>
            return false

#! Whether the proof checker derives S from a proof term.
define derives_s(proof : P.Proof, words : D.List[GS.Sign[C.Category]]) : Bool !{} =
    derives(proof, words, C.Atom("S"))

#! Whether search finds a certificate of S whose proof term the proof
#! checker accepts.
define skeleton_checks(tokens : String[Fin 3]) : Bool !{} =
    let goal = Checked.span(0, 3, Checked.S)
    let found <- Checked.Certificate.search(tokens, Checked.weighted_nil, goal, 1000, 100000)
    case found
        Checked.WitnessResult.Proved(certificate) =>
            let proof <- skeleton(certificate)
            let words <- signs(tokens)
            case proof
                D.Some(p) =>
                    derives_s(p, words)
                D.None =>
                    return false
        Checked.WitnessResult.Refuted =>
            return false
        Checked.WitnessResult.Incomplete(_) =>
            return false
        Checked.WitnessResult.Invalid_query(_) =>
            return false
        Checked.WitnessResult.Valid =>
            return false
        Checked.WitnessResult.Invalid_certificate(_, _) =>
            return false

deduction Counted[W = std.semiring.Counting] : Token -> Token [start=S]
    extends C.Application, C.HarmonicComposition[n <= 1], G.TypeRaising
    atoms NP
    lexicon
        "jo" : NP #[entry=jo]
        "jo" : RaiseRight(NP, S) #[entry=jo_raised]
        "likes" : Fwd(Bwd(S, NP), NP) #[entry=likes]
        "mo" : NP #[entry=mo]

object Answer : Real 1

program chart_count : Token -> Answer
    let chart = parse(Counted, sentence)
    score total = chart.goal_weight()
    return total

#! The proofs of one word that the lexicon offers.
define leaves(token : String) : D.List[P.Proof] !{} =
    if token == "jo" then
        return D.Cons(P.Word, D.Cons(P.Raise(C.Right, C.Plain, C.Atom("S"), P.Word), D.Nil))
    else
        return D.Cons(P.Word, D.Nil)

define histories() : D.List[N.History] !{} =
    return D.Cons(N.B(C.Right, 0), D.Cons(N.B(C.Left, 0), D.Cons(N.B(C.Right, 1), D.Cons(N.B(C.Left, 1), D.Nil))))

define joins(hs : D.List[N.History], left : D.List[P.Proof], right : D.List[P.Proof]) : D.List[P.Proof] !{} =
    case hs
        D.Nil =>
            return D.Nil
        D.Cons(h, rest) =>
            let here <- with_history(h, left, right)
            let later <- joins(rest, left, right)
            let joined_rows <- D.append[P.Proof](here, later)
            return joined_rows

define with_history(h : N.History, left : D.List[P.Proof], right : D.List[P.Proof]) : D.List[P.Proof] !{} =
    case left
        D.Nil =>
            return D.Nil
        D.Cons(l, rest) =>
            let row <- pairs(h, l, right)
            let more <- with_history(h, rest, right)
            let rows <- D.append[P.Proof](row, more)
            return rows

define pairs(h : N.History, l : P.Proof, right : D.List[P.Proof]) : D.List[P.Proof] !{} =
    case right
        D.Nil =>
            return D.Nil
        D.Cons(r, rest) =>
            let more <- pairs(h, l, rest)
            return D.Cons(P.Join(h, l, r), more)

#! Every proof of three words built from the offered leaves and the four
#! binary steps of the chart, under both bracketings.
define proofs(tokens : String[Fin 3]) : D.List[P.Proof] !{} =
    let a <- leaves(tokens[0])
    let b <- leaves(tokens[1])
    let c <- leaves(tokens[2])
    let hs <- histories()
    let ab <- joins(hs, a, b)
    let bc <- joins(hs, b, c)
    let left <- joins(hs, ab, c)
    let right <- joins(hs, a, bc)
    let all <- D.append[P.Proof](left, right)
    return all

define accepted(words : D.List[GS.Sign[C.Category]], candidates : D.List[P.Proof]) : Int !{} =
    case candidates
        D.Nil =>
            return 0
        D.Cons(proof, rest) =>
            let later <- accepted(words, rest)
            let derived <- derives_s(proof, words)
            if derived then
                return later + 1
            else
                return later

define hand_count(tokens : String[Fin 3]) : Int !{} =
    let words <- signs(tokens)
    let all <- proofs(tokens)
    accepted(words, all)

#! Whether search finds a certificate of S/NP over the first two words, which
#! only raising and forward composition derive, and the proof checker
#! derives S/NP from its proof term and the signs of those words.
define composed_checks(tokens : String[Fin 3]) : Bool !{} =
    let goal = Checked.span(0, 2, Checked.Fwd(Checked.S, Checked.NP))
    let found <- Checked.Certificate.search(tokens, Checked.weighted_nil, goal, 1000, 100000)
    case found
        Checked.WitnessResult.Proved(certificate) =>
            let proof <- skeleton(certificate)
            let a <- sign_of(tokens[0])
            let b <- sign_of(tokens[1])
            let words = D.Cons(a, D.Cons(b, D.Nil))
            case proof
                D.Some(p) =>
                    derives(p, words, C.Forward(C.Plain, C.Atom("S"), C.Atom("NP")))
                D.None =>
                    return false
        Checked.WitnessResult.Refuted =>
            return false
        Checked.WitnessResult.Incomplete(_) =>
            return false
        Checked.WitnessResult.Invalid_query(_) =>
            return false
        Checked.WitnessResult.Valid =>
            return false
        Checked.WitnessResult.Invalid_certificate(_, _) =>
            return false

test "the proof checker accepts the proof term of the certificate that search finds" =
    expect skeleton_checks(tokens=["jo", "likes", "mo"])
    expect skeleton_checks(tokens=["mo", "likes", "jo"])
    expect not skeleton_checks(tokens=["likes", "jo", "mo"])
    expect composed_checks(tokens=["jo", "likes", "mo"])
    expect not composed_checks(tokens=["mo", "likes", "jo"])

test "the proof checker and the chart count the same derivations" [numbers=float64] =
    expect hand_count(tokens=["jo", "likes", "mo"]) == 3
    expect chart_count(sentence=["jo", "likes", "mo"]) == 3 within 1e-9
    expect hand_count(tokens=["mo", "likes", "jo"]) == 1
    expect chart_count(sentence=["mo", "likes", "jo"]) == 1 within 1e-9
    expect hand_count(tokens=["likes", "jo", "mo"]) == 0
    expect chart_count(sentence=["likes", "jo", "mo"]) == 0 within 1e-9
```

A certificate check and the proof checker differ in which failure they report. Replay of a certificate checks the edge from a node to its premises before it descends into the premises, so the path it reports leads to the highest step that fails. The proof checker reports the first failure in the order in which it consumes the words, which is the leftmost failing subproof. No test on this page compares the two reports.

The two also differ in scope. A certificate concerns the rules of one chart, while the proof checker also takes a permission function, a normal-form policy and a list of type changes as values at run time. Each has a form that a chart states before it runs: a permission is a rule guard or a [mode](../modal.qvr.md), a policy is a signature such as [`NormalForm`](../normal_form.qvr.md#the-directional-restriction), whose correspondence with the policy `N.Eisner` the [extension example](extensions.qvr.md#the-directional-restriction-at-degree-one) tests, and a type change is a unary rule such as `bare_noun` in the same example.

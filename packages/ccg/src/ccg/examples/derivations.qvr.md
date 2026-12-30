---
title: "Minimal pairs of accepted and rejected proofs"
description: "Pairs accepted CCG certificates with minimally different refused ones to isolate the lexical entry, rule or restriction each relies on."
---

A change to a lexical entry, a rule or a restriction of the grammar can make an accepted proof fail. A proof here is a [certificate](../proof.qvr.md) of a Boolean chart: `Certificate.check` replays it against the tokens and the goal, and the [verdict reader](../proof.qvr.md#verdicts) reports whether it derives the goal and, if not, which step fails and why. The [chart examples](extensions.qvr.md) fix the sequence of words and count the proofs the grammar licenses. The tests here fix a proof instead, and each pairs an accepted certificate with minimally different ones that are refused. The last two sections read the meaning of each accepted proof and restrict the secondary premise of composition.

To relate the words of a proof by the arguments they fill, see the [dependency examples](dependencies.qvr.md).

## The local grammar

The grammar bounds composition at degree two and allows only harmonic instances in the forward direction. Backward crossed composition is possible if the two functors have the same target, a restriction of the kind that [Vijay-Shanker and Weir (1994)](https://doi.org/10.1007/BF01191624) allow a grammar to place on a rule, which [`SameTargetCrossed`](../../ccg.qvr.md#composition) states as rules. Substitution and D are unrestricted, D at degree one by [`Distribution`](../../ccg.qvr.md#two-ways-of-transmitting-an-argument) and at degree two by the rules `forward_distribution_mixed` and `backward_distribution_mixed`, which let the two transferred slashes differ in direction.

The grammar also has a single raising rule for a subject, to $S/(S\backslash NP)$, coordinates noun phrases around a word of category `Conj`, and attaches a comma as punctuation. `Checked` gives it a lexicon of single-letter words, and `Opposite` replaces the harmonic spine of degree two with its reading under `AnyOpposite`. `Bounded` states the policy that restricts raised and punctuated premises as the chart [`RaisingForm`](../normal_form.qvr.md#local-restrictions), and `Changing0` to `Changing2` hold zero, one and two unary type changes.

The signature `Spans` holds the rules that derive categories over intervals of words, which the chart for meanings [below](#counting-alternative-readings) shares. `Local` extends it with the shared-target rules and with one rule for each atom that derives the target of a category, and `Checked` is the chart whose certificates the tests check. Verdicts are compared with `==`, which compares the path and the reason of a rejection.

```qvr
import std.semiring
import std.data as D
import std.syntax.lambda as L
import categorial as C
import ccg as H
import ccg.raising as G
import ccg.normal_form as N
import ccg.proof as P
import ccg.readings as R
import ccg.semantics as S

object Token : FinSet 3

deduction signature Spans
    extends C.Application, C.HarmonicComposition[n <= 1], H.InnermostHarmonic, H.Substitution, H.CrossedSubstitution, H.Distribution, G.Punctuation
    atoms NP, N, Conj, x, y, z, w
    rule forward_distribution_mixed[i : C.Dir, j : C.Dir, e : C.Dir] : span(I, K, Fwd(X, j(i(Y, U), Z))), span(K, J, e(Y, W)) |- span(I, J, e(X, j(i(W, U), Z)))
    rule backward_distribution_mixed[i : C.Dir, j : C.Dir, e : C.Dir] : span(I, K, e(Y, W)), span(K, J, Bwd(X, j(i(Y, U), Z))) |- span(I, J, e(X, j(i(W, U), Z)))
    rules forward_distribution_mixed[i in {Fwd, Bwd}, j in {Fwd, Bwd}, e in {Fwd, Bwd}], backward_distribution_mixed[i in {Fwd, Bwd}, j in {Fwd, Bwd}, e in {Fwd, Bwd}]
    rule raise_subject : span(I, J, NP) |- span(I, J, Fwd(S, Bwd(S, NP)))
    rule coordinate_np : span(I, K, NP), span(K, M, Conj), span(M, J, NP) |- span(I, J, NP)

deduction signature Local
    extends Spans, H.SameTargetCrossed
    rules backward_same[n == 1, e in {Fwd}], backward_same_spine[e in {Fwd}]
    rule target_s : shape(S) |- target(S, S)
    rule target_np : shape(NP) |- target(NP, NP)
    rule target_n : shape(N) |- target(N, N)
    rule target_x : shape(x) |- target(x, x)
    rule target_y : shape(y) |- target(y, y)
    rule target_z : shape(z) |- target(z, z)
    rule target_w : shape(w) |- target(w, w)

deduction Checked[W = std.semiring.Boolean] : Token -> Token [start=S]
    extends Local
    lexicon
        "a" : NP #[entry=a]
        "f" : Bwd(S, NP) #[entry=f]
        "ra" : Fwd(S, Bwd(S, NP)) #[entry=ra]
        "fxy" : Fwd(x, y) #[entry=fxy]
        "gyzx" : Bwd(Fwd(y, z), x) #[entry=gyzx]
        "g3" : Fwd(Fwd(Fwd(y, z), x), x) #[entry=g3]
        "gyz" : Fwd(y, z) #[entry=gyz]
        "fbxy" : Bwd(x, y) #[entry=fbxy]
        "fbyy" : Bwd(y, y) #[entry=fbyy]
        "fsub" : Fwd(Bwd(x, y), z) #[entry=fsub]
        "fd" : Fwd(x, Bwd(y, z)) #[entry=fd]
        "gd" : Fwd(y, w) #[entry=gd]
        "fdd" : Fwd(x, Bwd(Fwd(y, x), z)) #[entry=fdd]
        "and" : Conj #[entry=conj]
        "b" : NP #[entry=b]
        "bn" : N #[entry=bn]
        "andnp" : NP #[entry=andnp]
        "," : Initial #[entry=comma_initial]
        "," : Final #[entry=comma_final]
        "gxwz" : Fwd(Fwd(x, w), z) #[entry=gxwz]
        "gwxz" : Fwd(Fwd(w, x), z) #[entry=gwxz]
        "fxwxw" : Bwd(Bwd(x, w), Fwd(x, w)) #[entry=fxwxw]
        "fxwwx" : Bwd(Bwd(x, w), Fwd(w, x)) #[entry=fxwwx]
        "pxyx" : Bwd(Bwd(x, y), x) #[entry=pxyx]
        "pyxx" : Bwd(Bwd(y, x), x) #[entry=pyxx]

deduction signature Opposite
    extends C.Application, C.HarmonicComposition[n <= 1], H.AnyOppositeHarmonic
    atoms x, y, z

deduction OppositeChecked[W = std.semiring.Boolean] : Token -> Token [start=S]
    extends Opposite
    lexicon
        "fxy" : Fwd(x, y) #[entry=fxy]
        "gyzx" : Bwd(Fwd(y, z), x) #[entry=gyzx]

deduction signature BoundedLocal
    extends N.RaisingForm
    atoms NP
    rule raise_subject_marked[p : N.Origin] : span(I, J, NP, p) |- span(I, J, Fwd(S, Bwd(S, NP)), fraised)
    rules raise_subject_marked[p in {plain, fcomp, bcomp, fraised, braised, opened}]

lexicon BoundedNames for BoundedLocal
    "a" : NP = plain
    "f" : Bwd(S, NP) = plain
    "ra" : Fwd(S, Bwd(S, NP)) = plain
    "and" : Conj = plain
    "b" : NP = plain
    "," : Initial = plain
    "," : Final = plain

deduction Bounded[W = std.semiring.Boolean] : Token -> Token [start=S]
    extends BoundedLocal
    lexicon BoundedNames

deduction signature Conversions
    extends C.Categorial
    atoms N, NP, changed

deduction Changing0[W = std.semiring.Boolean] : Token -> Token [start=NP]
    extends Conversions
    lexicon
        "an" : N #[entry=an]
        "a" : NP #[entry=a]

deduction Changing1[W = std.semiring.Boolean] : Token -> Token [start=NP]
    extends Conversions
    rule determine : span(I, J, N) |- changed(I, J, NP)
    lexicon
        "an" : N #[entry=an]
        "a" : NP #[entry=a]

deduction Changing2[W = std.semiring.Boolean] : Token -> Token [start=NP]
    extends Conversions
    rule determine : span(I, J, N) |- changed(I, J, NP)
    rule undetermine : span(I, J, NP) |- changed(I, J, N)
    lexicon
        "an" : N #[entry=an]
        "a" : NP #[entry=a]

#! A rejection of the root step.
define at_root(reason : String) : P.Verdict !{} =
    return P.Rejected(D.Nil, reason)

#! A rejection of the step at child i of the root.
define at_child(i : Int, reason : String) : P.Verdict !{} =
    return P.Rejected(D.Cons(i, D.Nil), reason)

define leaf(item : Checked.Item, position : Int, entry : Int) : Checked.Certificate !{} =
    return Checked.Certificate.lexical(item, position, entry)

define offered1(tokens : String[Fin 1], goal : Checked.Item, c : Checked.Certificate) : P.Verdict !{} =
    let r <- Checked.Certificate.check(tokens, Checked.weighted_nil, goal, c)
    P.verdict(Checked, r)

define offered2(tokens : String[Fin 2], goal : Checked.Item, c : Checked.Certificate) : P.Verdict !{} =
    let r <- Checked.Certificate.check(tokens, Checked.weighted_nil, goal, c)
    P.verdict(Checked, r)

define offered3(tokens : String[Fin 3], goal : Checked.Item, c : Checked.Certificate) : P.Verdict !{} =
    let r <- Checked.Certificate.check(tokens, Checked.weighted_nil, goal, c)
    P.verdict(Checked, r)

define searched2(tokens : String[Fin 2], goal : Checked.Item) : P.Verdict !{} =
    let r <- Checked.Certificate.search(tokens, Checked.weighted_nil, goal, 10000, 1000000, Checked.SearchOrder.Earliest)
    P.verdict(Checked, r)

define step(goal : Checked.Item, rule : String, first : Checked.Item, second : Checked.Item) : P.Verdict !{} =
    let r <- Checked.Certificate.check_step(goal, rule, [first, second])
    P.verdict(Checked, r)

define bleaf(item : Bounded.Item, position : Int, entry : Int) : Bounded.Certificate !{} =
    return Bounded.Certificate.lexical(item, position, entry)

define bounded2(tokens : String[Fin 2], goal : Bounded.Item, c : Bounded.Certificate) : P.Verdict !{} =
    let r <- Bounded.Certificate.check(tokens, Bounded.weighted_nil, goal, c)
    P.verdict(Bounded, r)

define bounded3(tokens : String[Fin 3], goal : Bounded.Item, c : Bounded.Certificate) : P.Verdict !{} =
    let r <- Bounded.Certificate.check(tokens, Bounded.weighted_nil, goal, c)
    P.verdict(Bounded, r)

define bounded_step1(goal : Bounded.Item, rule : String, first : Bounded.Item) : P.Verdict !{} =
    let r <- Bounded.Certificate.check_step(goal, rule, [first])
    P.verdict(Bounded, r)

define bounded_step2(goal : Bounded.Item, rule : String, first : Bounded.Item, second : Bounded.Item) : P.Verdict !{} =
    let r <- Bounded.Certificate.check_step(goal, rule, [first, second])
    P.verdict(Bounded, r)

define list4(a : P.Verdict, b : P.Verdict, c : P.Verdict, d : P.Verdict) : D.List[P.Verdict] !{} =
    return D.Cons(a, D.Cons(b, D.Cons(c, D.Cons(d, D.Nil))))

define list5(a : P.Verdict, b : P.Verdict, c : P.Verdict, d : P.Verdict, e : P.Verdict) : D.List[P.Verdict] !{} =
    return D.Cons(a, D.Cons(b, D.Cons(c, D.Cons(d, D.Cons(e, D.Nil)))))

define list6(a : P.Verdict, b : P.Verdict, c : P.Verdict, d : P.Verdict, e : P.Verdict, f : P.Verdict) : D.List[P.Verdict] !{} =
    return D.Cons(a, D.Cons(b, D.Cons(c, D.Cons(d, D.Cons(e, D.Cons(f, D.Nil))))))
```

## Surface order and lexical coverage

If a subject precedes a verb of category $S\backslash NP$, backward application takes the verb as its functor. The first verdict below accepts that certificate. The remaining four are refusals: a certificate that is the subject's leaf alone concludes another item than the goal, the same certificate offered for the subject alone cites a word that is not there, the reversed order puts the functor on the wrong side, and a step named `lexical` names no rule of the chart.

```qvr
define coverage() : D.List[P.Verdict] !{} =
    let s_np = Checked.span(0, 1, Checked.NP)
    let v_at_1 = Checked.span(1, 2, Checked.Bwd(Checked.S, Checked.NP))
    let goal = Checked.span(0, 2, Checked.S)
    let a <- leaf(s_np, 0, 0)
    let f <- leaf(v_at_1, 1, 1)
    let proof = Checked.Certificate.rule.backward_application(goal, 0, 1, Checked.NP, 2, Checked.S, a, f)
    let replayed1 <- offered2(["a", "f"], goal, proof)
    let v1 <- read_checked(replayed1, proof, "d1")
    let v2 <- offered2(["a", "f"], goal, a)
    let v3 <- offered1(["a"], goal, proof)
    let fr <- leaf(Checked.span(0, 1, Checked.Bwd(Checked.S, Checked.NP)), 0, 1)
    let ar <- leaf(Checked.span(1, 2, Checked.NP), 1, 0)
    let backwards = Checked.Certificate.rule.backward_application(goal, 0, 1, Checked.NP, 2, Checked.S, fr, ar)
    let v4 <- offered2(["f", "a"], goal, backwards)
    let v5 <- step(goal, "lexical", s_np, v_at_1)
    list5(v1, v2, v3, v4, v5)

define coverage_expected() : D.List[P.Verdict] !{} =
    let v2 <- at_root("certificate concludes a different query")
    let v3 <- at_child(1, "missing or different lexical occurrence")
    let v4 <- at_root("'backward_application' rejects premise 1")
    let v5 <- at_root("unknown deduction rule 'lexical'")
    list5(P.Valid, v2, v3, v4, v5)

test "binary direction and complete lexical coverage" =
    expect coverage() == coverage_expected()
```

## Distinguishing a lexical entry from a derived category

A lexical entry and an expression derived by raising can have the same category, $S/(S\backslash NP)$. In `Bounded`, the origin of the premise distinguishes them for the purposes of constraint 5 of [Hockenmaier and Bisk (2010, §4.2)](https://aclanthology.org/C10-1053/), which restricts the use of the result of type raising.

`Checked` accepts the certificate that raises the subject and applies it to the verb. `Bounded` has no instance of forward application whose primary premise has the origin `fraised`, so the same step is refused there as a rule that the chart lacks, while the certificate in which the same category is lexical is accepted. In the last verdict the raising rule is offered a target, $NP/(NP\backslash NP)$, that it does not conclude.

```qvr
define raised_shape() : D.List[P.Verdict] !{} =
    let raised_cat = Checked.Fwd(Checked.S, Checked.Bwd(Checked.S, Checked.NP))
    let verb_cat = Checked.Bwd(Checked.S, Checked.NP)
    let goal = Checked.span(0, 2, Checked.S)
    let a <- leaf(Checked.span(0, 1, Checked.NP), 0, 0)
    let f <- leaf(Checked.span(1, 2, verb_cat), 1, 1)
    let raised = Checked.Certificate.rule.raise_subject(Checked.span(0, 1, raised_cat), 0, 1, a)
    let proof = Checked.Certificate.rule.forward_application(goal, 0, 1, Checked.S, verb_cat, 2, raised, f)
    let replayed1 <- offered2(["a", "f"], goal, proof)
    let v1 <- read_checked(replayed1, proof, "d2")
    let bverb = Bounded.Bwd(Bounded.S, Bounded.NP)
    let braised = Bounded.Fwd(Bounded.S, bverb)
    let v2 <- bounded_step2(Bounded.span(0, 2, Bounded.S, Bounded.plain), "fwd_app_marked_fraised", Bounded.span(0, 1, braised, Bounded.fraised), Bounded.span(1, 2, bverb, Bounded.plain))
    let lra <- bleaf(Bounded.span(0, 1, braised, Bounded.plain), 0, 2)
    let lf <- bleaf(Bounded.span(1, 2, bverb, Bounded.plain), 1, 1)
    let bgoal = Bounded.span(0, 2, Bounded.S, Bounded.plain)
    let lexical = Bounded.Certificate.rule.fwd_app_marked_plain(bgoal, 0, 1, Bounded.S, bverb, 2, Bounded.plain, lra, lf)
    let v3 <- bounded2(["ra", "f"], bgoal, lexical)
    let wrong_cat = Checked.Fwd(Checked.NP, Checked.Bwd(Checked.NP, Checked.NP))
    let wrong = Checked.Certificate.rule.raise_subject(Checked.span(0, 1, wrong_cat), 0, 1, a)
    let v4 <- offered1(["a"], Checked.span(0, 1, wrong_cat), wrong)
    list4(v1, v2, v3, v4)

define raised_shape_expected() : D.List[P.Verdict] !{} =
    let v2 <- at_root("unknown deduction rule 'fwd_app_marked_fraised'")
    let v4 <- at_root("'raise_subject' concludes a different item")
    list4(P.Valid, v2, P.Valid, v4)

test "the same raised shape can be lexical or derived" =
    expect raised_shape() == raised_shape_expected()
```

## Restricting a rule instance

Since the grammar excludes crossed forward composition, the premises $X/Y$ and $(Y/Z)\backslash X$ combine in `Checked`, whose spine of degree two is harmonic under `Innermost`, and fail to combine in `OppositeChecked`, which classifies the same step as crossed. The first three verdicts check this pair: search refutes the goal in `OppositeChecked`, and the step is a rule that chart lacks.

The remaining three keep the direction of the rule fixed and vary one other property. A forward composition of degree three exceeds the bound of the grammar, so search refutes its result. A backward crossed composition of $Y/Z$ with $X\backslash Y$ is refuted because the targets $Y$ and $X$ differ, and replacing the primary premise with $Y\backslash Y$ makes the targets agree: search then proves the goal with a certificate whose root is the shared-target step, and that certificate replays.

```qvr
# Whether the root of a certificate is the shared-target step of degree one.
define same_target_root(c : Checked.Certificate) : Bool !{} =
    case c
        Checked.Certificate.rule.backward_same_1_Fwd(_, _, _, _, _, _, _, _, _, _, _, _) =>
            return true
        _ =>
            return false

define same_target(tokens : String[Fin 2], goal : Checked.Item) : P.Verdict !{} =
    let found <- Checked.Certificate.search(tokens, Checked.weighted_nil, goal, 10000, 1000000, Checked.SearchOrder.Earliest)
    case found
        Checked.WitnessResult.Proved(c) =>
            let root <- same_target_root(c)
            let r <- Checked.Certificate.check(tokens, Checked.weighted_nil, goal, c)
            let v <- P.verdict(Checked, r)
            let reading <- read_checked(v, c, "d3e")
            let replayed <- P.accepts(reading)
            if root && replayed then
                return P.Proved
            else
                return P.Malformed("wrong root, reading or replay")
        _ =>
            P.verdict(Checked, found)

define vetoes() : D.List[P.Verdict] !{} =
    let fxy = Checked.Fwd(Checked.x, Checked.y)
    let gyzx = Checked.Bwd(Checked.Fwd(Checked.y, Checked.z), Checked.x)
    let out = Checked.Bwd(Checked.Fwd(Checked.x, Checked.z), Checked.x)
    let goal = Checked.span(0, 2, out)
    let l1 <- leaf(Checked.span(0, 1, fxy), 0, 3)
    let l2 <- leaf(Checked.span(1, 2, gyzx), 1, 4)
    let proof = Checked.Certificate.rule.forward_spine_Fwd_Bwd(goal, 0, 1, Checked.x, Checked.y, 2, Checked.z, Checked.x, l1, l2)
    let replayed1 <- offered2(["fxy", "gyzx"], goal, proof)
    let v1 <- read_checked(replayed1, proof, "d3a")
    let ofxy = OppositeChecked.Fwd(OppositeChecked.x, OppositeChecked.y)
    let ogyzx = OppositeChecked.Bwd(OppositeChecked.Fwd(OppositeChecked.y, OppositeChecked.z), OppositeChecked.x)
    let oout = OppositeChecked.span(0, 2, OppositeChecked.Bwd(OppositeChecked.Fwd(OppositeChecked.x, OppositeChecked.z), OppositeChecked.x))
    let r2 <- OppositeChecked.Certificate.search(["fxy", "gyzx"], OppositeChecked.weighted_nil, oout, 10000, 1000000, OppositeChecked.SearchOrder.Earliest)
    let v2 <- P.verdict(OppositeChecked, r2)
    let r3 <- OppositeChecked.Certificate.check_step(oout, "forward_spine_Fwd_Bwd", [OppositeChecked.span(0, 1, ofxy), OppositeChecked.span(1, 2, ogyzx)])
    let v3 <- P.verdict(OppositeChecked, r3)
    let deep_out = Checked.Fwd(Checked.Fwd(Checked.Fwd(Checked.x, Checked.z), Checked.x), Checked.x)
    let v4 <- searched2(["fxy", "g3"], Checked.span(0, 2, deep_out))
    let v5 <- searched2(["gyz", "fbxy"], Checked.span(0, 2, Checked.Fwd(Checked.x, Checked.z)))
    let v6 <- same_target(["gyz", "fbyy"], Checked.span(0, 2, Checked.Fwd(Checked.y, Checked.z)))
    list6(v1, v2, v3, v4, v5, v6)

define vetoes_expected() : D.List[P.Verdict] !{} =
    let v3 <- at_root("unknown deduction rule 'forward_spine_Fwd_Bwd'")
    list6(P.Valid, P.Refuted, v3, P.Refuted, P.Refuted, P.Proved)

test "a grammar can veto particular instances of composition" =
    expect vetoes() == vetoes_expected()
```

The target of a functor is the target of its result, so the restriction also compares functors whose results are slash categories. In the first verdict below, the secondary premise $((x/w)/z)$ and the primary premise $(x\backslash w)\backslash(x/w)$ have the target $x$, and search proves $(x\backslash w)/z$ with the shared-target step at the root. In the second, the secondary premise $((w/x)/z)$ has the target $w$, and search refutes the same goal.

```qvr
define shared_targets() : D.List[P.Verdict] !{} =
    let result = Checked.span(0, 2, Checked.Fwd(Checked.Bwd(Checked.x, Checked.w), Checked.z))
    let v1 <- same_target(["gxwz", "fxwxw"], result)
    let v2 <- searched2(["gwxz", "fxwwx"], result)
    return D.Cons(v1, D.Cons(v2, D.Nil))

test "a functor's target is the target of its result" =
    expect shared_targets() == D.Cons(P.Proved, D.Cons(P.Refuted, D.Nil))
```

The spine rule `backward_same_spine` compares targets in the same way at degree two. With the secondary premise $(x/w)/z$, the primary premise $(x\backslash y)\backslash x$ has the target $x$ and search proves $((x\backslash y)/w)/z$, while $(y\backslash x)\backslash x$ has the target $y$ and search refutes $((y\backslash x)/w)/z$.

```qvr
define spine_targets() : D.List[P.Verdict] !{} =
    let shared = Checked.span(0, 2, Checked.Fwd(Checked.Fwd(Checked.Bwd(Checked.x, Checked.y), Checked.w), Checked.z))
    let apart = Checked.span(0, 2, Checked.Fwd(Checked.Fwd(Checked.Bwd(Checked.y, Checked.x), Checked.w), Checked.z))
    let v1 <- searched2(["gxwz", "pxyx"], shared)
    let v2 <- searched2(["gxwz", "pyxx"], apart)
    return D.Cons(v1, D.Cons(v2, D.Nil))

test "the spine rule also requires a shared target" =
    expect spine_targets() == D.Cons(P.Proved, D.Cons(P.Refuted, D.Nil))
```

## Comparing terms

In the [interpretation](../semantics.qvr.md#sharing-and-embedding) of substitution, $\lambda z.\ f\ z\ (g\ z)$, the same argument occurs twice. In that of D, $\lambda h.\ f\ (\lambda z.\ g\ (h\ z))$, the corresponding variable occurs within a second abstraction. The first test below accepts a certificate of each step and checks that the D step refuses the premises of the substitution. The degree-two D step, which introduces a further binder, is accepted, and the same premises are refused by D of degree one, which leaves an intervening slash between $g$ and its intended argument. The [readings](#reading-each-accepted-proof) below compare the terms.

If a lexical term contains a free variable at index zero, inserting that term under an abstraction without shifting its indices would bind the variable. The second test applies each term operation of [`ccg.semantics`](../semantics.qvr.md) to terms whose free variable has index zero and checks that, in the result, each occurrence of that variable has the number of enclosing binders as its index. It also checks that the term operation for composition is undefined at a negative degree and that for D at degree zero.

```qvr
define structures() : D.List[P.Verdict] !{} =
    let x = Checked.x
    let y = Checked.y
    let z = Checked.z
    let w = Checked.w
    let gyz = Checked.Fwd(y, z)
    let fsub = Checked.Fwd(Checked.Bwd(x, y), z)
    let g1 <- leaf(Checked.span(0, 1, gyz), 0, 6)
    let f1 <- leaf(Checked.span(1, 2, fsub), 1, 9)
    let sgoal = Checked.span(0, 2, Checked.Fwd(x, z))
    let sub = Checked.Certificate.rule.backward_crossed_substitution(sgoal, 0, 1, y, z, 2, x, g1, f1)
    let replayed1 <- offered2(["gyz", "fsub"], sgoal, sub)
    let v1 <- read_checked(replayed1, sub, "d4a")
    let fd = Checked.Fwd(x, Checked.Bwd(y, z))
    let gd = Checked.Fwd(y, w)
    let f2 <- leaf(Checked.span(0, 1, fd), 0, 10)
    let g2 <- leaf(Checked.span(1, 2, gd), 1, 11)
    let dgoal = Checked.span(0, 2, Checked.Fwd(x, Checked.Bwd(w, z)))
    let d1 = Checked.Certificate.rule.forward_distribution_1_Bwd_Fwd(dgoal, 0, 1, x, y, z, 2, w, f2, g2)
    let replayed2 <- offered2(["fd", "gd"], dgoal, d1)
    let v2 <- read_checked(replayed2, d1, "d4b")
    let v3 <- step(sgoal, "forward_distribution_1_Bwd_Fwd", Checked.span(0, 1, gyz), Checked.span(1, 2, fsub))
    let fdd = Checked.Fwd(x, Checked.Bwd(Checked.Fwd(y, x), z))
    let f3 <- leaf(Checked.span(0, 1, fdd), 0, 12)
    let lgoal = Checked.span(0, 2, Checked.Fwd(x, Checked.Bwd(Checked.Fwd(w, x), z)))
    let d2 = Checked.Certificate.rule.forward_distribution_mixed_Fwd_Bwd_Fwd(lgoal, 0, 1, x, y, x, z, 2, w, f3, g2)
    let replayed4 <- offered2(["fdd", "gd"], lgoal, d2)
    let v4 <- read_checked(replayed4, d2, "d4d")
    let v5 <- step(dgoal, "forward_distribution_1_Bwd_Fwd", Checked.span(0, 1, fdd), Checked.span(1, 2, gd))
    list5(v1, v2, v3, v4, v5)

define structures_expected() : D.List[P.Verdict] !{} =
    let v3 <- at_root("'forward_distribution_1_Bwd_Fwd' rejects premise 0")
    let v5 <- at_root("'forward_distribution_1_Bwd_Fwd' rejects premise 1")
    list5(P.Valid, P.Valid, v3, P.Valid, v5)

test "substitution and D have different argument structures" =
    expect structures() == structures_expected()
```

In the second test, the free variable of each premise has index zero, and each expected term writes that variable with the number of binders around it as its index. The constants `f` and `g` are the premises of D at degree zero.

```qvr
test "new binders cannot capture free variables in a lexical term" =
    let a = L.Lambda.Term.var(0)
    let b = L.Lambda.Term.var(1)
    let c = L.Lambda.Term.var(2)
    let f = L.Const("f", L.Unknown("f"))
    let g = L.Const("g", L.Unknown("g"))
    expect S.compose_term(2, a, a) == D.Some(L.Lam(L.Lam(L.App(c, L.App(L.App(c, b), a)))))
    expect S.compose_term(-1, a, a) == D.None
    expect S.substitute_term(a, a) == L.Lam(L.App(L.App(b, a), L.App(b, a)))
    expect S.distribute_term(a, a) == L.Lam(L.App(b, L.Lam(L.App(c, L.App(b, a)))))
    expect S.raise_term(L.Lam(L.App(a, b))) == L.Lam(L.App(a, L.Lam(L.App(a, c))))
    expect S.lifted_term(0, f, g) == D.None
```

## Conjunction, punctuation and type changing

The coordinator applies to the meanings of two conjuncts of the same category. The first test below accepts a coordination and refuses three variants: conjuncts whose categories differ, a middle word that is not a coordinator, and, in `Bounded`, the raising of a coordinated noun phrase, which that chart has no rule for.

Punctuation leaves the interpretation of the expression it attaches to unchanged. For a constituent flanked by two marks, the second test compares the two orders of attachment in [Hockenmaier and Bisk (2010, §4.2)](https://aclanthology.org/C10-1053/). `Checked` accepts the order that attaches the initial mark first, and `Bounded` refuses it and accepts the order that attaches the final mark first. The last verdict checks that a noun phrase cannot stand where the grammar requires a mark.

A unary type change is a rule of the chart, so a certificate can use only the changes that the chart declares, and a changed item is not an input to a further change. The third test accepts the converted item and refuses four variants: a word whose category is not the source, a change that `Changing1` does not declare, a second change applied to the result of the first in `Changing2`, and a change in `Changing0`, which declares none.

```qvr
define coordination() : D.List[P.Verdict] !{} =
    let np = Checked.NP
    let goal = Checked.span(0, 3, np)
    let a <- leaf(Checked.span(0, 1, np), 0, 0)
    let c <- leaf(Checked.span(1, 2, Checked.Conj), 1, 13)
    let b <- leaf(Checked.span(2, 3, np), 2, 14)
    let proof = Checked.Certificate.rule.coordinate_np(goal, 0, 1, 2, 3, a, c, b)
    let replayed1 <- offered3(["a", "and", "b"], goal, proof)
    let v1 <- read_checked(replayed1, proof, "d6")
    let bn <- leaf(Checked.span(2, 3, Checked.N), 2, 15)
    let mismatched = Checked.Certificate.rule.coordinate_np(goal, 0, 1, 2, 3, a, c, bn)
    let v2 <- offered3(["a", "and", "bn"], goal, mismatched)
    let cn <- leaf(Checked.span(1, 2, np), 1, 16)
    let no_coordinator = Checked.Certificate.rule.coordinate_np(goal, 0, 1, 2, 3, a, cn, b)
    let v3 <- offered3(["a", "andnp", "b"], goal, no_coordinator)
    let raised = Bounded.Fwd(Bounded.S, Bounded.Bwd(Bounded.S, Bounded.NP))
    let v4 <- bounded_step1(Bounded.span(0, 3, raised, Bounded.fraised), "raise_subject_marked_conjoined", Bounded.span(0, 3, Bounded.NP, Bounded.conjoined))
    list4(v1, v2, v3, v4)

define coordination_expected() : D.List[P.Verdict] !{} =
    let v2 <- at_root("'coordinate_np' rejects premise 2")
    let v3 <- at_root("'coordinate_np' rejects premise 1")
    let v4 <- at_root("unknown deduction rule 'raise_subject_marked_conjoined'")
    list4(P.Valid, v2, v3, v4)

define punctuation() : D.List[P.Verdict] !{} =
    let np = Checked.NP
    let goal = Checked.span(0, 3, np)
    let opener <- leaf(Checked.span(0, 1, Checked.Initial), 0, 17)
    let a <- leaf(Checked.span(1, 2, np), 1, 0)
    let closer <- leaf(Checked.span(2, 3, Checked.Final), 2, 18)
    let inner = Checked.Certificate.rule.initial(Checked.span(0, 2, np), 0, 1, 2, np, opener, a)
    let first = Checked.Certificate.rule.final(goal, 0, 2, np, 3, inner, closer)
    let replayed1 <- offered3([",", "a", ","], goal, first)
    let v1 <- read_checked(replayed1, first, "d7")
    let bnp = Bounded.NP
    let bopen <- bleaf(Bounded.span(0, 1, Bounded.Initial, Bounded.plain), 0, 5)
    let ba <- bleaf(Bounded.span(1, 2, bnp, Bounded.plain), 1, 0)
    let bclose <- bleaf(Bounded.span(2, 3, Bounded.Final, Bounded.plain), 2, 6)
    let opened = Bounded.Certificate.rule.initial_marked(Bounded.span(0, 2, bnp, Bounded.opened), 0, 1, Bounded.plain, 2, bnp, Bounded.plain, bopen, ba)
    let bfirst = Bounded.Certificate.rule.final_marked_plain(Bounded.span(0, 3, bnp, Bounded.plain), 0, 2, bnp, 3, Bounded.plain, opened, bclose)
    let v2 <- bounded3([",", "a", ","], Bounded.span(0, 3, bnp, Bounded.plain), bfirst)
    let closed = Bounded.Certificate.rule.final_marked_plain(Bounded.span(1, 3, bnp, Bounded.plain), 1, 2, bnp, 3, Bounded.plain, ba, bclose)
    let bsecond = Bounded.Certificate.rule.initial_marked(Bounded.span(0, 3, bnp, Bounded.opened), 0, 1, Bounded.plain, 3, bnp, Bounded.plain, bopen, closed)
    let v3 <- bounded3([",", "a", ","], Bounded.span(0, 3, bnp, Bounded.opened), bsecond)
    let n1 <- leaf(Checked.span(0, 1, np), 0, 0)
    let n2 <- leaf(Checked.span(1, 2, np), 1, 14)
    let nouns = Checked.Certificate.rule.initial(Checked.span(0, 2, np), 0, 1, 2, np, n1, n2)
    let v4 <- offered2(["a", "b"], Checked.span(0, 2, np), nouns)
    list4(v1, v2, v3, v4)

define punctuation_expected() : D.List[P.Verdict] !{} =
    let v2 <- at_root("'final_marked_plain' rejects premise 0")
    let v4 <- at_root("'initial' rejects premise 0")
    list4(P.Valid, v2, P.Valid, v4)

define changes() : D.List[P.Verdict] !{} =
    let an1 = Changing1.Certificate.lexical(Changing1.span(0, 1, Changing1.N), 0, 0)
    let goal1 = Changing1.changed(0, 1, Changing1.NP)
    let c1 = Changing1.Certificate.rule.determine(goal1, 0, 1, an1)
    let r1 <- Changing1.Certificate.check(["an"], Changing1.weighted_nil, goal1, c1)
    let replayed1 <- P.verdict(Changing1, r1)
    let v1 <- read_changed(replayed1, c1)
    let a1 = Changing1.Certificate.lexical(Changing1.span(0, 1, Changing1.NP), 0, 1)
    let c2 = Changing1.Certificate.rule.determine(goal1, 0, 1, a1)
    let r2 <- Changing1.Certificate.check(["a"], Changing1.weighted_nil, goal1, c2)
    let v2 <- P.verdict(Changing1, r2)
    let r3 <- Changing1.Certificate.check_step(Changing1.changed(0, 1, Changing1.N), "undetermine", [Changing1.span(0, 1, Changing1.NP)])
    let v3 <- P.verdict(Changing1, r3)
    let an2 = Changing2.Certificate.lexical(Changing2.span(0, 1, Changing2.N), 0, 0)
    let first = Changing2.Certificate.rule.determine(Changing2.changed(0, 1, Changing2.NP), 0, 1, an2)
    let goal2 = Changing2.changed(0, 1, Changing2.N)
    let twice = Changing2.Certificate.rule.undetermine(goal2, 0, 1, first)
    let r4 <- Changing2.Certificate.check(["an"], Changing2.weighted_nil, goal2, twice)
    let v4 <- P.verdict(Changing2, r4)
    let r5 <- Changing0.Certificate.check_step(Changing0.span(0, 1, Changing0.NP), "determine", [Changing0.span(0, 1, Changing0.N)])
    let v5 <- P.verdict(Changing0, r5)
    list5(v1, v2, v3, v4, v5)

define changes_expected() : D.List[P.Verdict] !{} =
    let v2 <- at_root("'determine' rejects premise 0")
    let v3 <- at_root("unknown deduction rule 'undetermine'")
    let v4 <- at_root("'undetermine' rejects premise 0")
    let v5 <- at_root("unknown deduction rule 'determine'")
    list5(P.Valid, v2, v3, v4, v5)

test "a coordinator contributes its meaning between matching conjuncts" =
    expect coordination() == coordination_expected()

test "punctuation keeps the content meaning and has a canonical attachment order" =
    expect punctuation() == punctuation_expected()

test "a type change must be a rule of the chart" =
    expect changes() == changes_expected()
```

## Reading each accepted proof

Two proofs may derive the same category over the same words and give it different terms. To check the term of a particular proof, the tests above first replay a certificate and then interpret that same certificate. For instance, `coverage` and `raised_shape` both derive $S$ over *a f*. The first applies the verb to the subject, and the second applies the raised subject to the verb, so their terms agree only after β-reduction.

The interpretation `certificate_term` assigns a term to each lexical entry and an [operation on terms](../readings.qvr.md#application-and-composition) or a [term builder](../readings.qvr.md#term-builders) to each rule instance. In backward composition the primary functor is the second premise, and so `left_compose` takes its premises in the opposite order from `right_compose`. The two further premises of a shared-target composition establish that the targets agree, and they contribute nothing to the term. The grammar for type change has its own certificates and thus its own interpretation, `changed_term`.

`read_checked` takes the verdict of a replay and the certificate that was replayed. When the verdict is `Valid`, it compares the term of that certificate with the expected term and returns `Malformed` if the two differ, and it returns any other verdict unchanged.

```qvr
define empty_reading() : L.Lambda.Term !{} =
    return L.Const("null", L.Unknown("_"))

define a_term() : L.Lambda.Term !{} =
    return L.Const("a", L.Base("e"))

#! The entry is the index into Checked's lexicon in declaration order.
define entry_term(item : Checked.Item, position : Int, entry : Int) : L.Lambda.Term !{} =
    let a <- a_term()
    if entry == 0 then
        return a
    else
        if entry == 1 then
            return L.Const("f", L.Unknown("p"))
        else
            if entry == 2 then
                R.raised(a)
            else
                if entry == 13 || entry == 16 then
                    return L.Const("and", L.Unknown("and"))
                else
                    if entry == 14 || entry == 15 then
                        return L.Const("b", L.Base("e"))
                    else
                        if entry == 17 || entry == 18 then
                            empty_reading()
                        else
                            if (entry >= 4 && entry <= 6) || entry == 11 || entry == 19 || entry == 20 then
                                gp()
                            else
                                fp()

define right_spine(f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    R.composed(R.Two, f, g)

define left_spine(g : L.Lambda.Term, f : L.Lambda.Term) : L.Lambda.Term !{} =
    R.composed(R.Two, f, g)

define crossed(g : L.Lambda.Term, f : L.Lambda.Term, tx : L.Lambda.Term, ty : L.Lambda.Term) : L.Lambda.Term !{} =
    R.left_compose(g, f)

define crossed_spine(g : L.Lambda.Term, f : L.Lambda.Term, tx : L.Lambda.Term, ty : L.Lambda.Term) : L.Lambda.Term !{} =
    left_spine(g, f)

define left_shared(g : L.Lambda.Term, f : L.Lambda.Term) : L.Lambda.Term !{} =
    R.shared(f, g)

define right_d(f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    R.lifted(R.One, f, g)

define left_d(g : L.Lambda.Term, f : L.Lambda.Term) : L.Lambda.Term !{} =
    R.lifted(R.One, f, g)

define right_d2(f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    R.lifted(R.Two, f, g)

define left_d2(g : L.Lambda.Term, f : L.Lambda.Term) : L.Lambda.Term !{} =
    R.lifted(R.Two, f, g)

define join_np(a : L.Lambda.Term, c : L.Lambda.Term, b : L.Lambda.Term) : L.Lambda.Term !{} =
    return L.App(L.App(c, a), b)

define keep_first(a : L.Lambda.Term, b : L.Lambda.Term) : L.Lambda.Term !{} =
    return a

define keep_second(a : L.Lambda.Term, b : L.Lambda.Term) : L.Lambda.Term !{} =
    return b

define side_condition(a : L.Lambda.Term) : L.Lambda.Term !{} =
    empty_reading()

interpret certificate_term : Checked -> L.Lambda.Term
    axiom fact = empty_reading
    axiom lexical = entry_term
    rule forward_application = R.right_apply
    rule backward_application = R.left_apply
    rule forward_harmonic_1_Fwd = R.right_compose
    rule backward_harmonic_1_Bwd = R.left_compose
    rule forward_spine_Fwd_Fwd = right_spine
    rule forward_spine_Fwd_Bwd = right_spine
    rule backward_spine_Bwd_Fwd = left_spine
    rule backward_spine_Bwd_Bwd = left_spine
    rule backward_same_1_Fwd = crossed
    rule backward_same_spine_Fwd_Fwd = crossed_spine
    rule backward_same_spine_Fwd_Bwd = crossed_spine
    rule forward_substitution = R.shared
    rule backward_substitution = left_shared
    rule forward_crossed_substitution = R.shared
    rule backward_crossed_substitution = left_shared
    rule forward_distribution_1_Fwd_Fwd = right_d
    rule forward_distribution_1_Fwd_Bwd = right_d
    rule forward_distribution_1_Bwd_Fwd = right_d
    rule forward_distribution_1_Bwd_Bwd = right_d
    rule forward_distribution_mixed_Fwd_Fwd_Fwd = right_d2
    rule forward_distribution_mixed_Fwd_Fwd_Bwd = right_d2
    rule forward_distribution_mixed_Fwd_Bwd_Fwd = right_d2
    rule forward_distribution_mixed_Fwd_Bwd_Bwd = right_d2
    rule forward_distribution_mixed_Bwd_Fwd_Fwd = right_d2
    rule forward_distribution_mixed_Bwd_Fwd_Bwd = right_d2
    rule forward_distribution_mixed_Bwd_Bwd_Fwd = right_d2
    rule forward_distribution_mixed_Bwd_Bwd_Bwd = right_d2
    rule backward_distribution_1_Fwd_Fwd = left_d
    rule backward_distribution_1_Fwd_Bwd = left_d
    rule backward_distribution_1_Bwd_Fwd = left_d
    rule backward_distribution_1_Bwd_Bwd = left_d
    rule backward_distribution_mixed_Fwd_Fwd_Fwd = left_d2
    rule backward_distribution_mixed_Fwd_Fwd_Bwd = left_d2
    rule backward_distribution_mixed_Fwd_Bwd_Fwd = left_d2
    rule backward_distribution_mixed_Fwd_Bwd_Bwd = left_d2
    rule backward_distribution_mixed_Bwd_Fwd_Fwd = left_d2
    rule backward_distribution_mixed_Bwd_Fwd_Bwd = left_d2
    rule backward_distribution_mixed_Bwd_Bwd_Fwd = left_d2
    rule backward_distribution_mixed_Bwd_Bwd_Bwd = left_d2
    rule initial = keep_second
    rule final = keep_first
    rule raise_subject = R.raised
    rule coordinate_np = join_np
    rule observe = side_condition
    rule forward_parts_result = side_condition
    rule backward_parts_result = side_condition
    rule forward_target = keep_first
    rule backward_target = keep_first
    rule target_s = side_condition
    rule target_np = side_condition
    rule target_n = side_condition
    rule target_x = side_condition
    rule target_y = side_condition
    rule target_z = side_condition
    rule target_w = side_condition

define determine_term(t : L.Lambda.Term) : L.Lambda.Term !{} =
    return L.App(L.Const("det", L.Unknown("det")), t)

interpret changed_term : Changing1 -> L.Lambda.Term
    axiom fact = empty_reading
    axiom lexical = a_term
    rule determine = determine_term

define compare_term(v : P.Verdict, t : L.Lambda.Term, name : String) : P.Verdict !{} =
    let want <- expected_term(name)
    let same <- L.Lambda.Term.eq(t, want)
    if same then
        return v
    else
        return P.Malformed("unexpected reading of the checked certificate")

define read_checked(v : P.Verdict, c : Checked.Certificate, name : String) : P.Verdict !{} =
    case v
        P.Valid =>
            let t <- certificate_term(c)
            compare_term(v, t, name)
        _ =>
            return v

define read_changed(v : P.Verdict, c : Changing1.Certificate) : P.Verdict !{} =
    case v
        P.Valid =>
            let t <- changed_term(c)
            compare_term(v, t, "d8")
        _ =>
            return v
```

### Counting alternative readings

A certificate is one proof, and it does not say how many other proofs of the sentence yield the same term. To count them, the programs below interpret the [span proofs](../readings.qvr.md) of `Meanings`, a chart in the `LogProb` semiring that shares the rules of `Spans` with `Checked`. The two charts impose the same restriction on crossed composition. Where `Checked` derives the two targets as items, `Meanings` computes them in the conditions of its rules, by following the result of each slash down to an atom. A proof of `Meanings` is thus indexed by its span and category alone.

`Meanings` adds a unary span rule for the type change of `Changing1` and declares no start category, so `parse_proofs` lists the proofs of every category over the whole input. Each program awards 1 to a proof with the expected term, 0.1 to one whose term agrees only after β-reduction and 0.01 to any other proof. For the sentences tested, the integer part of the score thus counts the proofs with the expected term, and the comment above the tests accounts for the other proofs.

```qvr
object Count : Real 1

deduction Meanings[W = std.semiring.LogProb] : Token -> Token
    extends Spans
    rule determine : span(I, J, N) |- span(I, J, NP)
    rule backward_crossed_one : span(I, K, Fwd(Y, Z)), span(K, J, Bwd(X, Y)) |- span(I, J, Fwd(X, Z)) when target(X) == target(Y)
    rule backward_crossed_two[f : C.Dir] : span(I, K, f(Fwd(Y, U), V)), span(K, J, Bwd(X, Y)) |- span(I, J, f(Fwd(X, U), V)) when target(X) == target(Y)
    rules backward_crossed_two[f in {Fwd, Bwd}]
    lexicon
        "a" : NP #[entry=a]
        "f" : Bwd(S, NP) #[entry=f]
        "ra" : Fwd(S, Bwd(S, NP)) #[entry=ra]
        "fxy" : Fwd(x, y) #[entry=fxy]
        "gyzx" : Bwd(Fwd(y, z), x) #[entry=gyzx]
        "gyz" : Fwd(y, z) #[entry=gyz]
        "fbyy" : Bwd(y, y) #[entry=fbyy]
        "fsub" : Fwd(Bwd(x, y), z) #[entry=fsub]
        "fd" : Fwd(x, Bwd(y, z)) #[entry=fd]
        "gd" : Fwd(y, w) #[entry=gd]
        "fdd" : Fwd(x, Bwd(Fwd(y, x), z)) #[entry=fdd]
        "and" : Conj #[entry=conj]
        "b" : NP #[entry=b]
        "," : Initial #[entry=comma_initial]
        "," : Final #[entry=comma_final]
        "an" : N #[entry=an]

#! Follow the result of each slash to the atom it returns.
define target(c : Meanings.Item) : Meanings.Item !{} =
    case c
        Meanings.Fwd(a, _) =>
            target(a)
        Meanings.Bwd(a, _) =>
            target(a)
        _ =>
            return c

index map MeaningTypes : Meanings.Term -> R.Ty
    NP => R.Entity
    N => R.Entity
    S => R.Truth
    x => R.Entity
    y => R.Entity
    z => R.Entity
    w => R.Entity
    Conj => R.Conjunction
    Initial => R.Mark
    Final => R.Mark
    Fwd(a, b) => R.Arrow(b, a)
    Bwd(a, b) => R.Arrow(b, a)

define raise_np(m : R.Reading(R.Entity)) : R.Reading(R.Arrow(R.Arrow(R.Entity, R.Truth), R.Truth)) !{} =
    let t <- R.term[R.Entity](m)
    let raised <- S.raise_term(t)
    return R.Read(raised)

define det(m : R.Reading(R.Entity)) : R.Reading(R.Entity) !{} =
    let t <- R.term[R.Entity](m)
    return R.Read(L.App(L.Const("det", L.Unknown("det")), t))

define fp() : L.Lambda.Term !{} =
    return L.Const("f", L.Unknown("f"))

define gp() : L.Lambda.Term !{} =
    return L.Const("g", L.Unknown("g"))

define a_meaning() : R.Reading(R.Entity) !{} =
    return R.Read(L.Const("a", L.Base("e")))

define b_meaning() : R.Reading(R.Entity) !{} =
    return R.Read(L.Const("b", L.Base("e")))

define f_meaning() : R.Reading(R.Arrow(R.Entity, R.Truth)) !{} =
    return R.Read(L.Const("f", L.Unknown("p")))

define ra_meaning() : R.Reading(R.Arrow(R.Arrow(R.Entity, R.Truth), R.Truth)) !{} =
    return R.Read(L.Lam(L.App(L.Lambda.Term.var(0), L.Const("a", L.Base("e")))))

define fxy_meaning() : R.Reading(R.Arrow(R.Entity, R.Entity)) !{} =
    let t <- fp()
    return R.Read(t)

define gyzx_meaning() : R.Reading(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Entity))) !{} =
    let t <- gp()
    return R.Read(t)

define gyz_meaning() : R.Reading(R.Arrow(R.Entity, R.Entity)) !{} =
    let t <- gp()
    return R.Read(t)

define fbyy_meaning() : R.Reading(R.Arrow(R.Entity, R.Entity)) !{} =
    let t <- fp()
    return R.Read(t)

define fsub_meaning() : R.Reading(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Entity))) !{} =
    let t <- fp()
    return R.Read(t)

define fd_meaning() : R.Reading(R.Arrow(R.Arrow(R.Entity, R.Entity), R.Entity)) !{} =
    let t <- fp()
    return R.Read(t)

define gd_meaning() : R.Reading(R.Arrow(R.Entity, R.Entity)) !{} =
    let t <- gp()
    return R.Read(t)

define fdd_meaning() : R.Reading(R.Arrow(R.Arrow(R.Entity, R.Arrow(R.Entity, R.Entity)), R.Entity)) !{} =
    let t <- fp()
    return R.Read(t)

define conj_meaning() : R.Reading(R.Conjunction) !{} =
    return R.Read(L.Const("and", L.Unknown("and")))

define mark_meaning() : R.Reading(R.Mark) !{} =
    return R.Read(L.Const("null", L.Unknown("_")))

interpret meaning [reindex=MeaningTypes, mapped=t] : Meanings -> R.Reading(t)
    rule forward_application = R.forward_apply
    rule backward_application = R.backward_apply
    rule forward_harmonic = R.forward_compose_1
    rule backward_harmonic = R.backward_compose_1
    rule forward_spine = R.forward_compose_2
    rule backward_spine = R.backward_compose_2
    rule forward_substitution = R.forward_substitute
    rule backward_substitution = R.backward_substitute
    rule forward_crossed_substitution = R.forward_substitute
    rule backward_crossed_substitution = R.backward_substitute
    rule forward_distribution = R.forward_distribute_1
    rule backward_distribution = R.backward_distribute_1
    rule forward_distribution_mixed = R.forward_distribute_2
    rule backward_distribution_mixed = R.backward_distribute_2
    rule initial = R.initial
    rule final = R.final
    rule raise_subject = raise_np
    rule coordinate_np = R.coordinate
    rule determine = det
    rule backward_crossed_one = R.backward_compose_1
    rule backward_crossed_two = R.backward_compose_2
    axiom a = a_meaning
    axiom f = f_meaning
    axiom ra = ra_meaning
    axiom fxy = fxy_meaning
    axiom gyzx = gyzx_meaning
    axiom gyz = gyz_meaning
    axiom fbyy = fbyy_meaning
    axiom fsub = fsub_meaning
    axiom fd = fd_meaning
    axiom gd = gd_meaning
    axiom fdd = fdd_meaning
    axiom conj = conj_meaning
    axiom b = b_meaning
    axiom comma_initial = mark_meaning
    axiom comma_final = mark_meaning
    axiom an = an_meaning

define an_meaning() : R.Reading(R.Entity) !{} =
    return R.Read(L.Const("a", L.Base("e")))

deriving (Fold) for meaning.Proofs

# For each proof of a full-span category, 1 for an exact match to the
# expected term, 0.1 if only the beta normal forms agree, and
# 0.01 otherwise.
define agreeing(rows : meaning.Proofs, want : L.Lambda.Term) : Real !{} =
    meaning.Proofs.fold[Real](empty, step, rows)
where
    define empty(u : Unit) : Real !{} =
        return 0.0
    define step(row : meaning.proof_entry.Fields[Real]) : Real !{} =
        let meaning.proof_entry.fields[i, j, cat, t](proof, weight, rest) = row
        let value <- meaning[i, j, cat, t](proof)
        let m <- R.term[t](value)
        let same <- L.Lambda.Term.eq(m, want)
        let normal <- L.Lambda.Term.normalize(m)
        let expected <- L.Lambda.Term.normalize(want)
        let close <- L.Lambda.Term.eq(normal, expected)
        if same then
            return rest + 1.0
        else
            if close then
                return rest + 0.1
            else
                return rest + 0.01

# The expected terms for both the certificate and the span interpretation.
define expected_term(case_name : String) : L.Lambda.Term !{} =
    let a = L.Const("a", L.Base("e"))
    let b = L.Const("b", L.Base("e"))
    let fv = L.Const("f", L.Unknown("p"))
    let f <- fp()
    let g <- gp()
    let x0 = L.Lambda.Term.var(0)
    let x1 = L.Lambda.Term.var(1)
    let ra = L.Lam(L.App(x0, a))
    if case_name == "d1" then
        return L.App(fv, a)
    else
        if case_name == "d2" then
            return L.App(ra, fv)
        else
            if case_name == "d3a" then
                return L.Lam(L.Lam(L.App(f, L.App(L.App(g, x1), x0))))
            else
                if case_name == "d3e" then
                    return L.Lam(L.App(f, L.App(g, x0)))
                else
                    if case_name == "d4a" then
                        return L.Lam(L.App(L.App(f, x0), L.App(g, x0)))
                    else
                        if case_name == "d4b" then
                            return L.Lam(L.App(f, L.Lam(L.App(g, L.App(x1, x0)))))
                        else
                            if case_name == "d4d" then
                                return L.Lam(L.App(f, L.Lam(L.Lam(L.App(g, L.App(L.App(L.Lambda.Term.var(2), x1), x0))))))
                            else
                                if case_name == "d6" then
                                    return L.App(L.App(L.Const("and", L.Unknown("and")), a), b)
                                else
                                    if case_name == "d7" then
                                        return a
                                    else
                                        return L.App(L.Const("det", L.Unknown("det")), a)

program reading_d1 : Token -> Count
    let rows = parse_proofs(Meanings, sentence, 8, meaning)
    let want <- expected_term("d1")
    let n <- agreeing(rows, want)
    return n

program reading_d2 : Token -> Count
    let rows = parse_proofs(Meanings, sentence, 8, meaning)
    let want <- expected_term("d2")
    let n <- agreeing(rows, want)
    return n

program reading_d3a : Token -> Count
    let rows = parse_proofs(Meanings, sentence, 8, meaning)
    let want <- expected_term("d3a")
    let n <- agreeing(rows, want)
    return n

program reading_d3e : Token -> Count
    let rows = parse_proofs(Meanings, sentence, 8, meaning)
    let want <- expected_term("d3e")
    let n <- agreeing(rows, want)
    return n

program reading_d4a : Token -> Count
    let rows = parse_proofs(Meanings, sentence, 8, meaning)
    let want <- expected_term("d4a")
    let n <- agreeing(rows, want)
    return n

program reading_d4b : Token -> Count
    let rows = parse_proofs(Meanings, sentence, 8, meaning)
    let want <- expected_term("d4b")
    let n <- agreeing(rows, want)
    return n

program reading_d4d : Token -> Count
    let rows = parse_proofs(Meanings, sentence, 8, meaning)
    let want <- expected_term("d4d")
    let n <- agreeing(rows, want)
    return n

program reading_d6 : Token -> Count
    let rows = parse_proofs(Meanings, sentence, 8, meaning)
    let want <- expected_term("d6")
    let n <- agreeing(rows, want)
    return n

program reading_d7 : Token -> Count
    let rows = parse_proofs(Meanings, sentence, 8, meaning)
    let want <- expected_term("d7")
    let n <- agreeing(rows, want)
    return n

program reading_d8 : Token -> Count
    let rows = parse_proofs(Meanings, sentence, 8, meaning)
    let want <- expected_term("d8")
    let n <- agreeing(rows, want)
    return n

# The integer part counts the proofs with the expected term,
# one for each case but d7, where the marks around a bracket two ways and
# each bracketing has the expected term. The other proofs of a
# full-span category are explained case by case: d1, a raised subject
# applied to the verb (beta-equal, 0.1) and distributed over it (0.01); d2
# over "ra f", the raised subject distributed over the verb, and over
# "a f", where the raised route gives the expected term, the direct application
# (beta-equal) and the distributed one; d6, the raised noun phrase;
# d8, the noun itself and the raised noun phrase; d7, six proofs that
# raise a, a marked a or the whole span. In d3a the targets x and y
# differ, so backward crossed composition contributes nothing.
test "d1 over ['a', 'f']" [numbers=float64] =
    expect reading_d1(sentence=["a", "f"]) == 1.11 within 1e-9

test "d2 over ['ra', 'f']" [numbers=float64] =
    expect reading_d2(sentence=["ra", "f"]) == 1.01 within 1e-9

test "d2 over ['a', 'f']" [numbers=float64] =
    expect reading_d2(sentence=["a", "f"]) == 1.11 within 1e-9

test "d3a over ['fxy', 'gyzx']" [numbers=float64] =
    expect reading_d3a(sentence=["fxy", "gyzx"]) == 1.0 within 1e-9

test "d3e over ['gyz', 'fbyy']" [numbers=float64] =
    expect reading_d3e(sentence=["gyz", "fbyy"]) == 1.0 within 1e-9

test "d4a over ['gyz', 'fsub']" [numbers=float64] =
    expect reading_d4a(sentence=["gyz", "fsub"]) == 1.0 within 1e-9

test "d4b over ['fd', 'gd']" [numbers=float64] =
    expect reading_d4b(sentence=["fd", "gd"]) == 1.0 within 1e-9

test "d4d over ['fdd', 'gd']" [numbers=float64] =
    expect reading_d4d(sentence=["fdd", "gd"]) == 1.0 within 1e-9

test "d6 over ['a', 'and', 'b']" [numbers=float64] =
    expect reading_d6(sentence=["a", "and", "b"]) == 1.01 within 1e-9

test "d7 over [',', 'a', ',']" [numbers=float64] =
    expect reading_d7(sentence=[",", "a", ","]) == 2.06 within 1e-9

test "d8 over ['an']" [numbers=float64] =
    expect reading_d8(sentence=["an"]) == 1.02 within 1e-9
```

## Restricting the secondary premise

[Kuhlmann, Koller, and Satta (2010, §2.5, Figure 2)](https://aclanthology.org/P10-1055/) consider a grammar intended to generate $\lbrace a^n b^n c^n \mid n \ge 1 \rbrace$, a language that is not context-free. At $n = 2$, the unrestricted grammar `Pure6` derives both *aabbcc* and *ababcc*. `Restricted6` admits a composition of positive degree only with a secondary premise of the form $(b/c)\backslash a$ or $((b/c)/b)\backslash a$. Its signatures restrict the composition schemata that `Pure6` extends, by conditions on the parameters and the variables of each schema. Unifying the secondary category with the two forms gives two instances at degree one, two at degree two and one at degree three, for each direction of composition.

The certificate `p` of *aabbcc*, which composes $(s/c)/b$ with $(b/c)\backslash a$ at degree two, is accepted by both grammars. The derivation `q` of *ababcc* composes $(s/c)/b$ with $b/c$ at degree one, and the secondary premise $b/c$ has neither form. `Pure6` accepts `q`, and no certificate of `Restricted6` can state it, since no rule of that chart takes $b/c$ as its secondary premise. The restriction does not exclude the string, though: search finds another certificate of *ababcc* in `Restricted6`. In the source, generalized composition includes application as its instance of degree zero, and the authors say that under the restriction their grammar "would generate exactly" $a^n b^n c^n$. `Restricted6` restricts only the compositions of positive degree and leaves application unrestricted. It thus differs from that grammar, and application alone derives *ababcc* in it: $b/c$ takes the first *c* to give $b$, which $(s/c)/b$ then takes. A proof that a restricted grammar generates the intended language would require a separate argument about the set of strings it derives, and the restriction illustrated here leaves that question open.

```qvr
object Six : FinSet 6

# Each constraint names a variable of the schema it restricts. Z_1 is
# the argument of the first uniform slash. V occurs in both mixed
# schemata, so RestrictPairs leaves degree three to Shapes.
deduction signature RestrictUniform
    extends H.GeneralizedComposition[n == 1 && e == Bwd && Z_1 == a && (Y == Fwd(b, c) || Y == Fwd(Fwd(b, c), b))]
    atoms a, b, c

deduction signature RestrictPairs
    extends RestrictUniform[n == 3 || (e == Fwd && f == Bwd && V == a && (Fwd(Y, U) == Fwd(b, c) || Fwd(Y, U) == Fwd(Fwd(b, c), b)))]

deduction signature Shapes
    extends RestrictPairs[e == Fwd && f == Fwd && g == Bwd && W == a && Fwd(Fwd(Y, U), V) == Fwd(Fwd(b, c), b)]

deduction Pure6[W = std.semiring.Boolean] : Six -> Six [start=s, depth=10]
    extends C.Application, H.GeneralizedComposition
    atoms a, b, c, s
    lexicon
        "a" : a #[entry=a]
        "b" : Bwd(Fwd(Fwd(s, c), b), a) #[entry=b_long]
        "b" : Bwd(Fwd(b, c), a) #[entry=b_short]
        "c" : c #[entry=c]

deduction Restricted6[W = std.semiring.Boolean] : Six -> Six [start=s, depth=10]
    extends Shapes
    atoms s
    lexicon
        "a" : a #[entry=a]
        "b" : Bwd(Fwd(Fwd(s, c), b), a) #[entry=b_long]
        "b" : Bwd(Fwd(b, c), a) #[entry=b_short]
        "c" : c #[entry=c]

# The proof p of aabbcc as a certificate of Restricted6: (a (a ((s/c)/b)\a) composed at degree two with (b/c)\a,
# then two forward applications to c.
define p_certificate() : Restricted6.Certificate !{} =
    let a = Restricted6.a
    let b = Restricted6.b
    let c = Restricted6.c
    let s = Restricted6.s
    let sc = Restricted6.Fwd(s, c)
    let scb = Restricted6.Fwd(sc, b)
    let scc = Restricted6.Fwd(sc, c)
    let a0 = Restricted6.Certificate.lexical(Restricted6.span(0, 1, a), 0, 0)
    let a1 = Restricted6.Certificate.lexical(Restricted6.span(1, 2, a), 1, 0)
    let m2 = Restricted6.Certificate.lexical(Restricted6.span(2, 3, Restricted6.Bwd(scb, a)), 2, 1)
    let l3 = Restricted6.Certificate.lexical(Restricted6.span(3, 4, Restricted6.Bwd(Restricted6.Fwd(b, c), a)), 3, 2)
    let c4 = Restricted6.Certificate.lexical(Restricted6.span(4, 5, c), 4, 3)
    let c5 = Restricted6.Certificate.lexical(Restricted6.span(5, 6, c), 5, 3)
    let pair = Restricted6.Certificate.rule.backward_application(Restricted6.span(1, 3, scb), 1, 2, a, 3, scb, a1, m2)
    let composed = Restricted6.Certificate.rule.forward_mixed2_2_Fwd_Bwd_Y_b_U_c_V_a(Restricted6.span(1, 4, Restricted6.Bwd(scc, a)), 1, 3, sc, 4, pair, l3)
    let aabb = Restricted6.Certificate.rule.backward_application(Restricted6.span(0, 4, scc), 0, 1, a, 4, scc, a0, composed)
    let first = Restricted6.Certificate.rule.forward_application(Restricted6.span(0, 5, sc), 0, 4, sc, c, 5, aabb, c4)
    return Restricted6.Certificate.rule.forward_application(Restricted6.span(0, 6, s), 0, 5, s, c, 6, first, c5)

# The same derivation p in Pure6, where the degree-two step is the mixed
# composition forward_mixed2.
define p_pure() : Pure6.Certificate !{} =
    let a = Pure6.a
    let b = Pure6.b
    let c = Pure6.c
    let s = Pure6.s
    let sc = Pure6.Fwd(s, c)
    let scb = Pure6.Fwd(sc, b)
    let scc = Pure6.Fwd(sc, c)
    let a0 = Pure6.Certificate.lexical(Pure6.span(0, 1, a), 0, 0)
    let a1 = Pure6.Certificate.lexical(Pure6.span(1, 2, a), 1, 0)
    let m2 = Pure6.Certificate.lexical(Pure6.span(2, 3, Pure6.Bwd(scb, a)), 2, 1)
    let l3 = Pure6.Certificate.lexical(Pure6.span(3, 4, Pure6.Bwd(Pure6.Fwd(b, c), a)), 3, 2)
    let c4 = Pure6.Certificate.lexical(Pure6.span(4, 5, c), 4, 3)
    let c5 = Pure6.Certificate.lexical(Pure6.span(5, 6, c), 5, 3)
    let pair = Pure6.Certificate.rule.backward_application(Pure6.span(1, 3, scb), 1, 2, a, 3, scb, a1, m2)
    let composed = Pure6.Certificate.rule.forward_mixed2_2_Fwd_Bwd(Pure6.span(1, 4, Pure6.Bwd(scc, a)), 1, 3, sc, b, 4, c, a, pair, l3)
    let aabb = Pure6.Certificate.rule.backward_application(Pure6.span(0, 4, scc), 0, 1, a, 4, scc, a0, composed)
    let first = Pure6.Certificate.rule.forward_application(Pure6.span(0, 5, sc), 0, 4, sc, c, 5, aabb, c4)
    return Pure6.Certificate.rule.forward_application(Pure6.span(0, 6, s), 0, 5, s, c, 6, first, c5)

# The derivation q of ababcc in Pure6: two pairs, composed at degree one.
define q_pure() : Pure6.Certificate !{} =
    let a = Pure6.a
    let b = Pure6.b
    let c = Pure6.c
    let s = Pure6.s
    let sc = Pure6.Fwd(s, c)
    let scb = Pure6.Fwd(sc, b)
    let scc = Pure6.Fwd(sc, c)
    let bc = Pure6.Fwd(b, c)
    let a0 = Pure6.Certificate.lexical(Pure6.span(0, 1, a), 0, 0)
    let m1 = Pure6.Certificate.lexical(Pure6.span(1, 2, Pure6.Bwd(scb, a)), 1, 1)
    let a2 = Pure6.Certificate.lexical(Pure6.span(2, 3, a), 2, 0)
    let l3 = Pure6.Certificate.lexical(Pure6.span(3, 4, Pure6.Bwd(bc, a)), 3, 2)
    let c4 = Pure6.Certificate.lexical(Pure6.span(4, 5, c), 4, 3)
    let c5 = Pure6.Certificate.lexical(Pure6.span(5, 6, c), 5, 3)
    let left = Pure6.Certificate.rule.backward_application(Pure6.span(0, 2, scb), 0, 1, a, 2, scb, a0, m1)
    let right = Pure6.Certificate.rule.backward_application(Pure6.span(2, 4, bc), 2, 3, a, 4, bc, a2, l3)
    let abab = Pure6.Certificate.rule.forward_harmonic_1_Fwd(Pure6.span(0, 4, scc), 0, 2, sc, b, 4, c, left, right)
    let first = Pure6.Certificate.rule.forward_application(Pure6.span(0, 5, sc), 0, 4, sc, c, 5, abab, c4)
    return Pure6.Certificate.rule.forward_application(Pure6.span(0, 6, s), 0, 5, s, c, 6, first, c5)

define pure_checks(tokens : String[Fin 6], c : Pure6.Certificate) : P.Verdict !{} =
    let r <- Pure6.Certificate.check(tokens, Pure6.weighted_nil, Pure6.span(0, 6, Pure6.s), c)
    P.verdict(Pure6, r)

define restricted_checks(tokens : String[Fin 6], c : Restricted6.Certificate) : P.Verdict !{} =
    let r <- Restricted6.Certificate.check(tokens, Restricted6.weighted_nil, Restricted6.span(0, 6, Restricted6.s), c)
    P.verdict(Restricted6, r)

define restricted_search(tokens : String[Fin 6]) : P.Verdict !{} =
    let r <- Restricted6.Certificate.search(tokens, Restricted6.weighted_nil, Restricted6.span(0, 6, Restricted6.s), 100000, 10000000, Restricted6.SearchOrder.Earliest)
    P.verdict(Restricted6, r)

define secondary() : D.List[P.Verdict] !{} =
    let p1 <- p_pure()
    let v1 <- pure_checks(["a", "a", "b", "b", "c", "c"], p1)
    let p2 <- p_certificate()
    let v2 <- restricted_checks(["a", "a", "b", "b", "c", "c"], p2)
    let q <- q_pure()
    let v3 <- pure_checks(["a", "b", "a", "b", "c", "c"], q)
    let v4 <- restricted_search(["a", "b", "a", "b", "c", "c"])
    list4(v1, v2, v3, v4)

test "the restriction excludes q, though not the string it derives" =
    expect secondary() == list4(P.Valid, P.Valid, P.Valid, P.Proved)
```

## References

- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)
- Kuhlmann, M., Koller, A., & Satta, G. (2010). The importance of rule restrictions in CCG. *Proceedings of the 48th Annual Meeting of the Association for Computational Linguistics*, 534–543. [aclanthology.org/P10-1055](https://aclanthology.org/P10-1055/)
- Vijay-Shanker, K., & Weir, D. J. (1994). The equivalence of four extensions of context-free grammars. *Mathematical Systems Theory*, 27(6), 511–546. [doi:10.1007/BF01191624](https://doi.org/10.1007/BF01191624)

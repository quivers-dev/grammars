---
title: "Cut-free inference"
description: "Cut-free rule instances for a multimodal calculus given as a value with its structural postulates, consulted by both proof search and certificate checking."
---

A prover and a proof checker for one calculus must be kept from disagreeing. If each encodes the rules separately, the prover may find proofs that the
checker rejects, or miss proofs that the checker would accept. This module
states the rules once, as the deduction signature `Rules`. The
[search](proof.qvr.md#search) is a deduction that extends this signature, and
[checking](proof.qvr.md#certificates) applies the one rule that an inference
names, through the function `licensed`. The function `steps` enumerates every
rule instance whose conclusion is a given sequent.

The rules are those of a cut-free
[sequent calculus](https://ncatlab.org/nlab/show/sequent+calculus) over the
[structured antecedents](structure.qvr.md#antecedents) of the multimodal Lambek
calculus. Each premise of each rule consists of subformulas of its conclusion
(the [subformula property](https://ncatlab.org/nlab/show/subformula+property)),
and with the exception of contraction no rule read from conclusion to premise
increases the size of the sequent. Together with a check for repeated
sequents, this property is the reason that backward search terminates for
the calculi without contraction, and for $\mathbf{L}$ and $\mathbf{NL}$ the
search follows the decision procedures of
[Lambek (1958)](https://doi.org/10.1080/00029890.1958.11989160) and
[Lambek (1961)](https://doi.org/10.1090/psapm/012/9972), respectively. The module
states this argument and does not check it.

For the calculi with fixed structural rules, the [sequent chart](chart.qvr.md)
states the same rules as a deduction, whose [structural
laws](https://quivers.dev/reference/qvr/composable-deductions/#structural-laws)
are fixed where the grammar is declared. This module covers the calculi that
the chart does not state. It takes the calculus as a value, so that a
postulate is data that [`instantiate`](postulate.qvr.md) matches against an
antecedent, and its rule of contraction concludes an item of its own,
`copied`, which the [search](proof.qvr.md#contraction) counts against a budget
on each branch.
Contraction cannot be a structural law of a deduction, since such a law must
have the same variables on both of its sides, each as often.

## Inferences and steps

A left rule identifies the occurrence to which it applies by a
[frame](structure.qvr.md#the-distinguished-occurrence), which determines which
of two hypotheses bearing the same formula the rule consumes. A `Step` pairs an
inference with the premises it generates: `Identity` and `UnitR` have none,
`Premise` has one, and `Premises` has two. A two-premise step records the order
of its premises, since the [semantic interpretation](semantics.qvr.md) assigns
different roles to the argument proof and to the continuation in which the
result replaces the application.

The axioms are identity on a single hypothesis and, where the calculus admits
the unit, the unit axiom.

$$
\frac{}{A \vdash A}\ \mathrm{Id}
\qquad\qquad
\frac{}{\epsilon \vdash \mathbf{1}}\ \mathbf{1}R
$$

Identity applies to a formula of any complexity, and it compares
[canonical](structure.qvr.md#checking-a-sequent) categories. The block below
imports the structures of [`tlg.structure`](structure.qvr.md) and the matcher of
[`tlg.postulate`](postulate.qvr.md), and defines `Inference` and `Step`. It
also declares `Domain`, the one-element object over which the deduction
`Local` below is typed.

```qvr
import std.data as D
import std.semiring
import categorial as C
import tlg.structure as T
import tlg.postulate as U
open T
open C (Plain, Forward, Backward, Tensor, Diamond, Boxed, One, Meet, Join)

object Domain : FinSet 1

#! The distinguished occurrence identifies which of two hypotheses bearing the
#! same formula the rule consumes.
export family Inference : Type deriving (Eq, Show)
    constructor DivisionR : C.Direction -> Inference
    constructor DivisionL : C.Direction, Frame -> Inference
    constructor ProductR : Inference
    constructor ProductL : Frame -> Inference
    constructor DiamondR : Inference
    constructor DiamondL : Frame -> Inference
    constructor BoxR : Inference
    constructor BoxL : Frame -> Inference
    constructor UnitL : Frame -> Inference
    constructor MeetR : Inference
    constructor MeetL : C.Direction, Frame -> Inference
    constructor JoinR : C.Direction -> Inference
    constructor JoinL : Frame -> Inference
    constructor Structural : Law, Frame, Structure -> Inference

export family Step : Type deriving (Eq, Show)
    constructor Identity : Step
    constructor UnitR : Step
    constructor Premise : Inference, Sequent -> Step
    constructor Premises : Inference, Sequent, Sequent -> Step
```

## Principal formulas in the antecedent

To establish $\Delta[A/B \circ \Gamma] \vdash C$ by rightward application, a
proof needs both $\Gamma \vdash B$ and $\Delta[A] \vdash C$
([Lambek, 1958, §8](https://doi.org/10.1080/00029890.1958.11989160)). The first establishes that $\Gamma$ can
serve as the argument, and the second that $A$ suffices in the context $\Delta$.
For leftward application the argument precedes the functor, and in a mode $m$
the division, the fork, and the rule all carry that mode, as the two rules
below show.

$$
\frac{\Gamma \vdash B \qquad \Delta[A] \vdash C}{\Delta[A \slash_m B \circ_m \Gamma] \vdash C}\ {/}L
\qquad
\frac{\Gamma \vdash B \qquad \Delta[A] \vdash C}{\Delta[\Gamma \circ_m B \backslash_m A] \vdash C}\ {\backslash}L
$$

The functor must be a hypothesis that is the sister of its argument. Application
to the sister of an ancestor first requires a structural step, such as
reassociation. If the calculus admits empty antecedents, a plain division may
also take $\Gamma = \epsilon$, in which case the first premise is
$\epsilon \vdash B$ and the functor need have no sister at all. Otherwise
$\Gamma$ contains at least one hypothesis.

The remaining left rules decompose a hypothesis in place. The first display
gives the rules for the product, the diamond, and the unit, and the second
gives those for the additives.

$$
\frac{\Delta[A \circ_m B] \vdash C}{\Delta[A \bullet_m B] \vdash C}\ {\bullet}L
\qquad
\frac{\Delta[\langle A \rangle^m] \vdash C}{\Delta[\Diamond_m A] \vdash C}\ {\Diamond}L
\qquad
\frac{\Delta[\epsilon] \vdash C}{\Delta[\mathbf{1}] \vdash C}\ \mathbf{1}L
$$

$$
\frac{\Delta[A] \vdash C}{\Delta[A \wedge B] \vdash C}\ {\wedge}L_1
\qquad
\frac{\Delta[B] \vdash C}{\Delta[A \wedge B] \vdash C}\ {\wedge}L_2
\qquad
\frac{\Delta[A] \vdash C \qquad \Delta[B] \vdash C}{\Delta[A \vee B] \vdash C}\ {\vee}L
$$

In $\mathbf{1}L$, the empty structure is absorbed by a plain fork, so that
$\Gamma \circ \mathbf{1}$ becomes $\Gamma$.

The block below states these rules as the deduction signature `LeftRules`,
which extends the signature `Positions` of the section on
[positions](#where-a-left-rule-can-apply). Each rule matches an item
`at(s, F, X)`, which states that the antecedent of the sequent `s` has the
subtree `X` in the frame `F`. It concludes an item that pairs `s` with an
inference and its premises: `one` for an inference with one premise and `two`
for an inference with two. The rules `over_left_empty` and `under_left_empty`
state the case $\Gamma = \epsilon$ and require the atom `empty_allowed`.

```qvr
# Each left rule decomposes the hypothesis at a position.
export deduction signature LeftRules
    extends Positions
    rule over_left : at(Entails(G, Z), F, Combine(M, Hyp(Forward(M, A, B)), Y)) |- two(Entails(G, Z), DivisionL(C.Right, F), Entails(Y, B), Entails(plug(F, Hyp(A)), Z))
    rule under_left : at(Entails(G, Z), F, Combine(M, X, Hyp(Backward(M, A, B)))) |- two(Entails(G, Z), DivisionL(C.Left, F), Entails(X, B), Entails(plug(F, Hyp(A)), Z))
    rule over_left_empty : at(Entails(G, Z), F, Hyp(Forward(Plain, A, B))), empty_allowed |- two(Entails(G, Z), DivisionL(C.Right, F), Entails(Empty, B), Entails(plug(F, Hyp(A)), Z))
    rule under_left_empty : at(Entails(G, Z), F, Hyp(Backward(Plain, A, B))), empty_allowed |- two(Entails(G, Z), DivisionL(C.Left, F), Entails(Empty, B), Entails(plug(F, Hyp(A)), Z))
    rule product_left : at(Entails(G, Z), F, Hyp(Tensor(M, A, B))) |- one(Entails(G, Z), ProductL(F), Entails(plug(F, Combine(M, Hyp(A), Hyp(B))), Z))
    rule diamond_left : at(Entails(G, Z), F, Hyp(Diamond(M, A))) |- one(Entails(G, Z), DiamondL(F), Entails(plug(F, Bracket(M, Hyp(A))), Z))
    rule box_left : at(Entails(G, Z), F, Bracket(M, Hyp(Boxed(M, A)))) |- one(Entails(G, Z), BoxL(F), Entails(plug(F, Hyp(A)), Z))
    rule unit_left : at(Entails(G, Z), F, Hyp(One)) |- one(Entails(G, Z), UnitL(F), Entails(plug(F, Empty), Z))
    rule meet_left_first : at(Entails(G, Z), F, Hyp(Meet(A, B))) |- one(Entails(G, Z), MeetL(C.Left, F), Entails(plug(F, Hyp(A)), Z))
    rule meet_left_second : at(Entails(G, Z), F, Hyp(Meet(A, B))) |- one(Entails(G, Z), MeetL(C.Right, F), Entails(plug(F, Hyp(B)), Z))
    rule join_left : at(Entails(G, Z), F, Hyp(Join(A, B))) |- two(Entails(G, Z), JoinL(F), Entails(plug(F, Hyp(A)), Z), Entails(plug(F, Hyp(B)), Z))
```

## Structural rules

A structural rule replaces a subtree of the antecedent and leaves the goal
unchanged. Write $\Gamma \Leftarrow \Gamma'$ when a conclusion containing
$\Gamma$ may be proved from the premise with $\Gamma'$ in its place. The laws
of a [calculus](structure.qvr.md#structural-permissions) license the steps in
the following table at any position $\Delta[\ ]$.

| Law | Conclusion $\Gamma$ | Premise $\Gamma'$ |
|---|---|---|
| `Associate(m)` | $\Gamma_1 \circ_m (\Gamma_2 \circ_m \Gamma_3)$ | $(\Gamma_1 \circ_m \Gamma_2) \circ_m \Gamma_3$ |
| `Associate(m)` | $(\Gamma_1 \circ_m \Gamma_2) \circ_m \Gamma_3$ | $\Gamma_1 \circ_m (\Gamma_2 \circ_m \Gamma_3)$ |
| `Exchange(m)` | $\Gamma_1 \circ_m \Gamma_2$ | $\Gamma_2 \circ_m \Gamma_1$ |
| `Link(i, j)` | $\Gamma_1 \circ_i \Gamma_2$ | $\Gamma_1 \circ_j \Gamma_2$ |
| `Postulate(P, Q)` | $P\sigma$ | $Q\sigma$ |
| `Weaken(Right, m)` | $\Gamma_1 \circ_m \Gamma_2$ | $\Gamma_1$ |
| `Weaken(Left, m)` | $\Gamma_1 \circ_m \Gamma_2$ | $\Gamma_2$ |
| `Expand(m)` | $\Gamma_1 \circ_m \Gamma_1$ | $\Gamma_1$ |
| `Contract(m)` | $\Gamma_1 \neq \epsilon$ | $\Gamma_1 \circ_m \Gamma_1$ |

In a backward step on two identical sisters, expansion replaces them by one
occurrence. Contraction licenses the reverse step and can thus increase the
depth of the search. Weakening discards the sister on the designated side even
if the two differ. The [tests of weakening, expansion, and
contraction](examples/conformance.qvr.md#structural-changes-in-resource-count)
vary these three rules separately ([Jäger, 2002, §4, Fig. 4](https://aclanthology.org/W02-2221/)).

A link between modes also has a direction. Given a conclusion labeled $i$,
`Link(i, j)` licenses a proof of it from a premise labeled $j$
([Hepple, 1995, §5, rule 4](https://doi.org/10.3115/976973.976992)). The product of mode $i$ thus
entails the product of mode $j$, $A \bullet_i B \vdash A \bullet_j B$, and the
entailment between the corresponding divisions runs the other way,
$A \slash_j B \vdash A \slash_i B$. A [postulate](postulate.qvr.md) applies under the
substitution $\sigma$ that matches its conclusion pattern.

The signature `StructuralRules` states one rule for each row of the table.
Each rule requires the item `law` of its law, and so it applies only in a
calculus that has the law. The rule `contract` concludes `copied` where the
others conclude `one`. The rule `postulate` calls
[`instantiate`](postulate.qvr.md#calling-the-matcher) through two private
functions: `matches` decides in its condition whether the postulate applies to
the subtree, and `rewritten` computes in its conclusion the premise that the
postulate licenses.

```qvr
define matches(p : Pattern, q : Pattern, x : Structure) : Bool !{} =
    let changed <- U.instantiate(p, q, x)
    case changed
        D.Some(_) =>
            return true
        D.None =>
            return false

define rewritten(p : Pattern, q : Pattern, frame : Frame, x : Structure, goal : C.Category) : Sequent !{} =
    let changed <- U.instantiate(p, q, x)
    case changed
        D.Some((y, _)) =>
            let whole <- plug(frame, y)
            return Entails(whole, goal)
        D.None =>
            let whole <- plug(frame, x)
            return Entails(whole, goal)

# Each law licenses its rules at every position.
export deduction signature StructuralRules
    extends Positions
    rule associate_left : at(Entails(G, Z), F, Combine(M, X, Combine(M, Y, W))), law(Associate(M)) |- one(Entails(G, Z), Structural(Associate(M), F, Combine(M, X, Combine(M, Y, W))), Entails(plug(F, Combine(M, Combine(M, X, Y), W)), Z))
    rule associate_right : at(Entails(G, Z), F, Combine(M, Combine(M, X, Y), W)), law(Associate(M)) |- one(Entails(G, Z), Structural(Associate(M), F, Combine(M, Combine(M, X, Y), W)), Entails(plug(F, Combine(M, X, Combine(M, Y, W))), Z))
    rule exchange : at(Entails(G, Z), F, Combine(M, X, Y)), law(Exchange(M)) |- one(Entails(G, Z), Structural(Exchange(M), F, Combine(M, X, Y)), Entails(plug(F, Combine(M, Y, X)), Z))
    rule link : at(Entails(G, Z), F, Combine(M, X, Y)), law(Link(M, K)) |- one(Entails(G, Z), Structural(Link(M, K), F, Combine(M, X, Y)), Entails(plug(F, combine(K, X, Y)), Z))
    rule weaken_right : at(Entails(G, Z), F, Combine(M, X, Y)), law(Weaken(C.Right, M)) |- one(Entails(G, Z), Structural(Weaken(C.Right, M), F, Combine(M, X, Y)), Entails(plug(F, X), Z))
    rule weaken_left : at(Entails(G, Z), F, Combine(M, X, Y)), law(Weaken(C.Left, M)) |- one(Entails(G, Z), Structural(Weaken(C.Left, M), F, Combine(M, X, Y)), Entails(plug(F, Y), Z))
    rule expand : at(Entails(G, Z), F, Combine(M, X, X)), law(Expand(M)) |- one(Entails(G, Z), Structural(Expand(M), F, Combine(M, X, X)), Entails(plug(F, X), Z))
    rule contract : at(Entails(G, Z), F, X), law(Contract(M)) |- copied(Entails(G, Z), Structural(Contract(M), F, X), Entails(plug(F, Combine(M, X, X)), Z)) when X != Empty
    rule postulate : at(Entails(G, Z), F, X), law(Postulate(P0, Q0)) |- one(Entails(G, Z), Structural(Postulate(P0, Q0), F, X), rewritten(P0, Q0, F, X, Z)) when matches(P0, Q0, X)
```

## Where a left rule can apply

A [frame](structure.qvr.md#the-distinguished-occurrence) records the path to a
selected subtree, including each sibling and bracket encountered along that
path. The signature `Positions` derives an item `at(s, F, X)` for every
subtree `X` of the antecedent of `s`, with its frame `F`. The rule `whole`
gives the antecedent itself from the fact `sequent(s)`, and `in_first`,
`in_second`, and `in_bracket` descend from a fork or a bracket to its parts.
The structural rules thus apply at every subtree, the left rules that
decompose a hypothesis apply at a leaf, and the division rules apply at a
fork. The left rule for $\Box_m^{\downarrow}$ applies at a bracket,

$$
\frac{\Delta[A] \vdash C}{\Delta[\langle \Box_m^{\downarrow} A \rangle^m] \vdash C}\ {\Box^{\downarrow}}L
$$

and requires the matching bracket immediately outside the hypothesis.
Interposing another constituent between them can prevent the rule from
applying.

`Positions` also declares the other items of the rules. `law` holds a law of
the calculus, and the atom `empty_allowed` follows from a law that admits empty
antecedents. The items `closes`, `one`, `copied`, and `two` pair a sequent with
an axiom that closes it or with an inference and its premises, and `copied` is
reserved for the premise of a contraction. The two axioms are rules of this
signature as well.

```qvr
# The items of the rules, the positions of an antecedent and the two axioms.
export deduction signature Positions
    atoms empty_allowed
    constructor law : T.Law -> Item
    constructor sequent : T.Sequent -> Item [terms=built]
    constructor at : T.Sequent, T.Frame, T.Structure -> Item [terms=built]
    constructor closes : T.Sequent, Step -> Item [terms=built]
    constructor one : T.Sequent, Inference, T.Sequent -> Item [terms=built]
    constructor copied : T.Sequent, Inference, T.Sequent -> Item [terms=built]
    constructor two : T.Sequent, Inference, T.Sequent, T.Sequent -> Item [terms=built]
    rule allow_empty : law(AllowEmpty) |- empty_allowed
    rule allow_unit : law(WithUnit) |- empty_allowed
    rule whole : sequent(Entails(G, A)) |- at(Entails(G, A), Here, G)
    rule in_first : at(S, F, Combine(M, X, Y)) |- at(S, First(M, Y, F), X)
    rule in_second : at(S, F, Combine(M, X, Y)) |- at(S, Second(M, X, F), Y)
    rule in_bracket : at(S, F, Bracket(M, X)) |- at(S, Inside(M, F), X)
    rule identity : sequent(Entails(Hyp(A), A)) |- closes(Entails(Hyp(A), A), Identity)
    rule unit_right : sequent(Entails(Empty, One)) |- closes(Entails(Empty, One), UnitR)
```

## Right introduction

The right rules are determined by the goal. The three displays give the rules
for the divisions and the product, for the unary connectives, and for the
additives.

$$
\frac{\Gamma \circ_m B \vdash A}{\Gamma \vdash A \slash_m B}\ {/}R
\qquad
\frac{B \circ_m \Gamma \vdash A}{\Gamma \vdash B \backslash_m A}\ {\backslash}R
\qquad
\frac{\Gamma \vdash A \qquad \Delta \vdash B}{\Gamma \circ_m \Delta \vdash A \bullet_m B}\ {\bullet}R
$$

$$
\frac{\Gamma \vdash A}{\langle \Gamma \rangle^m \vdash \Diamond_m A}\ {\Diamond}R
\qquad
\frac{\langle \Gamma \rangle^m \vdash A}{\Gamma \vdash \Box_m^{\downarrow} A}\ {\Box^{\downarrow}}R
$$

$$
\frac{\Gamma \vdash A \qquad \Gamma \vdash B}{\Gamma \vdash A \wedge B}\ {\wedge}R
\qquad
\frac{\Gamma \vdash A}{\Gamma \vdash A \vee B}\ {\vee}R_1
\qquad
\frac{\Gamma \vdash B}{\Gamma \vdash A \vee B}\ {\vee}R_2
$$

To introduce a product at a binary root of the appropriate mode, the rule
partitions the hypotheses where the tree branches. Reassociation can make
another split available. If the calculus permits empty antecedents, a plain
product also permits a split before the first hypothesis or after the last,

$$
\frac{\epsilon \vdash A \qquad \Gamma \vdash B}{\Gamma \vdash A \bullet B}
\qquad
\frac{\Gamma \vdash A \qquad \epsilon \vdash B}{\Gamma \vdash A \bullet B}
$$

and these two possibilities coincide when $\Gamma$ is itself empty.

The additive rules keep the tree fixed. Introducing a conjunction requires a
proof of each conjunct from that tree, whereas either disjunct suffices to
introduce a disjunction ([Kuznetsov & Okhotin, 2017, §5, Fig. 6](https://doi.org/10.18653/v1/W17-3414)).

The signature `RightRules` states these rules on the item `sequent(s)`, since
a right rule applies to the sequent as a whole. `Rules` extends the three
signatures of rules.

```qvr
# Each right rule introduces the connective of the goal.
export deduction signature RightRules
    extends Positions
    rule over_right : sequent(Entails(X, Forward(M, A, B))) |- one(Entails(X, Forward(M, A, B)), DivisionR(C.Right), Entails(combine(M, X, Hyp(B)), A))
    rule under_right : sequent(Entails(X, Backward(M, A, B))) |- one(Entails(X, Backward(M, A, B)), DivisionR(C.Left), Entails(combine(M, Hyp(B), X), A))
    rule product_right : sequent(Entails(Combine(M, X, Y), Tensor(M, A, B))) |- two(Entails(Combine(M, X, Y), Tensor(M, A, B)), ProductR, Entails(X, A), Entails(Y, B))
    rule product_right_first : sequent(Entails(X, Tensor(Plain, A, B))), empty_allowed |- two(Entails(X, Tensor(Plain, A, B)), ProductR, Entails(Empty, A), Entails(X, B))
    rule product_right_second : sequent(Entails(X, Tensor(Plain, A, B))), empty_allowed |- two(Entails(X, Tensor(Plain, A, B)), ProductR, Entails(X, A), Entails(Empty, B))
    rule diamond_right : sequent(Entails(Bracket(M, X), Diamond(M, A))) |- one(Entails(Bracket(M, X), Diamond(M, A)), DiamondR, Entails(X, A))
    rule box_right : sequent(Entails(X, Boxed(M, A))) |- one(Entails(X, Boxed(M, A)), BoxR, Entails(Bracket(M, X), A))
    rule meet_right : sequent(Entails(X, Meet(A, B))) |- two(Entails(X, Meet(A, B)), MeetR, Entails(X, A), Entails(X, B))
    rule join_right_first : sequent(Entails(X, Join(A, B))) |- one(Entails(X, Join(A, B)), JoinR(C.Left), Entails(X, A))
    rule join_right_second : sequent(Entails(X, Join(A, B))) |- one(Entails(X, Join(A, B)), JoinR(C.Right), Entails(X, B))

export deduction signature Rules
    extends LeftRules, StructuralRules, RightRules
```

## Enumerating steps

`Local` is the deduction of these rules over the Booleans. Its facts are one
sequent and the laws of the calculus, which the private function `given`
assembles. `steps` computes the closure of these facts and reads one step off
each item `closes`, `one`, `copied`, and `two` in it, in the order of the
closure. It is pure and returns the empty list for a sequent to which no rule
applies. The function itself does not validate its arguments: the [public
proof operations](proof.qvr.md) validate and normalize the sequent under the
selected calculus first, and a direct call to `steps` presupposes that the
sequent is already in this form.

The block also defines the check of a single step. `licensed(calc, s, step)`
decides whether a step is an instance of a rule whose conclusion is `s`. A
step names its rule and its position, so `licensed` builds the premises of
that one rule and asks
[`Local.Certificate.check_step`](https://quivers.dev/reference/qvr/composable-deductions/#finite-boolean-witnesses)
whether the rule derives the item of the step from them. The premises are the
item `sequent(s)` or the item `at(s, F, X)` for the subtree that the private
function `selected` finds at the frame of the step, together with `law` or
`empty_allowed` where the rule requires them. No other step is enumerated, and
a structural step is licensed only if the calculus has its law.

A step written by hand may contain an empty structure that the identity
equations of [`tlg.structure`](structure.qvr.md#antecedents) remove. `normal`
gives the step with its frame, its structures, and its premises in the normal
form of those equations, which is the form that the rules conclude.

```qvr
deduction Local[W = std.semiring.Boolean] : Domain -> Domain
    extends Rules

define given(calc : Calculus, s : Sequent) : Local.WeightedItems !{} =
    let added <- laws(calc)
    D.fold_left[Law, Local.WeightedItems](add, Local.weighted_cons(Local.sequent(s), true, Local.weighted_nil), added)
where
    define add(rest : Local.WeightedItems, l : Law) : Local.WeightedItems !{} =
        return Local.weighted_cons(Local.law(l), true, rest)

export define steps(calc : Calculus, s : Sequent) : D.List[Step] !{} =
    let facts <- given(calc, s)
    let items <- Local.closure(facts)
    Local.WeightedItems.fold[D.List[Step]](none, step, items)
where
    define none(nothing : Unit) : D.List[Step] !{} =
        return D.Nil
    define step(cell : Local.Item * Bool * D.List[Step]) : D.List[Step] !{} =
        let (item, _, rest) = cell
        case item
            Local.closes(_, j) =>
                return D.Cons(j, rest)
            Local.one(_, i, x) =>
                return D.Cons(Premise(i, x), rest)
            Local.copied(_, i, x) =>
                return D.Cons(Premise(i, x), rest)
            Local.two(_, i, x, y) =>
                return D.Cons(Premises(i, x, y), rest)
            _ =>
                return rest


# The subtree at a frame, where the antecedent has the frame's siblings on the path to it.
define selected(frame : Frame, x : Structure) : D.Option[Structure] !{} =
    T.Frames.Frame.fold[D.Option[Structure]](here, first, second, inside, frame)
where
    define here(nothing : Unit) : D.Option[Structure] !{} =
        return D.Some(x)
    define first(m : C.Mode, right : Structure, outer : D.Option[Structure]) : D.Option[Structure] !{} =
        case outer
            D.Some(Combine(n, a, b)) if m == n && b == right =>
                return D.Some(a)
            _ =>
                return D.None
    define second(m : C.Mode, left : Structure, outer : D.Option[Structure]) : D.Option[Structure] !{} =
        case outer
            D.Some(Combine(n, a, b)) if m == n && a == left =>
                return D.Some(b)
            _ =>
                return D.None
    define inside(m : C.Mode, outer : D.Option[Structure]) : D.Option[Structure] !{} =
        case outer
            D.Some(Bracket(n, a)) if m == n =>
                return D.Some(a)
            _ =>
                return D.None

define valid(result : Local.WitnessResult) : Bool !{} =
    case result
        Local.WitnessResult.Valid =>
            return true
        _ =>
            return false

#! The step with its frame, structures and premises in the normal form of the
#! identity equations, as the rules compute them.
export define normal(step : Step) : Step !{} =
    case step
        Premise(i, x) =>
            let rule_part <- inference(i)
            let x_nf <- T.Structures.Sequent.normalize(x)
            return Premise(rule_part, x_nf)
        Premises(i, x, y) =>
            let rule_part <- inference(i)
            let x_nf <- T.Structures.Sequent.normalize(x)
            let y_nf <- T.Structures.Sequent.normalize(y)
            return Premises(rule_part, x_nf, y_nf)
        _ =>
            return step
where
    define inference(i : Inference) : Inference !{} =
        case i
            DivisionL(d, frame) =>
                let frame_nf <- T.Frames.Frame.normalize(frame)
                return DivisionL(d, frame_nf)
            ProductL(frame) =>
                let frame_nf <- T.Frames.Frame.normalize(frame)
                return ProductL(frame_nf)
            DiamondL(frame) =>
                let frame_nf <- T.Frames.Frame.normalize(frame)
                return DiamondL(frame_nf)
            BoxL(frame) =>
                let frame_nf <- T.Frames.Frame.normalize(frame)
                return BoxL(frame_nf)
            UnitL(frame) =>
                let frame_nf <- T.Frames.Frame.normalize(frame)
                return UnitL(frame_nf)
            MeetL(d, frame) =>
                let frame_nf <- T.Frames.Frame.normalize(frame)
                return MeetL(d, frame_nf)
            JoinL(frame) =>
                let frame_nf <- T.Frames.Frame.normalize(frame)
                return JoinL(frame_nf)
            Structural(law, frame, x) =>
                let frame_nf <- T.Frames.Frame.normalize(frame)
                let x_nf <- T.Structures.Structure.normalize(x)
                return Structural(law, frame_nf, x_nf)
            _ =>
                return i

#! Whether a step is an instance of a rule of the calculus with this conclusion. The step names the
#! rule and the position, so the rule is applied once and no other step is enumerated.
export define licensed(calc : Calculus, s : Sequent, step : Step) : Bool !{} =
    case step
        Identity =>
            root("identity", Local.closes(s, step))
        UnitR =>
            root("unit_right", Local.closes(s, step))
        Premise(Structural(law, frame, original), x) =>
            structural(law, frame, original, x)
        Premise(i, x) =>
            single(i, Local.one(s, i, x))
        Premises(i, x, y) =>
            double(i, Local.two(s, i, x, y))
where
    define root(name : String, goal : Local.Item) : Bool !{} =
        let checked <- Local.Certificate.check_step(goal, name, [Local.sequent(s)])
        valid(checked)
    define with_empty(name : String, goal : Local.Item, premise : Local.Item) : Bool !{} =
        let allowed <- admits_empty(calc)
        if allowed then
            let checked <- Local.Certificate.check_step(goal, name, [premise, Local.empty_allowed])
            valid(checked)
        else
            return false
    define place(frame : Frame) : D.Option[Local.Item] !{} =
        let Entails(whole, _) = s
        let found <- selected(frame, whole)
        case found
            D.Some(x) =>
                return D.Some(Local.at(s, frame, x))
            D.None =>
                return D.None
    define left(name : String, frame : Frame, goal : Local.Item) : Bool !{} =
        let found <- place(frame)
        case found
            D.Some(premise) =>
                let checked <- Local.Certificate.check_step(goal, name, [premise])
                valid(checked)
            D.None =>
                return false
    define left_or_empty(name : String, other : String, frame : Frame, goal : Local.Item) : Bool !{} =
        let sister <- left(name, frame, goal)
        let found <- place(frame)
        case found
            D.Some(premise) if not sister =>
                with_empty(other, goal, premise)
            _ =>
                return sister
    define single(i : Inference, goal : Local.Item) : Bool !{} =
        case i
            DivisionR(C.Right) =>
                root("over_right", goal)
            DivisionR(C.Left) =>
                root("under_right", goal)
            DiamondR =>
                root("diamond_right", goal)
            BoxR =>
                root("box_right", goal)
            JoinR(C.Left) =>
                root("join_right_first", goal)
            JoinR(C.Right) =>
                root("join_right_second", goal)
            ProductL(frame) =>
                left("product_left", frame, goal)
            DiamondL(frame) =>
                left("diamond_left", frame, goal)
            BoxL(frame) =>
                left("box_left", frame, goal)
            UnitL(frame) =>
                left("unit_left", frame, goal)
            MeetL(C.Left, frame) =>
                left("meet_left_first", frame, goal)
            MeetL(C.Right, frame) =>
                left("meet_left_second", frame, goal)
            _ =>
                return false
    define double(i : Inference, goal : Local.Item) : Bool !{} =
        case i
            ProductR =>
                let split <- root("product_right", goal)
                let before <- with_empty("product_right_first", goal, Local.sequent(s))
                let after <- with_empty("product_right_second", goal, Local.sequent(s))
                return split || before || after
            MeetR =>
                root("meet_right", goal)
            DivisionL(C.Right, frame) =>
                left_or_empty("over_left", "over_left_empty", frame, goal)
            DivisionL(C.Left, frame) =>
                left_or_empty("under_left", "under_left_empty", frame, goal)
            JoinL(frame) =>
                left("join_left", frame, goal)
            _ =>
                return false
    define structural(law : Law, frame : Frame, original : Structure, x : Sequent) : Bool !{} =
        let declared <- enabled(calc, law)
        let i = Structural(law, frame, original)
        let moved = Local.one(s, i, x)
        if declared then
            case law
                Associate(_) =>
                    let leftward <- lawful("associate_left", law, frame, moved)
                    let rightward <- lawful("associate_right", law, frame, moved)
                    return leftward || rightward
                Exchange(_) =>
                    lawful("exchange", law, frame, moved)
                Link(_, _) =>
                    lawful("link", law, frame, moved)
                Weaken(C.Right, _) =>
                    lawful("weaken_right", law, frame, moved)
                Weaken(C.Left, _) =>
                    lawful("weaken_left", law, frame, moved)
                Expand(_) =>
                    lawful("expand", law, frame, moved)
                Contract(_) =>
                    lawful("contract", law, frame, Local.copied(s, i, x))
                Postulate(_, _) =>
                    lawful("postulate", law, frame, moved)
                _ =>
                    return false
        else
            return false
    define lawful(name : String, law : Law, frame : Frame, goal : Local.Item) : Bool !{} =
        let found <- place(frame)
        case found
            D.Some(premise) =>
                let checked <- Local.Certificate.check_step(goal, name, [premise, Local.law(law)])
                valid(checked)
            D.None =>
                return false
```

Every rule above preserves the atom counts of a sequent except weakening,
contraction, expansion, and the additives, a fact that
[`tlg.count`](count.qvr.md) uses to refute a query before any search.
The [chart signatures](chart.qvr.md) state the same rules over chart items.

## References

- Hepple, M. (1995). Mixing modes of linguistic description in categorial grammar. In *Seventh Conference of the European Chapter of the Association for Computational Linguistics*. Association for Computational Linguistics. [doi:10.3115/976973.976992](https://doi.org/10.3115/976973.976992)
- Jäger, G. (2002). Residuation, structural rules and context freeness. In *Proceedings of the Sixth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+6)* (pp. 151–158). Association for Computational Linguistics. [aclanthology.org/W02-2221](https://aclanthology.org/W02-2221/)
- Kuznetsov, S., & Okhotin, A. (2017). Conjunctive categorial grammars. In *Proceedings of the 15th Meeting on the Mathematics of Language* (pp. 140–151). Association for Computational Linguistics. [doi:10.18653/v1/W17-3414](https://doi.org/10.18653/v1/W17-3414)
- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154–170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
- Lambek, J. (1961). On the calculus of syntactic types. In *Structure of language and its mathematical aspects* (Proceedings of Symposia in Applied Mathematics, Vol. 12, pp. 166–178). American Mathematical Society. [doi:10.1090/psapm/012/9972](https://doi.org/10.1090/psapm/012/9972)

---
title: "Checking a derivation"
description: "Replays an explicit CCG proof against a lexical assignment, returning the derived sign, each intermediate judgment, or the first failure."
---

A chart reports how many derivations a grammar licenses for a string and what the best of them weighs, and its [certificates](examples/certificates.qvr.md) check whether one particular derivation by its rules, such as the one drawn in a paper or proposed by an annotator, is among them. A proof checker written over runtime values answers the same question for a derivation whose lexical signs, permissions and conversions are supplied at run time: given a derivation, it determines which assignments of categories to the words license it and what interpretation each assignment yields.

The [certificates example](examples/certificates.qvr.md#the-chart-and-the-proof-checker) reads a certificate as a proof term and requires this checker to accept it, and the two count the same derivations. A permission function stays a runtime value because a chart cannot take one: a deduction has no parameter of function type, a data slot of a chart item holds a declared family and not a function, and a rule guard cannot call a function that a module parameter supplies. A chart states a fixed permission instead as a [mode](modal.qvr.md) or a rule guard, a normal-form policy as a signature such as [`NormalForm`](normal_form.qvr.md#the-directional-restriction), and a conversion as a unary rule.

This module does so for an explicit *proof*, that is, a tree that gives the rule used at each node and leaves the words implicit. Replaying a proof against a sequence of lexical signs either derives a sign for the whole sequence or locates the first step that fails. Changing the category assigned to a single word can thus prevent a rule in the proof from applying, and holding the assignment fixed while varying the restrictions of the grammar shows which restriction a derivation depends on.

The sections below define the proof terms, the replay of a proof against its assignment, and the operations that read the result: `check`, which returns the derived sign, and `trace`, which also builds a value at every node. The [proof inspector](inspection.qvr.md#inspecting-a-proof) uses `trace` to return the judgment at every node. The conditions on a single binary step are stated in the [licensing module](licensing.qvr.md).

## Proofs and judgments

A proof $\delta$ is built from five constructors:

$$\delta ::= \mathsf{Word} \mid \mathsf{Join}(\rho, \delta, \delta) \mid \mathsf{Raise}(d, p, T, \delta) \mid \mathsf{Conjoin}(\delta, \delta) \mid \mathsf{Change}(k, \delta).$$

A `Word` consumes the next lexical sign. A `Join` combines two subproofs by the binary rule that its [history](normal_form.qvr.md#tracking-degree-and-origin) $\rho$ identifies: composition $\mathbf{B}^n_d$, including application at $n = 0$; substitution $\mathbf{S}_d$; the D combinator at degree $n \ge 1$; or the attachment of a punctuation mark. A `Raise` raises its subproof over the target $T$ in direction $d$ with mode $p$. A `Conjoin` coordinates two subproofs around a coordinator, which it reads from the assignment between them. A `Change` applies the $k$th of the grammar's unary conversions, counting from zero.

Replaying a proof against the signs $w_0 \ldots w_{n-1}$ establishes judgments of the form

$$\delta \rhd [i, j) : X : m,$$

which state that $\delta$ consumes exactly the signs $w_i \ldots w_{j-1}$ and derives the category $X$ with the interpretation $m$. The base case is

$$\frac{w_i = X : m}{\mathsf{Word} \rhd [i, i+1) : X : m}$$

and a binary step has the form

$$\frac{\delta_1 \rhd [i, k) : X_1 : m_1 \qquad \delta_2 \rhd [k, j) : X_2 : m_2}{\mathsf{Join}(\rho, \delta_1, \delta_2) \rhd [i, j) : X : m}$$

subject to the conditions on $\rho$ that the [licensing module](licensing.qvr.md#the-four-conditions) states. A proof is accepted if it derives a judgment over $[0, n)$, that is, if it consumes the entire assignment.

A grammar specifies four things besides the proof: (i) a list of conversions; (ii) a [`Spine`](rules.qvr.md#harmonic-and-crossed-steps), which fixes how a composition is classified as harmonic or crossed; (iii) a [normal-form policy](normal_form.qvr.md#local-restrictions); and (iv) a *permission function*, which may reject any step on the basis of its rule and the categories of its premises.

The fence below declares the types of the module. `Proof`, `Conversion` and `Problem` are exported, while `Settings` and `Result` are private to the replay. A `Conversion` is identified in a proof by its position in the grammar's list. A `Problem` reports why a proof is rejected and where, with positions counted from zero in the assignment:

- `MissingWord(i)`: a `Word` is reached at position $i$ after the assignment is exhausted.
- `MissingCoordinator(i)`: the left conjunct of a `Conjoin` ends at position $i$ and no sign follows it.
- `MissingConversion(k, i)`: a `Change` at position $i$ refers to an index $k$ outside the list of conversions.
- `RuleFailed(ρ, i, j)`: the step with history $\rho$ is rejected over the half-open interval $[i, j)$ that its premises span.
- `UnusedWord(i)`: the proof is complete and the sign at position $i$ is unread.

The type checker establishes only that a proof is a well-formed term of type `Proof`. Whether an assignment licenses the proof is decided by the replay at run time.

```qvr
# Each leaf consumes one lexical sign. The rule at each internal node
# determines how to combine the categories and interpretations of its
# children.
import grammar.sign as G
import grammar.interpretation as I
import categorial as C
import ccg.licensing as K
import ccg.rules as R
import ccg.semantics as S
import ccg.normal_form as N
import std.data as D
import std.syntax.lambda as L

export family Proof : Type deriving (Fold)
    constructor Word : Proof
    constructor Join : N.History * Proof * Proof -> Proof
    constructor Raise : C.Direction * C.Mode * C.Category * Proof -> Proof
    constructor Conjoin : Proof * Proof -> Proof
    constructor Change : Int * Proof -> Proof

#! A conversion specifies a source category, a target category, and an
#! operator on meanings. Its position in the grammar's list identifies it in
#! a proof.
export family Conversion : Type
    constructor Convert : C.Category * C.Category * L.Lambda.Term -> Conversion

export family Problem : Type deriving (Eq, Show)
    constructor MissingWord : Int -> Problem
    constructor MissingCoordinator : Int -> Problem
    constructor MissingConversion : Int * Int -> Problem
    constructor RuleFailed : N.History * Int * Int -> Problem
    constructor UnusedWord : Int -> Problem

family Settings : Type
    constructor Config : D.List[Conversion] * R.Spine * N.Policy * (N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}) -> Settings

family Result[A : Type] : Type
    constructor Done : K.Item * A * D.List[G.Sign[C.Category]] * Int -> Result[A]
    constructor Fail : Problem -> Result[A]

# The unread signs and the position of the first of them.
family Cursor : Type
    constructor At : D.List[G.Sign[C.Category]] * Int -> Cursor
```

## Consuming the lexical assignment

Checking a subtree returns its conclusion together with the part of the assignment it did not consume and the position at which that part begins. The three constructors other than `Word` and `Join` thread the assignment as follows.

For a conjunction, the unread part of the assignment begins with the coordinator once the left conjunct has been checked:

$$\frac{\delta_1 \rhd [i, k) : X_1 : f \qquad w_k = C : c \qquad \delta_2 \rhd [k+1, j) : X_2 : g}{\mathsf{Conjoin}(\delta_1, \delta_2) \rhd [i, j) : X_1 \sqcup X_2 : c\ f\ g}$$

The categories of the two conjuncts must unify, with $X_1 \sqcup X_2$ their unifier, and the permission function then decides whether a coordinator of category $C$ can conjoin expressions of that category. It receives the history `Coordinated`, the unifier and $C$, in that order. The coordinator applies to the meanings of the conjuncts in left-to-right order. The normal-form policy is not consulted at a conjunction.

For type raising, the policy and the permission function are consulted with the history $\mathbf{T}_d$. The permission function receives the source category and the raised category, so a grammar can fix the targets it admits for each source. The forward instance is

$$\frac{\delta \rhd [i, j) : X : a}{\mathsf{Raise}({>}, p, T, \delta) \rhd [i, j) : T/_{p}(T\backslash_{p} X) : \lambda q.\ q\ a}$$

and the backward instance exchanges the two slashes. A `Raise` fails with `RuleFailed` over $[i, j)$ if the [raising operation](rules.qvr.md#type-raising) is undefined for the source and target, if the policy rejects the step given the history of the subproof, or if the permission function returns `None`.

For a unary type change, we adopt a restricted version of the rule in [Hockenmaier and Bisk (2010, p. 467)](https://aclanthology.org/C10-1053/). The grammar lists a finite set of conversions, each of which specifies a source category $Y$, a target category $Z$, and an operator $o$ on meanings:

$$\frac{\delta \rhd [i, j) : X : m \qquad X \text{ and } Y \text{ unify}}{\mathsf{Change}(k, \delta) \rhd [i, j) : Z : o\ m}$$

The restriction is that a conversion cannot apply to the result of another conversion. Without this condition, a pair of conversions between two categories would license proofs of unbounded size over a single word. The conclusion has the target $Z$ as the conversion lists it, whatever the unifier of $X$ and $Y$ is, and neither the policy nor the permission function is consulted.

The fence below defines `replay`, which is private. It is generic in the type `A` of the value built at each node: `tip` supplies the value for a leaf from its item and position, and `branch` supplies the value for an internal node from its item and the values of its children in surface order. `replay` is the fold that `Proof` derives, taken into functions from a cursor, that is, the unread signs and the next position, to a result. Each subproof thus passes its cursor to the one after it. At a `Join` it calls [`combine_in_order`](licensing.qvr.md#the-four-conditions), and it stops at the first failure.

```qvr
# The generated fold gives each subproof a function from the cursor at which
# it starts to its result. Each handler runs its children from left to right,
# passes the cursor that one child returns to the next, and stops at the first
# failure.
define replay[A : Type](settings : Settings, tip : K.Item * Int -> A !{}, branch : K.Item * D.List[A] -> A !{}, proof : Proof, words : D.List[G.Sign[C.Category]], start : Int) : Result[A] !{} =
    let run <- Proof.fold[Cursor -> Result[A] !{}](word, join, raise, conjoin, change, proof)
    run(At(words, start))
where
    define word() : Cursor -> Result[A] !{} =
        return cursor -> read_word(cursor)

    define read_word(cursor : Cursor) : Result[A] !{} =
        let At(unread, position) = cursor
        case unread
            D.Cons(G.Paired(c, m), rest) =>
                let item = K.ItemAt(c, m, N.Lexical)
                let value <- tip(item, position)
                return Done(item, value, rest, position + 1)
            D.Nil =>
                return Fail(MissingWord(position))

    define join(node : N.History * (Cursor -> Result[A] !{}) * (Cursor -> Result[A] !{})) : Cursor -> Result[A] !{} =
        let (step, left, right) = node
        return cursor -> join_at(step, left, right, cursor)

    define join_at(step : N.History, left : Cursor -> Result[A] !{}, right : Cursor -> Result[A] !{}, cursor : Cursor) : Result[A] !{} =
        let Config(_, spine, policy, permit) = settings
        let At(_, left_edge) = cursor
        let first <- left(cursor)
        case first
            Fail(problem) =>
                return Fail(problem)
            Done(a, left_value, remaining, middle) =>
                let second <- right(At(remaining, middle))
                case second
                    Fail(problem) =>
                        return Fail(problem)
                    Done(b, right_value, rest, end) =>
                        let combined <- K.combine_in_order(spine, policy, permit, step, a, b)
                        case combined
                            D.Some(item) =>
                                let value <- branch(item, D.Cons(left_value, D.Cons(right_value, D.Nil)))
                                return Done(item, value, rest, end)
                            D.None =>
                                return Fail(RuleFailed(step, left_edge, end))

    define change(node : Int * (Cursor -> Result[A] !{})) : Cursor -> Result[A] !{} =
        let (index, child) = node
        return cursor -> change_at(index, child, cursor)

    define change_at(index : Int, child : Cursor -> Result[A] !{}, cursor : Cursor) : Result[A] !{} =
        let Config(changes, _, _, _) = settings
        let At(_, left_edge) = cursor
        let conversion <- D.nth[Conversion](changes, index)
        case conversion
            D.Some(Convert(source, target, op)) =>
                let premise <- child(cursor)
                case premise
                    Done(K.ItemAt(c, m, h), child_value, rest, end) =>
                        let compatible <- C.matches(c, source)
                        let previous <- N.History.eq(h, N.Changed)
                        if compatible && not previous then
                            let item = K.ItemAt(target, L.App(op, m), N.Changed)
                            let value <- branch(item, D.Cons(child_value, D.Nil))
                            return Done(item, value, rest, end)
                        else
                            return Fail(RuleFailed(N.Changed, left_edge, end))
                    Fail(problem) =>
                        return Fail(problem)
            D.None =>
                return Fail(MissingConversion(index, left_edge))

    define raise(node : C.Direction * C.Mode * C.Category * (Cursor -> Result[A] !{})) : Cursor -> Result[A] !{} =
        let (d, mode, t, child) = node
        return cursor -> raise_at(d, mode, t, child, cursor)

    define raise_at(d : C.Direction, mode : C.Mode, t : C.Category, child : Cursor -> Result[A] !{}, cursor : Cursor) : Result[A] !{} =
        let Config(_, _, policy, permit) = settings
        let At(_, left_edge) = cursor
        let premise <- child(cursor)
        case premise
            Done(K.ItemAt(x, m, h), child_value, rest, end) =>
                let step = N.Raised(d)
                let ok <- N.allows(policy, step, h, N.Lexical)
                let raised <- R.raise_to(d, mode, x, t)
                case raised
                    D.Some(out) if ok =>
                        let admitted <- permit(step, x, out)
                        case admitted
                            D.Some(_) =>
                                let term <- S.raise_term(m)
                                let item = K.ItemAt(out, term, step)
                                let value <- branch(item, D.Cons(child_value, D.Nil))
                                return Done(item, value, rest, end)
                            D.None =>
                                return Fail(RuleFailed(step, left_edge, end))
                    _ =>
                        return Fail(RuleFailed(step, left_edge, end))
            Fail(problem) =>
                return Fail(problem)

    define conjoin(node : (Cursor -> Result[A] !{}) * (Cursor -> Result[A] !{})) : Cursor -> Result[A] !{} =
        let (left, right) = node
        return cursor -> conjoin_at(left, right, cursor)

    define conjoin_at(left : Cursor -> Result[A] !{}, right : Cursor -> Result[A] !{}, cursor : Cursor) : Result[A] !{} =
        let Config(_, _, _, permit) = settings
        let At(_, left_edge) = cursor
        let first <- left(cursor)
        case first
            Done(K.ItemAt(x, f, _), left_value, D.Cons(G.Paired(conj, op), remaining), middle) =>
                let second <- right(At(remaining, middle + 1))
                case second
                    Done(K.ItemAt(y, g, _), right_value, rest, end) =>
                        let agreement <- C.unify(x, y)
                        case agreement
                            D.Some(shared) =>
                                let admitted <- permit(N.Coordinated, shared, conj)
                                case admitted
                                    D.Some(_) =>
                                        let item = K.ItemAt(shared, L.App(L.App(op, f), g), N.Coordinated)
                                        let coordinator <- tip(K.ItemAt(conj, op, N.Lexical), middle)
                                        let value <- branch(item, D.Cons(left_value, D.Cons(coordinator, D.Cons(right_value, D.Nil))))
                                        return Done(item, value, rest, end)
                                    D.None =>
                                        return Fail(RuleFailed(N.Coordinated, left_edge, end))
                            D.None =>
                                return Fail(RuleFailed(N.Coordinated, left_edge, end))
                    Fail(problem) =>
                        return Fail(problem)
            Done(_, _, D.Nil, middle) =>
                return Fail(MissingCoordinator(middle))
            Fail(problem) =>
                return Fail(problem)
```

## Reading the result

`check` returns the sign derived for the whole assignment, or `None` if any step fails or any sign is left unread. A proof of a noun phrase can satisfy this condition as well as a proof of a sentence can, so apply `grammar.sign.category` to the result to verify that the conclusion has a particular category. To compare interpretations up to normalization, apply `grammar.sign.normal_meaning`. Both operations are defined in [`grammar.sign`](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar/sign.qvr.md).

If the grammar allows unary type changes, pass the list of conversions to `check_with_changes`. Calling `check` amounts to taking this list to be empty, so a proof that contains a `Change` is then rejected.

The permission function takes the history of a step and two categories, and it rejects the step by returning `None`. The two categories are the primary and the secondary premise for a binary combination, the source and the result for raising, and the unified category and the category of the coordinator for a conjunction. For composition and substitution, the `Crossing` it returns restricts the step to harmonic instances, to crossed instances or to neither. For the other rules only the distinction between `Some` and `None` is used.

```qvr
define omit_tip(item : K.Item, position : Int) : Bool !{} =
    return false

define omit_branch(item : K.Item, children : D.List[Bool]) : Bool !{} =
    return false

#! Check the proof against the lexical signs in their order of occurrence.
#! The permission function can reject a step by returning None. Its two
#! arguments after the rule are the primary and secondary categories for a
#! binary combination, the source and result for raising, and the shared
#! category and the coordinator's category for conjunction.
export define check(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : Proof, words : D.List[G.Sign[C.Category]]) : D.Option[G.Sign[C.Category]] !{} =
    check_with_changes(D.Nil, spine, policy, permit, proof, words)

#! Allow a single conversion from X : m to Y : op(m) at a time. Each
#! conversion must occur in the grammar's finite list.
export define check_with_changes(changes : D.List[Conversion], spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : Proof, words : D.List[G.Sign[C.Category]]) : D.Option[G.Sign[C.Category]] !{} =
    let read <- interpretation(changes, spine, policy, permit)
    let result <- read((proof, words))
    case result
        D.Ok(sign) =>
            return D.Some(sign)
        D.Err(_) =>
            return D.None

#! Interpret a checked CCG proof with its lexical assignment.
export define interpretation(
    changes : D.List[Conversion], spine : R.Spine, policy : N.Policy,
    permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{},
) : I.Interpreter[Proof * D.List[G.Sign[C.Category]], Problem, G.Sign[C.Category]] !{} =
    return evidence -> read(evidence)
where
    define read(evidence : Proof * D.List[G.Sign[C.Category]]) : D.Result[Problem, G.Sign[C.Category]] !{} =
        let (proof, words) = evidence
        let result <- trace[Bool](changes, spine, policy, permit, omit_tip, omit_branch, proof, words)
        case result
            D.Ok((sign, _)) =>
                return D.Ok(sign)
            D.Err(problem) =>
                return D.Err(problem)

#! Replay a proof against its assignment from position zero, building a value
#! at each node with tip and branch. Return the derived sign with the value at
#! the root, or the first problem, which is UnusedWord if the proof leaves a
#! sign unread.
export define trace[A : Type](changes : D.List[Conversion], spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, tip : K.Item * Int -> A !{}, branch : K.Item * D.List[A] -> A !{}, proof : Proof, words : D.List[G.Sign[C.Category]]) : D.Result[Problem, G.Sign[C.Category] * A] !{} =
    let result <- replay[A](Config(changes, spine, policy, permit), tip, branch, proof, words, 0)
    case result
        Done(K.ItemAt(c, m, _), value, D.Nil, _) =>
            return D.Ok((G.Paired(c, m), value))
        Done(_, _, D.Cons(_, _), end) =>
            return D.Err(UnusedWord(end))
        Fail(problem) =>
            return D.Err(problem)

```

`trace` makes the replay available to other modules. It takes the functions `tip` and `branch`, which build a value at each leaf and at each internal node, and it returns the derived sign with the value at the root, or the first problem.

`trace` makes the replay available to other modules. It takes the functions `tip` and `branch`, which build a value at each leaf and at each internal node, and it returns the derived sign with the value at the root, or the first problem.

`interpretation` runs the same replay through the [interpretation interface](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar/interpretation.qvr.md) that the grammar packages share. Its evidence is the pair of a proof and its lexical assignment, and it returns either the derived sign or the `Problem` that [`inspect`](inspection.qvr.md#inspecting-a-proof) reports for the same arguments. `check_with_changes` is this interpreter with the problem discarded.

This module contains no tests of its own. The [derivation tests](examples/derivations.qvr.md) hold a lexical assignment fixed and vary the rules, the policy, and the permission function, and the [inspection examples](examples/inspection.qvr.md) compare the tree and each kind of problem with expected values. Both check particular proofs over assignments of at most six signs, and so they support the claims above for those cases only. To relate the words of an accepted proof by the argument positions they fill, or to test whether two proofs differ only in bracketing, see the [proof analysis](analysis.qvr.md) and the [dependency relation](dependencies.qvr.md).

## References

- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)


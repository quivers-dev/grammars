---
title: "Analyzing a supplied proof"
description: "Replays one CCG proof over word variables, interprets coordinators pointwise, and tests whether two proofs differ only in bracketing."
---

Two proofs of the same words may differ in which word fills which argument, or only in the order in which the rules apply. The [dependency relation](dependencies.qvr.md) is defined on the normal skeleton of a proof. This module computes that skeleton for one proof given together with its lexical assignment, as the [proof checker](proof.qvr.md) receives it, and uses the skeleton to compare two such proofs.

Two derivations with the same normal skeleton are instances of what is often termed *spurious ambiguity* ([Eisner, 1996](https://doi.org/10.3115/981863.981874)), and so the skeleton also gives a test for whether two proofs differ in more than their bracketing. The first section fixes the variables that stand for the words. The second analyzes a proof, giving each coordinator the [pointwise interpretation](dependencies.qvr.md#coordination), and the third states the test for equivalence.

## Word variables

The variable with de Bruijn index $i$ outside every binder stands for the meaning of the word at position $i$. An `Analysis` is either `Resolved`, in which case it pairs the derived category and the normal skeleton with the list of dependencies, or `Unresolved`, in which case it holds the problem that the [proof inspector](inspection.qvr.md#inspecting-a-proof) reports. The fence below declares `Analysis` and the private operation `anchor`, which replaces the meaning of each sign with its variable and keeps the category.

```qvr
import grammar.sign as G
import grammar.derivation as V
import categorial as C
import categorial.structure as S
import ccg.dependencies as T
import ccg.rules as R
import ccg.normal_form as N
import ccg.proof as P
import ccg.inspection as J
import std.data as D
import std.syntax.lambda as L

#! A resolved analysis pairs the derived category with the normal form of
#! the skeleton and lists the dependencies in increasing order without
#! repetition. An unresolved analysis reports the problem that the proof
#! inspector found.
export family Analysis : Type
    constructor Resolved : G.Sign[C.Category] * D.List[T.Dependency] -> Analysis
    constructor Unresolved : P.Problem -> Analysis

# The variable with de Bruijn index i outside every binder stands for the
# meaning of the word at position i.
define anchor(words : D.List[G.Sign[C.Category]], position : Int) : D.List[G.Sign[C.Category]] !{} =
    case words
        D.Nil =>
            return D.Nil
        D.Cons(G.Paired(c, _), rest) =>
            let tail <- anchor(rest, position + 1)
            return D.Cons(G.Paired(c, L.Lambda.Term.var(position)), tail)
```

## Analyzing a proof

An analysis inspects the proof twice. The first inspection uses the bare variables and locates each coordinator together with the category it conjoins. The second replaces the meaning of each coordinator with $\Phi_n(x_c)$, the [pointwise coordinator](dependencies.qvr.md#coordination) at the arity $n$ of the conjoined category, and yields the skeleton. Since neither replacement changes a category and the checker consults only the categories when it decides whether a step applies, the two inspections accept or reject the proof together, and a rejection reports the same [problem](inspection.qvr.md#inspecting-a-proof) that the inspector reports for the original assignment.

The first fence below defines the private operations that locate the coordinators in the inspector's tree and substitute their pointwise interpretations into the assignment. A conjunction in that tree has three children, the second of which is the leaf for the coordinator, and the arity is that of the category at the conjunction node.

```qvr
# Each coordination in the inspected tree has three children, the second of
# which is the leaf for the coordinator. Pair the coordinator's position with
# its pointwise interpretation at the arity of the conjoined category.
define coordinators(tree : V.Tree[J.Judgment]) : D.List[Int * L.Lambda.Term] !{} =
    case tree
        V.Tip(_, _) =>
            return D.Nil
        V.DerivationBranch(J.Judged(step, G.Paired(c, _)), children) =>
            let nested <- among(children)
            case (step, children)
                (N.Coordinated, D.Cons(_, D.Cons(V.Tip(_, V.AtToken(p)), _))) =>
                    let spine <- S.arguments(c)
                    let term <- T.conjunction[C.Direction * C.Mode * C.Category](spine, L.Lambda.Term.var(p))
                    return D.Cons((p, term), nested)
                _ =>
                    return nested

define among(children : D.List[V.Tree[J.Judgment]]) : D.List[Int * L.Lambda.Term] !{} =
    case children
        D.Nil =>
            return D.Nil
        D.Cons(child, rest) =>
            let first <- coordinators(child)
            let others <- among(rest)
            D.append[Int * L.Lambda.Term](first, others)

define distribute(words : D.List[G.Sign[C.Category]], sites : D.List[Int * L.Lambda.Term], position : Int) : D.List[G.Sign[C.Category]] !{} =
    case words
        D.Nil =>
            return D.Nil
        D.Cons(G.Paired(c, m), rest) =>
            let tail <- distribute(rest, sites, position + 1)
            let site <- D.lookup[Int, L.Lambda.Term](D.eq_int, position, sites)
            let meaning <- D.option_get_or[L.Lambda.Term](site, m)
            return D.Cons(G.Paired(c, meaning), tail)
```

`analyze` takes the arguments of [`check`](proof.qvr.md#reading-the-result), and `analyze_with_changes` also takes the grammar's list of conversions. The meanings in the assignment are ignored, so the same call serves a grammar whose lexical meanings are placeholders. A `Resolved` result holds the derived category, the β-normal form of the skeleton, and the dependencies in increasing order without repetition.

```qvr
#! Replay the proof over the categories of the assignment and report the
#! derived category, the normal skeleton, and the dependencies. The
#! permission function has the interpretation it has for `ccg.proof.check`.
export define analyze_with_changes(changes : D.List[P.Conversion], spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : P.Proof, words : D.List[G.Sign[C.Category]]) : Analysis !{} =
    let anchored <- anchor(words, 0)
    let first <- J.inspect_with_changes(changes, spine, policy, permit, proof, anchored)
    case first
        J.Rejected(problem) =>
            return Unresolved(problem)
        J.Accepted(_, tree) =>
            let sites <- coordinators(tree)
            let lifted <- distribute(anchored, sites, 0)
            let second <- J.inspect_with_changes(changes, spine, policy, permit, proof, lifted)
            case second
                J.Rejected(problem) =>
                    return Unresolved(problem)
                J.Accepted(G.Paired(c, m), _) =>
                    let normal <- L.Lambda.Term.normalize(m)
                    let found <- T.dependencies(normal)
                    return Resolved(G.Paired(c, normal), found)

#! Analyze a proof in a grammar without unary type changes.
export define analyze(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : P.Proof, words : D.List[G.Sign[C.Category]]) : Analysis !{} =
    analyze_with_changes(D.Nil, spine, policy, permit, proof, words)
```

## Equivalent derivations

We refer to two proofs over the same assignment as *equivalent* if they derive the same category and their skeletons have the same β-normal form. Since β-equality is preserved by substitution, equivalent proofs receive β-equal interpretations under every choice of lexical meanings, provided that coordinators are interpreted pointwise. Equivalent proofs thus have the same dependencies. The converse can fail, since two skeletons that apply a bound variable to the same words in different orders are distinct terms that relate no word to another.

This is the relation whose classes a [normal form](normal_form.qvr.md) is meant to reduce to one derivation each. The [`Eisner`](normal_form.qvr.md#local-restrictions) policy, for instance, rejects the derivation of *Jo likes Mo* that raises the subject and composes it with the verb, and it accepts the equivalent derivation by two applications. The [dependency examples](examples/dependencies.qvr.md#one-reading-two-derivations) check both facts against the same assignment.

`equivalent` compares two analyses. It returns true for two `Resolved` analyses whose categories are equal and whose normal skeletons are equal as de Bruijn terms, that is, up to the names of bound variables. It returns false if either analysis is `Unresolved`, so an unresolved analysis is not equivalent to itself.

```qvr
#! Two resolved analyses are equivalent when their categories are equal and
#! their normal skeletons are equal up to the names of bound variables. An
#! unresolved analysis is equivalent to nothing.
export define equivalent(first : Analysis, second : Analysis) : Bool !{} =
    case (first, second)
        (Resolved(G.Paired(c, m), _), Resolved(G.Paired(d, n), _)) =>
            let same_category <- C.Category.eq(c, d)
            let same_skeleton <- L.Lambda.Term.eq(m, n)
            return same_category && same_skeleton
        _ =>
            return false
```

The test compares β-normal forms and does not η-reduce them. Two proofs of a functional category whose skeletons differ only by η-conversion are thus reported as inequivalent. A true result implies equivalence as defined above, while a false result leaves open that the two interpretations are βη-equal.

This module contains no tests of its own. The [dependency examples](examples/dependencies.qvr.md) check `analyze`, `analyze_with_changes` and `equivalent` on right-node raising, coordination of transitive verbs, a shared object under substitution, an attachment ambiguity, and a type change. For the intermediate signs of the same proofs, see the [inspection examples](examples/inspection.qvr.md).

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)


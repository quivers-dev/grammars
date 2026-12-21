---
title: "Inspecting a proof"
description: "Records the rule and the derived sign at every node of a replayed CCG proof, or reports the first problem."
---

A proof checker that returns only the derived sign does not show how a proof reaches its conclusion or, when the proof is rejected, which step fails. This module replays a proof with [`ccg.proof.trace`](proof.qvr.md#reading-the-result) and records the rule and the derived sign at every node, or reports the first problem.

## Inspecting a proof

To see how a proof derives its conclusion, call `inspect`, or pass a list of conversions to `inspect_with_changes`. These operations use the same replay as `check` and record the judgment at each node, that is, the rule and the derived sign, in a tree of the type that [`grammar.derivation`](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar/derivation.qvr.md) provides for every grammar formalism. An accepted proof yields `Accepted` with the derived sign and this tree, and a rejected proof yields `Rejected` with its problem.

There are three aspects of this tree to note. First, the children of a node are in surface order, so the primary functor of a backward rule follows its argument. Second, a conjunction has three children, including a lexical leaf for the coordinator. Finally, leaf positions count from zero in the input assignment. When the assignment corresponds to part of a larger input, use `grammar.derivation.map_locations` to change the alignment.

On failure, inspection reports the first problem encountered during replay. A binary rule checks its left premise before its right and checks the inference once both are available, so a failure inside a subproof is reported in preference to a failure of the rule that contains it. A missing conversion is reported when its index is looked up, before its child is checked. If the proof succeeds but leaves signs unread, `UnusedWord` gives the position of the first one.

```qvr
import grammar.sign as G
import grammar.derivation as V
import categorial as C
import ccg.licensing as K
import ccg.rules as R
import ccg.normal_form as N
import ccg.proof as P
import std.data as D

#! A proof step and the sign derived at that step.
export family Judgment : Type
    constructor Judged : N.History * G.Sign[C.Category] -> Judgment

export family Inspection : Type
    constructor Accepted : G.Sign[C.Category] * V.Tree[Judgment] -> Inspection
    constructor Rejected : P.Problem -> Inspection

define judgment(item : K.Item) : Judgment !{} =
    let K.ItemAt(c, m, step) = item
    return Judged(step, G.Paired(c, m))

define record_word(item : K.Item, position : Int) : V.Tree[Judgment] !{} =
    let label <- judgment(item)
    return V.Tip(label, V.AtToken(position))

define record_step(item : K.Item, children : D.List[V.Tree[Judgment]]) : V.Tree[Judgment] !{} =
    let label <- judgment(item)
    return V.DerivationBranch(label, children)

export define inspect_with_changes(changes : D.List[P.Conversion], spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : P.Proof, words : D.List[G.Sign[C.Category]]) : Inspection !{} =
    let result <- P.trace[V.Tree[Judgment]](changes, spine, policy, permit, record_word, record_step, proof, words)
    case result
        D.Ok((sign, tree)) =>
            return Accepted(sign, tree)
        D.Err(problem) =>
            return Rejected(problem)

export define inspect(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : P.Proof, words : D.List[G.Sign[C.Category]]) : Inspection !{} =
    inspect_with_changes(D.Nil, spine, policy, permit, proof, words)
```

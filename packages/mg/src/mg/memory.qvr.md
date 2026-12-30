---
title: "Memory measures over derivation trees"
description: "Locates proof leaves in the string, assigns index and outdex, and computes tenure and size measures of parser memory."
---

A parser must remember part of what it has built while it builds a particular derivation, and the amount can be measured. A derivation tree records which lexical items a proof combines and in what
order, but it does not record where each item is pronounced, and so it cannot by itself give that amount for a parser that works through the string from
left to right. Work that derives processing predictions from
[minimalist grammars](https://en.wikipedia.org/wiki/Minimalist_grammar)
answers it with an annotation of the derivation tree: each node receives the
step at which a top-down parser conjectures it and the step at which the
parser has finished working on it, and measures of memory usage are then
computed from the annotated tree
([Kobele, Gerth, & Hale, 2013](https://doi.org/10.1007/978-3-642-39998-5_3);
[Graf & Marcinek, 2014](https://doi.org/10.3115/v1/W14-2004);
[Graf, Monette, & Zhang, 2017, §§2.3 and 3](https://doi.org/10.15398/jlm.v5i1.157)).

This module computes that annotation for an explicit
[`Tree`](derivations.qvr.md) checked against a lexicon. It exports (i)
`annotate`, which assigns each node its index and outdex, and (ii) `memory`,
which reports the tenure-based and size-based measures of
[Graf, Monette, & Zhang (2017, §3.2)](https://doi.org/10.15398/jlm.v5i1.157). Both depend on two analyses of the proof:
[`mg.memory.leaves`](memory/leaves.qvr.md) recovers the position of every leaf
in the derived string, including repeated and silent leaves, and
[`mg.memory.movement`](memory/movement.qvr.md) pairs each moving subtree with
the Move node at which it lands for the last time. Each function returns
`D.None` for a proof that fails to converge at the start category, and so a
measure is reported only for a derivation that the
[chain operations](operations.qvr.md) license.

This module also re-exports `ranks` and `locate` from `mg.memory.leaves`.

The measures are defined on a completed proof, since the outdex of a node is
fixed only once the entire derivation is. `memory` thus reports what a parser
following the given derivation would have had to hold. It does not report what
an incremental parser holds at a given prefix of the string, where several
derivations remain open: that would need the parser's agenda, which a single
proof does not determine.

```qvr
import mg.chains as M
import mg.derivations as T
import mg.memory.leaves as Leaves
import mg.memory.movement as Movement
import std.data as D
open M
open Leaves
open Movement

export Leaves.locate
export Leaves.ranks
```

## The order of a top-down parse

The top-down parser of [Stabler (2013)](https://doi.org/10.1111/tops.12031)
builds a derivation tree from the root downward, and it differs from [recursive
descent](https://en.wikipedia.org/wiki/Recursive_descent_parser) for a
context-free grammar in which daughter it expands first: the daughter that
contains the leftmost unscanned word of the string, which may be the right
daughter when that daughter contains a mover. [Graf, Monette, & Zhang (2017,
§2.3, pp. 68–69)](https://doi.org/10.15398/jlm.v5i1.157) abstract away from the parser's items and describe its
behavior as an annotation of the derivation tree, wherein the *index* of a
node is the step at which the parser first conjectures it and the *outdex* is
the step at which the parser has finished working on it.

`annotate` computes the annotation by simulating the parser's
[priority queue](https://en.wikipedia.org/wiki/Priority_queue) over the nodes
of the proof. Let $\rho(l)$ be the rank of a leaf $l$, that is, its position
in the derived string as
[`ranks`](memory/leaves.qvr.md#reading-positions-off-indicator-spellings)
computes it, with silent leaves counted. The *key* of a node $n$ is the least
rank among the leaves it dominates:

$$
\kappa(n) = \min \{\, \rho(l) : l \text{ is a leaf and } n \text{ reflexively dominates } l \,\}.
$$

The queue initially holds the root, whose index is $\iota(\mathrm{root}) = 1$.
At step $c = 1, 2, \ldots$ the parser removes the node $n_c$ with the least key
from the queue $Q_c$, finishes it, and conjectures its daughters. The display
gives the node removed, its outdex $o(n_c)$, the index of its daughters, and
the next queue:

$$
n_c = \operatorname*{arg\,min}_{n \in Q_c} \kappa(n),
\qquad
o(n_c) = c + 1,
\qquad
\iota(d) = c + 1 \text{ for each daughter } d \text{ of } n_c,
\qquad
Q_{c+1} = (Q_c \setminus \{n_c\}) \cup \mathrm{daughters}(n_c).
$$

Two nodes in the queue dominate disjoint sets of leaves and distinct leaves
have distinct ranks, so their keys differ and the minimum is unique. A leaf is
finished by scanning it, which also takes one step. The index of every node
other than the root is thus the outdex of its mother, and a proof with $N$
nodes ends with outdices $2, \ldots, N + 1$, each assigned once.

A potential worry is that this procedure is not the declarative one that
[Graf, Monette, & Zhang (2017, pp. 69–70)](https://doi.org/10.15398/jlm.v5i1.157) give, which is stated in four clauses
over the s-precedence relation of their Definition 1, that is, precedence
among the counterparts of derivation nodes in the phrase structure tree. We do
not prove the two equivalent. But the simulation orders sister nodes by the
criterion that those authors state on p. 68 (of two sisters, the one that
dominates the leftmost leaf of the derived string is expanded first), and it
reproduces every index and outdex of the derivation in their Figure 7, which
the [worked example](examples/memory.qvr.md) checks node by node. No other
derivation is compared with the declarative procedure.

The simulation departs from the source in one respect. Definition 1 places a
node that moves at its final landing site, and the source does not consider
covert movement. Since a rank is the position at which a leaf is pronounced, a
chain that is checked covertly is ordered here by the position at which it is
pronounced.

The block below exports `Visit` and `annotate`. A `Visit` gives one node of
the proof: its `address`, which is the list of zero-based daughter indices on
the path from the root; its `step`, which is the
[`ProofStep`](derivations.qvr.md#inspecting-a-proof) label that `project`
assigns, with a leaf labeled by its index in the caller's lexicon; and its
`index` and `outdex`. `annotate` returns the visits in the order in which the
parser finishes the nodes. It returns `D.None` when the proof does not
converge at `start`, and also when some leaf has no rank, which happens just
in case the derivation discards the leaf's chain, since the key of a node
above that leaf is then undefined.

```qvr
#! One node of the proof with the step at which the parser conjectures it and
#! the step at which it has finished working on it.
export record Visit {address : D.List[Int], step : T.ProofStep, index : Int, outdex : Int}

family Prediction : Type
    constructor Predicted : Int, Int, D.List[Int], T.Tree -> Prediction

define total(order : D.List[D.Option[Int]]) : D.Option[D.List[Int]] !{} =
    D.List.fold[D.Option[Int], D.Option[D.List[Int]]](none_missing, gather, order)
where
    define none_missing(nothing : Unit) : D.Option[D.List[Int]] !{} =
        return D.Some(D.Nil)
    define gather(rank : D.Option[Int], more : D.Option[D.List[Int]]) : D.Option[D.List[Int]] !{} =
        case (rank, more)
            (D.Some(r), D.Some(values)) =>
                return D.Some(D.Cons(r, values))
            _ =>
                return D.None

define leftmost(proof : T.Tree, order : D.List[Int]) : D.Option[Int] !{} =
    T.Tree.fold[D.Option[Int]](leaf, join, attract, proof)
where
    define leaf(occurrence : Int) : D.Option[Int] !{} =
        D.nth[Int](order, occurrence)
    define join(step : Pronunciation * D.Option[Int] * D.Option[Int]) : D.Option[Int] !{} =
        let (_, head, argument) = step
        case (head, argument)
            (D.Some(a), D.Some(b)) =>
                if a <= b then
                    return D.Some(a)
                else
                    return D.Some(b)
            _ =>
                return D.None
    define attract(step : Int * Pronunciation * D.Option[Int]) : D.Option[Int] !{} =
        let (_, _, below) = step
        return below

define predict(proof : T.Tree, order : D.List[Int], index : Int, address : D.List[Int], queue : D.List[Prediction]) : D.Option[D.List[Prediction]] !{} =
    let key <- leftmost(proof, order)
    case key
        D.Some(k) =>
            return D.Some(D.Cons(Predicted(k, index, address, proof), queue))
        _ =>
            return D.None

# The first prediction with the smallest key, and the others in queue order.
define least(first : Prediction, rest : D.List[Prediction]) : Prediction * D.List[Prediction] !{} =
    D.fold_left[Prediction, Prediction * D.List[Prediction]](compare, (first, (D.Nil : D.List[Prediction])), rest)
where
    define compare(state : Prediction * D.List[Prediction], other : Prediction) : Prediction * D.List[Prediction] !{} =
        let Predicted(a, _, _, _) = state[0]
        let Predicted(b, _, _, _) = other
        if a <= b then
            let kept <- D.append[Prediction](state[1], D.Cons(other, D.Nil))
            return (state[0], kept)
        else
            let kept <- D.append[Prediction](state[1], D.Cons(state[0], D.Nil))
            return (other, kept)

define descend(used : D.List[Int], order : D.List[Int], queue : D.List[Prediction], clock : Int) : D.Option[D.List[Visit]] !{} =
    case queue
        D.Nil =>
            return D.Some(D.Nil)
        D.Cons(first, others) =>
            let chosen <- least(first, others)
            let Predicted(_, index, address, proof) = chosen[0]
            let outdex = clock + 1
            case proof
                T.Leaf(occurrence) =>
                    let entry <- D.nth[Int](used, occurrence)
                    let later <- descend(used, order, chosen[1], outdex)
                    case (entry, later)
                        (D.Some(lexical_index), D.Some(visits)) =>
                            return D.Some(D.Cons({address = address, step = T.LexicalEntry(lexical_index), index = index, outdex = outdex}, visits))
                        _ =>
                            return D.None
                T.Join(spell, selector, selected) =>
                    let left <- child(address, 0)
                    let right <- child(address, 1)
                    let with_argument <- predict(selected, order, outdex, right, chosen[1])
                    case with_argument
                        D.Some(queue_one) =>
                            let with_head <- predict(selector, order, outdex, left, queue_one)
                            case with_head
                                D.Some(queue_two) =>
                                    let later <- descend(used, order, queue_two, outdex)
                                    case later
                                        D.Some(visits) =>
                                            return D.Some(D.Cons({address = address, step = T.MergeStep(spell), index = index, outdex = outdex}, visits))
                                        _ =>
                                            return D.None
                                _ =>
                                    return D.None
                        _ =>
                            return D.None
                T.Attract(which, spell, subtree) =>
                    let only <- child(address, 0)
                    let with_child <- predict(subtree, order, outdex, only, chosen[1])
                    case with_child
                        D.Some(queue_one) =>
                            let later <- descend(used, order, queue_one, outdex)
                            case later
                                D.Some(visits) =>
                                    return D.Some(D.Cons({address = address, step = T.MoveStep(which, spell), index = index, outdex = outdex}, visits))
                                _ =>
                                    return D.None
                        _ =>
                            return D.None

#! Annotate each node of a converging proof with its index and outdex, listing
#! the nodes in the order in which the parser finishes them.
export define annotate(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : D.Option[D.List[Visit]] !{} =
    let partial <- ranks(rules, lexicon, start, proof)
    case partial
        D.Some(values) =>
            let complete <- total(values)
            case complete
                D.Some(order) =>
                    let numbered <- relabel(proof, 0)
                    let used <- uses(proof, (D.Nil : D.List[Int]))
                    let queue <- predict(numbered[0], order, 1, (D.Nil : D.List[Int]), (D.Nil : D.List[Prediction]))
                    case queue
                        D.Some(initial) =>
                            descend(used, order, initial, 1)
                        _ =>
                            return D.None
                _ =>
                    return D.None
        _ =>
            return D.None
```

## Tenure and size

[Graf, Monette, & Zhang (2017, Definition 2, p. 73)](https://doi.org/10.15398/jlm.v5i1.157) define the *tenure* of a
node $n$ as the number of steps for which the parser holds it,

$$
\mathrm{ten}(n) = o(n) - \iota(n),
$$

and call a tenure *trivial* when $\mathrm{ten}(n) \leq 2$. Of two sisters, the
one that the parser expands second has a tenure of at least $2$ in any
derivation, so a tenure of $2$ reflects nothing beyond binary branching (the
source refers to [Graf & Marcinek, 2014](https://doi.org/10.3115/v1/W14-2004),
for the choice of threshold). Writing $T$ for the set of nodes of the proof,
the tenure-based measures are the largest tenure, the sum of the nontrivial
tenures, and the number of nodes with a nontrivial tenure:

$$
\mathrm{MaxT} = \max_{n \in T} \mathrm{ten}(n),
\qquad
\mathrm{SumT} = \sum_{\substack{n \in T \\ \mathrm{ten}(n) > 2}} \mathrm{ten}(n),
\qquad
\mathrm{Box} = \bigl|\{\, n \in T : \mathrm{ten}(n) > 2 \,\}\bigr|.
$$

$\mathrm{MaxT}$ and $\mathrm{SumT}$ are due to
[Kobele, Gerth, & Hale (2013)](https://doi.org/10.1007/978-3-642-39998-5_3), and
$\mathrm{Box}$, which measures the *payload* of the derivation, to
[Graf & Marcinek (2014)](https://doi.org/10.3115/v1/W14-2004); we take both
attributions from [Graf, Monette, & Zhang (2017, §3.2, pp. 73–74)](https://doi.org/10.15398/jlm.v5i1.157).

The size-based measures are the counterparts of these for movement
dependencies. Let $M$ be the set of nodes that are the root of a subtree
undergoing movement, and for $m \in M$ let $f(m)$ be the highest Move node to
which that subtree moves, as
[`displacements`](memory/movement.qvr.md#movement-dependencies) computes it.
The measures are stated over the difference between the index of a mover and
the index of its highest Move node. This difference grows with the number of
steps that separate the point at which the parser commits to a landing site
from the point at which it reaches the phrase that lands there. We refer to
the difference as the *size* of the dependency, though the source reserves
*size* for a property of individual parse items (the third clause of its
Definition 2), which this module does not compute. The source also writes
$f(m)$ for the index of the Move node itself, where the display below writes
$\iota(f(m))$.

$$
\mathrm{Movers} = |M|,
\qquad
\mathrm{MaxS} = \max_{m \in M} \bigl(\iota(m) - \iota(f(m))\bigr),
\qquad
\mathrm{SumS} = \sum_{m \in M} \bigl(\iota(m) - \iota(f(m))\bigr).
$$

$\mathrm{SumS}$ is the measure that
[Graf et al. (2015)](https://doi.org/10.3115/v1/W15-2301) introduce under the
name Gap, and $\mathrm{Movers}$ and $\mathrm{MaxS}$ are its counterparts to
$\mathrm{Box}$ and $\mathrm{MaxT}$ ([Graf, Monette, & Zhang, 2017, §3.2,
pp. 74–75](https://doi.org/10.15398/jlm.v5i1.157)). A Move node dominates the phrase it attracts, so every size is
positive, and I take the maximum over an empty $M$ to be $0$.

The fields of `Memory` are these six quantities in the order $\mathrm{MaxT}$,
$\mathrm{SumT}$, $\mathrm{Box}$, $\mathrm{Movers}$, $\mathrm{MaxS}$,
$\mathrm{SumS}$. The averages $\mathrm{AvgT} = \mathrm{SumT} / \mathrm{Box}$
and $\mathrm{AvgS} = \mathrm{SumS} / \mathrm{Movers}$ of the source are
quotients of exported fields. They are undefined for a derivation with no
boxed node or no mover, and so `Memory` reports the numerators and
denominators and leaves the division to the caller.

The block below exports `tenure`, `Memory`, `dependency_size`, and `memory`.
`dependency_size` looks up the two addresses of a
[`Displacement`](memory/movement.qvr.md#movement-dependencies) among the
visits and returns `D.None` when either is absent. `memory` returns `D.None`
exactly when `annotate` or `displacements` does, and so in particular for a
proof with a discarded chain. The type checker establishes only that these
functions are pure and have the stated result types; that the six fields
equal the displayed quantities is checked on the derivations of the examples.

```qvr
#! The number of steps for which the parser holds a node.
export define tenure(visit : Visit) : Int !{} =
    return visit.outdex - visit.index
export record Memory {max_tenure : Int, sum_tenure : Int, payload : Int, movers : Int, max_size : Int, sum_size : Int}

define index_of(address : D.List[Int], visits : D.List[Visit]) : D.Option[Int] !{} =
    let found <- D.find[Visit](at_address, visits)
    case found
        D.Some(visit) =>
            return D.Some(visit.index)
        _ =>
            return D.None
where
    define at_address(visit : Visit) : Bool !{} =
        D.List.eq[Int](D.eq_int, address, visit.address)

#! The difference between the index of a mover and the index of the Move node
#! at which it lands.
export define dependency_size(visits : D.List[Visit], dependency : Displacement) : D.Option[Int] !{} =
    let Landed(root, target) = dependency
    let low <- index_of(root, visits)
    let high <- index_of(target, visits)
    case (low, high)
        (D.Some(i), D.Some(f)) =>
            return D.Some(i - f)
        _ =>
            return D.None

define tenures(visits : D.List[Visit]) : Int * Int * Int !{} =
    D.fold_left[Visit, Int * Int * Int](held, (0, 0, 0), visits)
where
    define held(state : Int * Int * Int, visit : Visit) : Int * Int * Int !{} =
        let (best, sum, count) = state
        let t <- tenure(visit)
        let top = select(t > best, t, best)
        if t > 2 then
            return (top, sum + t, count + 1)
        else
            return (top, sum, count)

define sizes(visits : D.List[Visit], dependencies : D.List[Displacement]) : D.Option[Int * Int * Int] !{} =
    D.fold_left[Displacement, D.Option[Int * Int * Int]](measured, D.Some((0, 0, 0)), dependencies)
where
    define measured(state : D.Option[Int * Int * Int], dependency : Displacement) : D.Option[Int * Int * Int] !{} =
        let s <- dependency_size(visits, dependency)
        case (state, s)
            (D.Some((best, sum, count)), D.Some(n)) =>
                return D.Some((select(n > best, n, best), sum + n, count + 1))
            _ =>
                return D.None

#! The tenure-based and size-based measures of a converging proof.
export define memory(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : D.Option[Memory] !{} =
    let visits <- annotate(rules, lexicon, start, proof)
    let dependencies <- displacements(rules, lexicon, start, proof)
    case (visits, dependencies)
        (D.Some(nodes), D.Some(arcs)) =>
            let held <- tenures(nodes)
            let moved <- sizes(nodes, arcs)
            case moved
                D.Some(distances) =>
                    return D.Some({max_tenure = held[0], sum_tenure = held[1], payload = held[2], movers = distances[2], max_size = distances[0], sum_size = distances[1]})
                _ =>
                    return D.None
        _ =>
            return D.None
```

These measures idealize the parser as one that never pursues a wrong analysis
([Graf, Monette, & Zhang, 2017, §3.1, p. 72](https://doi.org/10.15398/jlm.v5i1.157)), so they bear on the cost of
building the correct derivation and do not measure the cost of finding it.
They are also relative to an analysis: two lexicons that derive the same
string by different proofs can differ on every measure, and it is this
dependence that the cited work uses to compare syntactic proposals. The
[worked example](examples/memory.qvr.md) applies the measures to a
topicalization and to its canonical counterpart.

## References

- Graf, T., Fodor, B., Monette, J., Rachiele, G., Warren, A., & Zhang, C. (2015). A refined notion of memory usage for minimalist parsing. *Proceedings of the 14th Meeting on the Mathematics of Language (MoL 2015)*, 1–14. [doi:10.3115/v1/W15-2301](https://doi.org/10.3115/v1/W15-2301)
- Graf, T., & Marcinek, B. (2014). Evaluating evaluation metrics for minimalist parsing. *Proceedings of the Fifth Workshop on Cognitive Modeling and Computational Linguistics*, 28–36. [doi:10.3115/v1/W14-2004](https://doi.org/10.3115/v1/W14-2004)
- Graf, T., Monette, J., & Zhang, C. (2017). Relative clauses as a benchmark for Minimalist parsing. *Journal of Language Modelling*, 5(1), 57–106. [doi:10.15398/jlm.v5i1.157](https://doi.org/10.15398/jlm.v5i1.157)
- Kobele, G. M., Gerth, S., & Hale, J. (2013). Memory resource allocation in top-down minimalist parsing. *Formal Grammar*, 32–51. [doi:10.1007/978-3-642-39998-5_3](https://doi.org/10.1007/978-3-642-39998-5_3)
- Stabler, E. P. (2013). Two models of minimalist, incremental syntactic analysis. *Topics in Cognitive Science*, 5(3), 611–633. [doi:10.1111/tops.12031](https://doi.org/10.1111/tops.12031)

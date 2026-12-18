---
title: "Memory measures over derivation trees"
description: "Locates proof leaves in the string, assigns index and outdex, and computes tenure and size measures of parser memory."
---

A derivation tree records which lexical items a proof combines and in what
order, but it does not record where each item is pronounced, and so it cannot by
itself say how much a parser working through the string from left to right
would have to remember. Work on minimalist parsing that derives processing
predictions from [minimalist grammars](https://en.wikipedia.org/wiki/Minimalist_grammar)
answers this question with an annotation of the derivation tree: each node
receives the step at which a top-down parser conjectures it and the step at
which the parser has finished working on it, and measures of memory usage are
then read off the annotated tree
([Kobele, Gerth, & Hale, 2013](https://doi.org/10.1007/978-3-642-39998-5_3);
[Graf & Marcinek, 2014](https://doi.org/10.3115/v1/W14-2004);
[Graf, Monette, & Zhang, 2017](https://doi.org/10.15398/jlm.v5i1.157)).

This module computes that annotation for an explicit [`Tree`](derivations.qvr.md)
checked against a lexicon. It provides (i) `annotate`, which assigns each node
its index and outdex, and (ii) `memory`, which reports the tenure-based and
size-based measures of [Graf, Monette, & Zhang (2017)](https://doi.org/10.15398/jlm.v5i1.157).
Both rest on two analyses of the proof:
[`mg.memory.leaves`](memory/leaves.qvr.md) recovers the position of every leaf
in the derived string, including repeated and silent leaves, and
[`mg.memory.movement`](memory/movement.qvr.md) pairs each moving subtree with
the Move node at which it lands for the last time. Each function returns
`D.None` for a proof that fails to converge at the start category, so a measure
is only ever reported for a derivation that the
[chain operations](operations.qvr.md) license.

These measures are read off a completed proof. The outdex of a node is the step
at which the parser finishes working on it, and that step is fixed only once the
whole derivation is, so `memory` reports what a parser following the given
derivation would have had to hold, not what an incremental parser holds at a
given prefix of the string, where several derivations remain open. A measure
over prefix states would need the parser's agenda, which records every analysis
still under consideration, and not a single proof.

```qvr
import mg.chains as M
import mg.derivations as T
import mg.memory.leaves as Leaves
import mg.memory.movement as Movement
import std.data as D
open M
open Leaves
open Movement
```

## The order of a top-down parse

The top-down parser of [Stabler (2013)](https://doi.org/10.1111/tops.12031)
builds a derivation tree from the root downward, and it differs from [recursive
descent](https://en.wikipedia.org/wiki/Recursive_descent_parser) for a
context-free grammar in which daughter it expands first: the daughter that
contains the leftmost unscanned word of the string, which may be the right
daughter when that daughter contains a mover. [Graf, Monette, & Zhang (2017,
§2.3)](https://doi.org/10.15398/jlm.v5i1.157) abstract away from the parser's
items and describe its behavior as an annotation of the derivation tree, wherein
the *index* of a node is the step at which the parser first conjectures it and
the *outdex* is the step at which the parser has finished working on it.

We compute the annotation by simulating the parser's
[priority queue](https://en.wikipedia.org/wiki/Priority_queue) over the nodes of
the proof. Let the *key* of a node $n$ be the least rank among the leaves it
dominates,

$$
\kappa(n) = \min \{\, \rho(l) : l \text{ is a leaf and } n \text{ reflexively dominates } l \,\}.
$$

The queue initially holds the root, whose index is $\iota(\mathrm{root}) = 1$.
At step $c = 1, 2, \ldots$ the parser removes the node $n_c$ with the least key
from the queue $Q_c$, finishes it, and conjectures its daughters:

$$
n_c = \operatorname*{arg\,min}_{n \in Q_c} \kappa(n),
\qquad
o(n_c) = c + 1,
\qquad
\iota(d) = c + 1 \text{ for each daughter } d \text{ of } n_c,
\qquad
Q_{c+1} = (Q_c \setminus \{n_c\}) \cup \mathrm{daughters}(n_c).
$$

Two nodes in the queue dominate disjoint sets of leaves, so their keys differ
and the minimum is unique. A leaf is finished by scanning it, which also takes
one step. The index of every node other than the root is thus the outdex of its
mother, and a proof with $N$ nodes ends with outdices $2, \ldots, N + 1$, each
assigned once.

A potential worry is that this procedure is not the declarative definition that
[Graf, Monette, & Zhang (2017, Definition 1)](https://doi.org/10.15398/jlm.v5i1.157)
give, which is stated in terms of precedence among the counterparts of
derivation nodes in the derived tree. While we do not prove the two equivalent,
the simulation orders sister nodes by exactly the criterion they describe (the
sister that dominates the leftmost leaf is expanded first), and it reproduces
every index and outdex of the derivation in their Figure 7, which the
[worked example](examples/memory.qvr.md) checks node by node.

Since the key of a node is undefined when one of its leaves has no rank,
`annotate` returns `D.None` for a proof with a discarded chain.

```qvr
#! One node of the proof with the step at which the parser conjectures it and
#! the step at which it has finished working on it.
export record Visit {address : D.List[Int], step : T.ProofStep, index : Int, outdex : Int}

family Prediction : Type
    constructor Predicted : Int * Int * D.List[Int] * T.Tree -> Prediction

define total(order : D.List[D.Option[Int]]) : D.Option[D.List[Int]] !{} =
    case order
        D.Nil =>
            return D.Some(D.Nil)
        D.Cons(D.Some(r), rest) =>
            let more <- total(rest)
            case more
                D.Some(values) =>
                    return D.Some(D.Cons(r, values))
                _ =>
                    return D.None
        _ =>
            return D.None

define leftmost(proof : T.Tree, order : D.List[Int]) : D.Option[Int] !{} =
    case proof
        T.Leaf(occurrence) =>
            D.nth[Int](order, occurrence)
        T.Join(_, selector, selected) =>
            let head <- leftmost(selector, order)
            let argument <- leftmost(selected, order)
            case (head, argument)
                (D.Some(a), D.Some(b)) =>
                    if a <= b then
                        return D.Some(a)
                    else
                        return D.Some(b)
                _ =>
                    return D.None
        T.Attract(_, _, subtree) =>
            leftmost(subtree, order)

define predict(proof : T.Tree, order : D.List[Int], index : Int, address : D.List[Int], queue : D.List[Prediction]) : D.Option[D.List[Prediction]] !{} =
    let key <- leftmost(proof, order)
    case key
        D.Some(k) =>
            return D.Some(D.Cons(Predicted(k, index, address, proof), queue))
        _ =>
            return D.None

define least(first : Prediction, rest : D.List[Prediction]) : Prediction * D.List[Prediction] !{} =
    case rest
        D.Nil =>
            return (first, (D.Nil : D.List[Prediction]))
        D.Cons(other, more) =>
            let Predicted(a, _, _, _) = first
            let Predicted(b, _, _, _) = other
            if a <= b then
                let found <- least(first, more)
                return (found[0], D.Cons(other, found[1]))
            else
                let found <- least(other, more)
                return (found[0], D.Cons(first, found[1]))

define child(address : D.List[Int], which : Int) : D.List[Int] !{} =
    D.append[Int](address, D.Cons(which, D.Nil))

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

[Graf, Monette, & Zhang (2017, Definition 2)](https://doi.org/10.15398/jlm.v5i1.157)
define the *tenure* of a node $n$ as the number of steps for which the parser
holds it,

$$
\mathrm{ten}(n) = o(n) - \iota(n),
$$

and call a tenure *trivial* when $\mathrm{ten}(n) \leq 2$. Of two sisters, the
one that the parser expands second has a tenure of at least $2$ in any
derivation, so a tenure of $2$ reflects nothing beyond binary branching (see
[Graf & Marcinek, 2014](https://doi.org/10.3115/v1/W14-2004), for the choice of
threshold). Writing $T$ for the set of nodes
of the proof, the tenure-based measures are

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
[Graf & Marcinek (2014)](https://doi.org/10.3115/v1/W14-2004).

The size-based measures mirror these for movement dependencies. They are
stated over the difference between the index of a mover and the index of its
highest Move node, which grows with the number of steps that separate the point
at which the parser commits to a landing site from the point at which it
reaches the phrase that lands there. We refer to this difference as the size of
the dependency, acknowledging that the same authors also use *size* for a
property of individual parse items that we do not compute.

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
$\mathrm{Box}$ and $\mathrm{MaxT}$
([Graf, Monette, & Zhang, 2017, §3.2](https://doi.org/10.15398/jlm.v5i1.157)).
A Move node dominates the phrase it attracts, so every size is positive, and we
take the maximum over an empty $M$ to be $0$. The fields of `Memory` are these
six quantities in the order $\mathrm{MaxT}$, $\mathrm{SumT}$, $\mathrm{Box}$,
$\mathrm{Movers}$, $\mathrm{MaxS}$, $\mathrm{SumS}$. The averages
$\mathrm{AvgT} = \mathrm{SumT} / \mathrm{Box}$ and
$\mathrm{AvgS} = \mathrm{SumS} / \mathrm{Movers}$ are quotients of exported
fields and are undefined for a derivation with no boxed node or no mover, which
is why `Memory` reports the numerators and denominators and leaves the division
to the caller.

```qvr
#! The number of steps for which the parser holds a node.
export define tenure(visit : Visit) : Int !{} =
    return visit.outdex - visit.index
export record Memory {max_tenure : Int, sum_tenure : Int, payload : Int, movers : Int, max_size : Int, sum_size : Int}

define index_of(address : D.List[Int], visits : D.List[Visit]) : D.Option[Int] !{} =
    case visits
        D.Nil =>
            return D.None
        D.Cons(visit, rest) =>
            let same <- D.List.eq[Int](D.eq_int, address, visit.address)
            if same then
                return D.Some(visit.index)
            else
                index_of(address, rest)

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

define tenures(visits : D.List[Visit], best : Int, sum : Int, count : Int) : Int * Int * Int !{} =
    case visits
        D.Nil =>
            return (best, sum, count)
        D.Cons(visit, rest) =>
            let t <- tenure(visit)
            let top = select(t > best, t, best)
            if t > 2 then
                tenures(rest, top, sum + t, count + 1)
            else
                tenures(rest, top, sum, count)

define sizes(visits : D.List[Visit], dependencies : D.List[Displacement], best : Int, sum : Int, count : Int) : D.Option[Int * Int * Int] !{} =
    case dependencies
        D.Nil =>
            return D.Some((best, sum, count))
        D.Cons(dependency, rest) =>
            let s <- dependency_size(visits, dependency)
            case s
                D.Some(n) =>
                    sizes(visits, rest, select(n > best, n, best), sum + n, count + 1)
                _ =>
                    return D.None

#! The tenure-based and size-based measures of a converging proof.
export define memory(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : D.Option[Memory] !{} =
    let visits <- annotate(rules, lexicon, start, proof)
    let dependencies <- displacements(rules, lexicon, start, proof)
    case (visits, dependencies)
        (D.Some(nodes), D.Some(arcs)) =>
            let held <- tenures(nodes, 0, 0, 0)
            let moved <- sizes(nodes, arcs, 0, 0, 0)
            case moved
                D.Some(distances) =>
                    return D.Some({max_tenure = held[0], sum_tenure = held[1], payload = held[2], movers = distances[2], max_size = distances[0], sum_size = distances[1]})
                _ =>
                    return D.None
        _ =>
            return D.None
```

These measures idealize the parser as one that never pursues a wrong analysis,
so they bear on the cost of building the correct derivation and not on the cost
of finding it. They are also relative to an analysis: two lexicons that derive
the same string by different proofs can differ on every measure, which is what
allows the measures to compare syntactic proposals. The

## References

- Graf, T., Fodor, B., Monette, J., Rachiele, G., Warren, A., & Zhang, C. (2015). A refined notion of memory usage for minimalist parsing. *Proceedings of the 14th Meeting on the Mathematics of Language (MoL 2015)*, 1–14. [doi:10.3115/v1/W15-2301](https://doi.org/10.3115/v1/W15-2301)
- Graf, T., & Marcinek, B. (2014). Evaluating evaluation metrics for minimalist parsing. *Proceedings of the Fifth Workshop on Cognitive Modeling and Computational Linguistics*, 28–36. [doi:10.3115/v1/W14-2004](https://doi.org/10.3115/v1/W14-2004)
- Graf, T., Monette, J., & Zhang, C. (2017). Relative clauses as a benchmark for Minimalist parsing. *Journal of Language Modelling*, 5(1), 57–106. [doi:10.15398/jlm.v5i1.157](https://doi.org/10.15398/jlm.v5i1.157)
- Kobele, G. M., Gerth, S., & Hale, J. (2013). Memory resource allocation in top-down minimalist parsing. *Formal Grammar*, 32–51. [doi:10.1007/978-3-642-39998-5_3](https://doi.org/10.1007/978-3-642-39998-5_3)
- Stabler, E. P. (2013). Two models of minimalist, incremental syntactic analysis. *Topics in Cognitive Science*, 5(3), 611–633. [doi:10.1111/tops.12031](https://doi.org/10.1111/tops.12031)

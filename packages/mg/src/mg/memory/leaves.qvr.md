---
title: "Where the leaves of a proof are pronounced"
description: "Recovers the position of every leaf of a converging proof in the derived string, including repeated and silent leaves."
---

The [memory measures](../memory.qvr.md) need to know where in the string each
leaf of a proof is pronounced. A [`Tree`](../derivations.qvr.md) does not
record this, since a leaf names an entry of the lexicon and the same entry can
be used several times. This module provides `ranks`, which orders the
occurrences of entries in a proof by their position in the derived string, and
`locate`, which attaches each position to the corresponding tip of the
projected tree. Each returns `D.None` for a proof that fails to converge at the
start category.

```qvr
import grammar.derivation as V
import mg.chains as M
import mg.derivations as T
import std.data as D
open M
```

## Occurrences of lexical entries

A `Leaf` names an entry of the lexicon, and the same entry can be used several
times in one proof. To talk about where a particular use is pronounced, we need
the *occurrences* of a proof $t$: its leaves $l_0, \ldots, l_{n-1}$ in proof
order, in which the selector of each [`Join`](../derivations.qvr.md) precedes the
selected expression. We refer to the lexicon that has one entry per occurrence
as the *occurrence lexicon* of $t$. In it, entry $i$ has the features of the
entry that $l_i$ names, and the proof is relabeled so that $l_i$ is `Leaf(i)`.

The occurrence lexicon lets us choose a pronunciation for each occurrence
separately. Writing $\mathrm{Lex}[\sigma]$ for the occurrence lexicon in which
occurrence $i$ is spelled $\sigma(i)$, the functions below build
$\mathrm{Lex}[\sigma]$ for the two-valued spellings that the rest of the module
uses and pass it to [`realize`](../derivations.qvr.md#one-grammar-for-the-entire-tree).

```qvr
# Give each leaf its own index, counting from zero in proof order.
export define relabel(proof : T.Tree, next : Int) : T.Tree * Int !{} =
    case proof
        T.Leaf(_) =>
            return (T.Leaf(next), next + 1)
        T.Join(spell, selector, selected) =>
            let head <- relabel(selector, next)
            let argument <- relabel(selected, head[1])
            return (T.Join(spell, head[0], argument[0]), argument[1])
        T.Attract(which, spell, subtree) =>
            let child <- relabel(subtree, next)
            return (T.Attract(which, spell, child[0]), child[1])

# The lexical index used by each occurrence, in proof order.
export define uses(proof : T.Tree, tail : D.List[Int]) : D.List[Int] !{} =
    case proof
        T.Leaf(index) =>
            return D.Cons(index, tail)
        T.Join(_, selector, selected) =>
            let rest <- uses(selected, tail)
            uses(selector, rest)
        T.Attract(_, _, subtree) =>
            uses(subtree, tail)

# One entry per occurrence. The occurrence at `target` is spelled `on` and
# every other occurrence `off`.
export define spelled(lexicon : D.List[T.Entry], used : D.List[Int], position : Int, target : Int, on : String, off : String) : D.Option[D.List[T.Entry]] !{} =
    case used
        D.Nil =>
            return D.Some(D.Nil)
        D.Cons(index, rest) =>
            let found <- D.nth[T.Entry](lexicon, index)
            let more <- spelled(lexicon, rest, position + 1, target, on, off)
            case (found, more)
                (D.Some(T.Item(_, features)), D.Some(entries)) =>
                    if position == target then
                        return D.Some(D.Cons(T.Item(on, features), entries))
                    else
                        return D.Some(D.Cons(T.Item(off, features), entries))
                _ =>
                    return D.None

export record Setting {rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree, used : D.List[Int], size : Int}

#! The address of the daughter `which` of the node at `address`.
export define child(address : D.List[Int], which : Int) : D.List[Int] !{} =
    D.append[Int](address, D.Cons(which, D.Nil))

export define setting(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : Setting !{} =
    let numbered <- relabel(proof, 0)
    let used <- uses(proof, (D.Nil : D.List[Int]))
    return {rules = rules, lexicon = lexicon, start = start, proof = numbered[0], used = used, size = numbered[1]}

export define spell(q : Setting, target : Int, on : String, off : String) : D.Option[String] !{} =
    let entries <- spelled(q.lexicon, q.used, 0, target, on, off)
    case entries
        D.Some(occurrence_lexicon) =>
            T.realize(q.rules, occurrence_lexicon, q.start, q.proof)
        _ =>
            return D.None
```

## Reading positions off indicator spellings

The idea behind `ranks` is that [`merge`](../operations.qvr.md#merge) and
[`move_at`](../operations.qvr.md#move) only concatenate pronunciations. They never
inspect the content of a pronunciation, with one exception discussed below, and
so the string that a proof derives is a function of the pronunciations of its
occurrences that commutes with any relabeling of those pronunciations. That is,
there is a sequence $\pi(0), \ldots, \pi(m-1)$ of distinct occurrences,
determined by the rules and the features alone, such that for every spelling
$\sigma$

$$
\mathrm{realize}(\mathrm{Lex}[\sigma], t) = \sigma(\pi(0)) \cdot \sigma(\pi(1)) \cdots \sigma(\pi(m-1)).
$$

We call $\pi$ the *surface order* of the proof and say that occurrence
$\pi(r)$ has *rank* $r$. To recover $\pi$ without a second implementation of
Merge and Move, we evaluate the proof under
[indicator](https://en.wikipedia.org/wiki/Indicator_function) spellings. Let
$\chi_i$ spell occurrence $i$ as `1` and every other occurrence as `0`, and let
$\chi_\varnothing$ spell every occurrence as `0`. Then

$$
\mathrm{realize}(\mathrm{Lex}[\chi_\varnothing], t) = 0^{m}
\qquad\text{and}\qquad
\mathrm{realize}(\mathrm{Lex}[\chi_i], t) = 0^{r}\,1\,0^{m-1-r} \iff \pi(r) = i.
$$

The first equation gives the number $m$ of pronounced occurrences and the
second gives the rank of occurrence $i$, at the cost of $n + 1$ evaluations of
a proof with $n$ leaves. Because every occurrence receives a nonempty
spelling, a silent head has a rank just as an overt word does.

We note two limits on this construction. First, $m$ can be smaller than
$n$: under the `Shared` extraction policy,
[`inherit_movers`](../locality.qvr.md#extraction-across-a-boundary) discards a chain
of the dependent once it has matched a chain of the governor, and the
occurrences inside a discarded chain are never pronounced. Such an occurrence
has no rank, and `ranks` reports `D.None` for it. Second, the one place where
the chain operations do inspect a pronunciation is the requirement in
[`link`](../operations.qvr.md#merge) that a [hypothesis](../hypotheses.qvr.md) be empty.
A lexicon that states a `Hypothesis` tail directly on an entry is thus rejected
under an indicator spelling. This is the intended behavior insofar as a missing
expression has no occurrence in the string, though it does mean that proofs of
this kind fall outside the module.

```qvr
define zeros(n : Int) : String !{} =
    if n <= 0 then
        return ""
    else
        let rest <- zeros(n - 1)
        return "0" + rest

# The number of pronounced occurrences, read from the all-zero spelling.
define pronounced(text : String, n : Int) : D.Option[Int] !{} =
    if n < 0 then
        return D.None
    else
        let candidate <- zeros(n)
        if text == candidate then
            return D.Some(n)
        else
            pronounced(text, n - 1)

define rank_in(text : String, length : Int, r : Int) : D.Option[Int] !{} =
    if r >= length then
        return D.None
    else
        let before <- zeros(r)
        let after <- zeros(length - 1 - r)
        if text == before + "1" + after then
            return D.Some(r)
        else
            rank_in(text, length, r + 1)

define ranks_from(q : Setting, target : Int, length : Int) : D.Option[D.List[D.Option[Int]]] !{} =
    if target >= q.size then
        return D.Some(D.Nil)
    else
        let text <- spell(q, target, "1", "0")
        let rest <- ranks_from(q, target + 1, length)
        case (text, rest)
            (D.Some(surface_text), D.Some(more)) =>
                let rank <- rank_in(surface_text, length, 0)
                return D.Some(D.Cons(rank, more))
            _ =>
                return D.None

#! The surface rank of each leaf in proof order, counting silent leaves. A leaf
#! has no rank when the derivation discards its chain.
export define ranks(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : D.Option[D.List[D.Option[Int]]] !{} =
    let q <- setting(rules, lexicon, start, proof)
    let uniform <- spell(q, -1, "1", "0")
    case uniform
        D.Some(text) =>
            let length <- pronounced(text, q.size)
            case length
                D.Some(n) =>
                    ranks_from(q, 0, n)
                _ =>
                    return D.None
        _ =>
            return D.None
```

## Locating tips in the input

A rank orders all occurrences, but the shared
[`grammar.derivation`](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar/derivation.qvr.md)
tree distinguishes a token from a boundary between tokens. Following the
convention of the [recognizer](../recognizer/facts.qvr.md#words-and-options), wherein a
nonempty pronunciation corresponds to one input token, let $s_i$ be the
pronunciation of occurrence $i$ in the original lexicon and let

$$
c(i) = \bigl|\{\, j : s_j \neq \epsilon \text{ and } \rho(j) < \rho(i) \,\}\bigr|
$$

count the overt occurrences that precede $i$, where $\rho(i)$ is the rank of
$i$. Then `locate` assigns

$$
\lambda(i) =
\begin{cases}
\mathrm{AtToken}(c(i)) & \text{if } s_i \neq \epsilon \text{ and } i \text{ has a rank,}\\
\mathrm{AtBoundary}(c(i)) & \text{if } s_i = \epsilon \text{ and } i \text{ has a rank,}\\
\mathrm{Unlocated} & \text{otherwise.}
\end{cases}
$$

The result is the tree that [`project`](../derivations.qvr.md#inspecting-a-proof)
returns with every tip located, and so it can be passed directly to
`grammar.derivation.align`. A proof with a discarded chain keeps an
`Unlocated` tip, which `align` reports as a missing location instead of
silently dropping the leaf.

```qvr
define overt(lexicon : D.List[T.Entry], index : Int) : Bool !{} =
    let found <- D.nth[T.Entry](lexicon, index)
    case found
        D.Some(T.Item(text, _)) =>
            return text != ""
        _ =>
            return false

# Count the overt occurrences whose rank is below `bound`.
define tokens_before(lexicon : D.List[T.Entry], used : D.List[Int], order : D.List[D.Option[Int]], bound : Int) : Int !{} =
    case (used, order)
        (D.Cons(index, more_used), D.Cons(D.Some(r), more_order)) =>
            let rest <- tokens_before(lexicon, more_used, more_order, bound)
            let audible <- overt(lexicon, index)
            if audible && r < bound then
                return rest + 1
            else
                return rest
        (D.Cons(_, more_used), D.Cons(D.None, more_order)) =>
            tokens_before(lexicon, more_used, more_order, bound)
        _ =>
            return 0

define place(lexicon : D.List[T.Entry], used : D.List[Int], order : D.List[D.Option[Int]], index : Int, rank : D.Option[Int]) : V.Location !{} =
    case rank
        D.Some(r) =>
            let count <- tokens_before(lexicon, used, order, r)
            let audible <- overt(lexicon, index)
            if audible then
                return V.AtToken(count)
            else
                return V.AtBoundary(count)
        _ =>
            return V.Unlocated

define located(lexicon : D.List[T.Entry], used : D.List[Int], order : D.List[D.Option[Int]], proof : T.Tree, next : Int) : D.Option[V.Tree[T.ProofStep] * Int] !{} =
    case proof
        T.Leaf(index) =>
            let rank <- D.nth[D.Option[Int]](order, next)
            case rank
                D.Some(r) =>
                    let position <- place(lexicon, used, order, index, r)
                    return D.Some((V.Tip(T.LexicalEntry(index), position), next + 1))
                _ =>
                    return D.None
        T.Join(spell, selector, selected) =>
            let head <- located(lexicon, used, order, selector, next)
            case head
                D.Some((first, after_head)) =>
                    let argument <- located(lexicon, used, order, selected, after_head)
                    case argument
                        D.Some((second, after_argument)) =>
                            return D.Some((V.DerivationBranch(T.MergeStep(spell), D.Cons(first, D.Cons(second, D.Nil))), after_argument))
                        _ =>
                            return D.None
                _ =>
                    return D.None
        T.Attract(which, spell, subtree) =>
            let child <- located(lexicon, used, order, subtree, next)
            case child
                D.Some((only, after)) =>
                    return D.Some((V.DerivationBranch(T.MoveStep(which, spell), D.Cons(only, D.Nil)), after))
                _ =>
                    return D.None

#! Project a converging proof and locate each tip in the string that the proof
#! derives.
export define locate(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : D.Option[V.Tree[T.ProofStep]] !{} =
    let order <- ranks(rules, lexicon, start, proof)
    case order
        D.Some(values) =>
            let used <- uses(proof, (D.Nil : D.List[Int]))
            let tree <- located(lexicon, used, values, proof, 0)
            case tree
                D.Some((result, _)) =>
                    return D.Some(result)
                _ =>
                    return D.None
        _ =>
            return D.None
```

## References



---
title: "Where the leaves of a proof are pronounced"
description: "Recovers the position of every leaf of a converging proof in the derived string, including repeated and silent leaves."
---

The [memory measures](../memory.qvr.md) need to know where in the derived string each leaf of a proof is pronounced, and a
[`Tree`](../derivations.qvr.md) does not record it, since a leaf gives only
the index of an entry of the lexicon and the same entry can be used several
times. This module exports `ranks`, which orders the occurrences of entries in
a proof by their position in the derived string, and `locate`, which attaches
each position to the corresponding tip of the projected tree. Each returns
`D.None` for a proof that fails to converge at the start category.

```qvr
import grammar.derivation as V
import mg.chains as M
import mg.derivations as T
import std.data as D
open M
```

## Occurrences of lexical entries

Since one entry can be used several times in a proof, a statement about where
a particular use is pronounced has to refer to the *occurrences* of a proof
$t$: its leaves $l_0, \ldots, l_{n-1}$ in proof order, in which the selector
of each [`Join`](../derivations.qvr.md) precedes the selected expression. We
refer to the lexicon that has one entry per occurrence as the *occurrence
lexicon* of $t$, a label for a construct of this module only. In it, entry
$i$ has the features of the entry whose index $l_i$ gives, and the proof is
relabeled so that $l_i$ is `Leaf(i)`.

The occurrence lexicon makes it possible to choose a pronunciation for each
occurrence separately. Writing $\mathrm{Lex}[\sigma]$ for the occurrence
lexicon in which occurrence $i$ is spelled $\sigma(i)$, the functions below
build $\mathrm{Lex}[\sigma]$ for the two-valued spellings that the rest of the
module uses and pass it to
[`realize`](../derivations.qvr.md#one-grammar-for-the-entire-tree).

The exported declarations of the block have the following contracts, and none
has an effect.

- `relabel(proof, next)` returns the proof with its leaves renumbered from
  `next` in proof order, paired with the first number it did not use.
- `uses(proof, tail)` returns the lexical indices of the occurrences in proof
  order, followed by `tail`.
- `spelled(lexicon, used, position, target, on, off)` returns one entry per
  element of `used`, with the features of the entry at that index. Counting
  the first element as `position`, the element numbered `target` is spelled
  `on` and every other element `off`, so a `target` of $-1$ spells every
  occurrence `off`. The result is `D.None` when an index in `used` lies
  outside the lexicon.
- `child(address, which)` returns the address of daughter `which` of the node
  at `address`.
- `setting(rules, lexicon, start, proof)` returns a `Setting`, whose `proof`
  field is the relabeled proof, whose `used` field is the result of `uses`,
  and whose `size` field is the number $n$ of occurrences.
- `spell(q, target, on, off)` evaluates the relabeled proof under the
  occurrence lexicon that `spelled` builds. It returns the derived string, or
  `D.None` when `spelled` fails or the proof does not converge at `q.start`.

```qvr
# Give each leaf its own index, counting from zero in proof order. The fold
# gives each subproof a function from the first free index to the relabeled
# subproof and the next free index.
export define relabel(proof : T.Tree, next : Int) : T.Tree * Int !{} =
    let numbered <- T.Tree.fold[Int -> T.Tree * Int](leaf, join, attract, proof)
    numbered(next)
where
    define leaf(index : Int) : Int -> T.Tree * Int !{} =
        return free -> (T.Leaf(free), free + 1)
    define join(step : Pronunciation * (Int -> T.Tree * Int) * (Int -> T.Tree * Int)) : Int -> T.Tree * Int !{} =
        let (spell, head, argument) = step
        return free -> joined(spell, head, argument, free)
    define attract(step : Int * Pronunciation * (Int -> T.Tree * Int)) : Int -> T.Tree * Int !{} =
        let (which, spell, below) = step
        return free -> attracted(which, spell, below, free)

define joined(spell : Pronunciation, head : Int -> T.Tree * Int, argument : Int -> T.Tree * Int, free : Int) : T.Tree * Int !{} =
    let selector <- head(free)
    let selected <- argument(selector[1])
    return (T.Join(spell, selector[0], selected[0]), selected[1])

define attracted(which : Int, spell : Pronunciation, below : Int -> T.Tree * Int, free : Int) : T.Tree * Int !{} =
    let subtree <- below(free)
    return (T.Attract(which, spell, subtree[0]), subtree[1])

# The lexical index used by each occurrence, in proof order.
export define uses(proof : T.Tree, tail : D.List[Int]) : D.List[Int] !{} =
    let found <- T.Tree.fold[D.List[Int]](leaf, join, attract, proof)
    D.append[Int](found, tail)
where
    define leaf(index : Int) : D.List[Int] !{} =
        return D.Cons(index, D.Nil)
    define join(step : Pronunciation * D.List[Int] * D.List[Int]) : D.List[Int] !{} =
        let (_, head, argument) = step
        D.append[Int](head, argument)
    define attract(step : Int * Pronunciation * D.List[Int]) : D.List[Int] !{} =
        let (_, _, below) = step
        return below

# One entry per occurrence. The occurrence at `target` is spelled `on` and
# every other occurrence `off`.
export define spelled(lexicon : D.List[T.Entry], used : D.List[Int], position : Int, target : Int, on : String, off : String) : D.Option[D.List[T.Entry]] !{} =
    let count <- D.length[Int](used)
    let positions <- D.range(position, position + count)
    let numbered <- D.zip[Int, Int](positions, used)
    D.List.fold[Int * Int, D.Option[D.List[T.Entry]]](finish, entry, numbered)
where
    define finish(nothing : Unit) : D.Option[D.List[T.Entry]] !{} =
        return D.Some(D.Nil)
    define entry(occurrence : Int * Int, more : D.Option[D.List[T.Entry]]) : D.Option[D.List[T.Entry]] !{} =
        let found <- D.nth[T.Entry](lexicon, occurrence[1])
        case (found, more)
            (D.Some(T.Item(_, features)), D.Some(entries)) =>
                if occurrence[0] == target then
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
[`move_at`](../operations.qvr.md#move) only concatenate pronunciations. They
never inspect the content of a pronunciation, with one exception discussed
below, and so the string that a proof derives is a function of the
pronunciations of its occurrences that commutes with any relabeling of those
pronunciations. That is, there is a sequence $\pi(0), \ldots, \pi(m-1)$ of
distinct occurrences, determined by the rules and the features alone, such
that for every spelling $\sigma$

$$
\mathrm{realize}(\mathrm{Lex}[\sigma], t) = \sigma(\pi(0)) \cdot \sigma(\pi(1)) \cdots \sigma(\pi(m-1)).
$$

We refer to $\pi$ as the *surface order* of the proof and say that occurrence
$\pi(r)$ has *rank* $r$. To recover $\pi$ without a second implementation of
Merge and Move, `ranks` evaluates the proof under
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
spelling, a silent head has a rank just as an overt word does. The existence
of $\pi$ is argued here from the definitions of `merge` and `move_at` and is
not checked by the type checker; the examples compare the ranks that the
function returns with ranks worked out by hand.

There are two limits on this construction. First, $m$ can be smaller than
$n$: under the `Shared` extraction policy,
[`inherit_movers`](../locality.qvr.md#extraction-across-a-boundary) discards a
chain of the dependent once it has matched a chain of the governor, and the
occurrences inside a discarded chain are never pronounced. Such an occurrence
has no rank, and `ranks` reports `D.None` for it. Second, the one place where
the chain operations do inspect a pronunciation is the requirement in
[`link`](../operations.qvr.md#merge) that a [hypothesis](../hypotheses.qvr.md)
be empty. A lexicon that states a `Hypothesis` tail directly on an entry is
thus rejected under an indicator spelling. This is the intended behavior
insofar as a missing expression has no occurrence in the string, though it
does mean that proofs of this kind fall outside the module.

`ranks` is the only exported declaration of the block below. Its result has
two layers of option. The outer one is `D.None` when the proof does not
converge at `start` under the all-zero spelling. Otherwise the result lists,
for each occurrence in proof order, `D.Some(r)` with its zero-based rank $r$,
or `D.None` for an occurrence in a discarded chain.

```qvr
define zeros(n : Int) : String !{} =
    let digits <- D.replicate[String](n, "0")
    D.fold_left[String, String](D.append_string, "", digits)

# The number of pronounced occurrences, read from the all-zero spelling.
define pronounced(text : String, n : Int) : D.Option[Int] !{} =
    let lengths <- D.range(0, n + 1)
    D.find[Int](spells, lengths)
where
    define spells(k : Int) : Bool !{} =
        let candidate <- zeros(k)
        return text == candidate

define rank_in(text : String, length : Int, r : Int) : D.Option[Int] !{} =
    let positions <- D.range(r, length)
    D.find[Int](marked, positions)
where
    define marked(k : Int) : Bool !{} =
        let before <- zeros(k)
        let after <- zeros(length - 1 - k)
        return text == before + "1" + after

define ranks_from(q : Setting, target : Int, length : Int) : D.Option[D.List[D.Option[Int]]] !{} =
    let targets <- D.range(target, q.size)
    D.List.fold[Int, D.Option[D.List[D.Option[Int]]]](finish, ranked, targets)
where
    define finish(nothing : Unit) : D.Option[D.List[D.Option[Int]]] !{} =
        return D.Some(D.Nil)
    define ranked(at : Int, rest : D.Option[D.List[D.Option[Int]]]) : D.Option[D.List[D.Option[Int]]] !{} =
        let text <- spell(q, at, "1", "0")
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
[`grammar.derivation`](../../../../grammar/src/grammar/derivation.qvr.md)
tree distinguishes a token from a boundary between tokens. We follow the
convention of the [recognizer](../recognizer/facts.qvr.md#words-and-options),
wherein a nonempty pronunciation corresponds to one input token. Let $s_i$ be
the pronunciation of occurrence $i$ in the original lexicon, let $\rho(i)$ be
the rank of $i$, and let

$$
c(i) = \bigl|\{\, j : s_j \neq \epsilon \text{ and } \rho(j) < \rho(i) \,\}\bigr|
$$

count the overt occurrences that precede $i$. Then `locate` assigns each
occurrence the location

$$
\lambda(i) =
\begin{cases}
\mathrm{AtToken}(c(i)) & \text{if } s_i \neq \epsilon \text{ and } i \text{ has a rank,}\\
\mathrm{AtBoundary}(c(i)) & \text{if } s_i = \epsilon \text{ and } i \text{ has a rank,}\\
\mathrm{Unlocated} & \text{otherwise.}
\end{cases}
$$

Token indices and boundaries are zero-based, and so a silent occurrence at
boundary $c$ sits immediately before token $c$. For a proof that converges at
`start`, `locate` returns the tree that
[`project`](../derivations.qvr.md#inspecting-a-proof) returns, with each tip
labeled by its index in the caller's lexicon and located by $\lambda$. The
result can thus be passed directly to `grammar.derivation.align`. A proof with
a discarded chain keeps an `Unlocated` tip, and `align` then reports the
address of that tip as a missing location. `locate` returns `D.None` exactly
when `ranks` does.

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
    let paired <- D.zip[Int, D.Option[Int]](used, order)
    D.fold_left[Int * D.Option[Int], Int](tally, 0, paired)
where
    define tally(total : Int, occurrence : Int * D.Option[Int]) : Int !{} =
        case occurrence[1]
            D.Some(r) =>
                let audible <- overt(lexicon, occurrence[0])
                if audible && r < bound then
                    return total + 1
                else
                    return total
            _ =>
                return total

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

# The leaves of `proof` are numbered in proof order, so a leaf's label is its
# position in `used` and `order`.
define located(lexicon : D.List[T.Entry], used : D.List[Int], order : D.List[D.Option[Int]], proof : T.Tree) : D.Option[V.Tree[T.ProofStep]] !{} =
    T.Tree.fold[D.Option[V.Tree[T.ProofStep]]](leaf, join, attract, proof)
where
    define leaf(position : Int) : D.Option[V.Tree[T.ProofStep]] !{} =
        let index <- D.nth[Int](used, position)
        let rank <- D.nth[D.Option[Int]](order, position)
        case (index, rank)
            (D.Some(i), D.Some(r)) =>
                let at <- place(lexicon, used, order, i, r)
                return D.Some(V.Tip(T.LexicalEntry(i), at))
            _ =>
                return D.None
    define join(step : Pronunciation * D.Option[V.Tree[T.ProofStep]] * D.Option[V.Tree[T.ProofStep]]) : D.Option[V.Tree[T.ProofStep]] !{} =
        let (spell, head, argument) = step
        case (head, argument)
            (D.Some(first), D.Some(second)) =>
                return D.Some(V.DerivationBranch(T.MergeStep(spell), D.Cons(first, D.Cons(second, D.Nil))))
            _ =>
                return D.None
    define attract(step : Int * Pronunciation * D.Option[V.Tree[T.ProofStep]]) : D.Option[V.Tree[T.ProofStep]] !{} =
        let (which, spell, below) = step
        case below
            D.Some(only) =>
                return D.Some(V.DerivationBranch(T.MoveStep(which, spell), D.Cons(only, D.Nil)))
            _ =>
                return D.None

#! Project a converging proof and locate each tip in the string that the proof
#! derives.
export define locate(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : D.Option[V.Tree[T.ProofStep]] !{} =
    let order <- ranks(rules, lexicon, start, proof)
    case order
        D.Some(values) =>
            let used <- uses(proof, (D.Nil : D.List[Int]))
            let numbered <- relabel(proof, 0)
            located(lexicon, used, values, numbered[0])
        _ =>
            return D.None
```

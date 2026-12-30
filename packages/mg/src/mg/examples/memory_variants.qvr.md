---
title: "Memory measures for movement variants"
description: "Applies the memory measures to a choice among matching chains, a covert dependency, and a chain discarded under shared extraction."
---

The [memory measures](../memory.qvr.md) should follow a chain correctly when it does not move in the ordinary way. The [topicalization example](memory.qvr.md) checks the measures against published
values for a derivation in which every chain has a unique licensor and is
pronounced where it lands. The three derivations below vary those conditions:
a Move node chooses between two matching chains, a dependency is checked
covertly, and shared extraction discards a chain. A covert dependency has a
size though its object stays in place, and a discarded chain has no location,
so that the annotation returns `D.None`. The expected values in the
tests follow from the definitions of the measures and are illustrative output.

```qvr
import grammar.derivation as V
import mg.chains as M
import mg.derivations as T
import mg.memory as S
import mg.memory.leaves as Leaves
import mg.memory.movement as Movement
import std.data as D
import mg.examples.memory as Topic
open M
open Topic
```

## Choosing among matching chains

Under `Capacity(2)`, two chains can expose the same licensee, and the index on
a Move node chooses between them. Here the subject `S` and the object `O` both
bear `-k`, and the verb checks `k` twice. Taking the more recently stored chain
first yields *O S v*, and taking the other first yields *S O v*. The dependency
that `displacements` reports for each Move node follows that choice: the same
two subtrees are paired with the two Move nodes in opposite ways.

The test below checks the derived string and the dependencies for each of the
two indices. It also checks that the index 2, which exceeds the number of
matching chains, yields no dependencies, since the proof does not converge.

```qvr
define pair_rules() : Rules !{} =
    return {order = Structural, locality = Capacity(2), specifiers = Transparent, heads = false, covert = false, rightward = false}

define pair_lexicon() : D.List[T.Entry] !{} =
    let verb = T.Item("v", Sel(ByStatus, Separate, "d", Sel(ByStatus, Separate, "d", Lic(Overt, "k", Lic(Overt, "k", Cat("s", End))))))
    let obj = T.Item("O", Cat("d", Lce("k", End)))
    let subj = T.Item("S", Cat("d", Lce("k", End)))
    return D.Cons(verb, D.Cons(obj, D.Cons(subj, D.Nil)))

define pair_proof(which : Int) : T.Tree !{} =
    let phrase = T.Join(Pending, T.Join(Pending, T.Leaf(0), T.Leaf(1)), T.Leaf(2))
    return T.Attract(0, Pending, T.Attract(which, Pending, phrase))

define pair_string(which : Int) : D.Option[String] !{} =
    let rules <- pair_rules()
    let entries <- pair_lexicon()
    let proof <- pair_proof(which)
    T.realize(rules, entries, "s", proof)

define pair_arcs(which : Int) : D.Option[D.List[Movement.Displacement]] !{} =
    let rules <- pair_rules()
    let entries <- pair_lexicon()
    let proof <- pair_proof(which)
    Movement.displacements(rules, entries, "s", proof)

# The first argument lands at the lower Move node and the second at the root.
define crossing(subject_first : Bool) : D.Option[D.List[Movement.Displacement]] !{} =
    let obj = D.Cons(0, D.Cons(0, D.Cons(0, D.Cons(1, D.Nil))))
    let subj = D.Cons(0, D.Cons(0, D.Cons(1, D.Nil)))
    let root = (D.Nil : D.List[Int])
    let lower = D.Cons(0, D.Nil)
    if subject_first then
        return D.Some(D.Cons(Movement.Landed(obj, root), D.Cons(Movement.Landed(subj, lower), D.Nil)))
    else
        return D.Some(D.Cons(Movement.Landed(subj, root), D.Cons(Movement.Landed(obj, lower), D.Nil)))

test "the index on a Move node determines which subtree it displaces" =
    expect pair_string(0) == D.Some("OSv")
    expect pair_arcs(0) == crossing(true)
    expect pair_string(1) == D.Some("SOv")
    expect pair_arcs(1) == crossing(false)
    expect pair_arcs(2) == D.None
```

## Covert movement

When a covert licensor checks an object that was pronounced at Merge, the object
does not move in the string, though its chain is still attracted. The
dependency is recorded at the covert Move node, and its size is the difference
between the index of the object and the index of that node.

In the proof `in_situ`, the root is the covert Move node, with index 1, and the
object is conjectured at step 3, so the size is 2. The verb is scanned first
and the object second, which gives the object a tenure of 2 and leaves the
derivation with no nontrivial tenure. The test below checks the ranks, the
dependency, and the six fields of `Memory` in the order $\mathrm{MaxT}$,
$\mathrm{SumT}$, $\mathrm{Box}$, $\mathrm{Movers}$, $\mathrm{MaxS}$,
$\mathrm{SumS}$.

```qvr
define covert_rules() : Rules !{} =
    return {order = Structural, locality = UniqueAtMove, specifiers = Transparent, heads = false, covert = true, rightward = false}

define covert_lexicon() : D.List[T.Entry] !{} =
    let verb = T.Item("v", Sel(ByStatus, Separate, "d", Lic(Covert, "k", Cat("s", End))))
    let obj = T.Item("O", Cat("d", Lce("k", End)))
    return D.Cons(verb, D.Cons(obj, D.Nil))

define in_situ() : T.Tree !{} =
    return T.Attract(0, Pending, T.Join(Fixed, T.Leaf(0), T.Leaf(1)))

define covert_summary() : D.Option[D.List[Int]] !{} =
    let rules <- covert_rules()
    let entries <- covert_lexicon()
    let proof <- in_situ()
    let result <- S.memory(rules, entries, "s", proof)
    case result
        D.Some(m) =>
            return D.Some(D.Cons(m.max_tenure, D.Cons(m.sum_tenure, D.Cons(m.payload, D.Cons(m.movers, D.Cons(m.max_size, D.Cons(m.sum_size, D.Nil)))))))
        _ =>
            return D.None

define covert_arcs() : D.Option[D.List[Movement.Displacement]] !{} =
    let rules <- covert_rules()
    let entries <- covert_lexicon()
    let proof <- in_situ()
    Movement.displacements(rules, entries, "s", proof)

define covert_order() : D.Option[D.List[D.Option[Int]]] !{} =
    let rules <- covert_rules()
    let entries <- covert_lexicon()
    let proof <- in_situ()
    Leaves.ranks(rules, entries, "s", proof)

define expected_covert() : D.Option[D.List[Movement.Displacement]] !{} =
    let obj = D.Cons(0, D.Cons(1, D.Nil))
    let root = (D.Nil : D.List[Int])
    return D.Some(D.Cons(Movement.Landed(obj, root), D.Nil))

test "a covert dependency has a size though the object stays in place" =
    expect covert_order() == ranked(D.Cons(0, D.Cons(1, D.Nil)))
    expect covert_arcs() == expected_covert()
    expect covert_summary() == D.Some(D.Cons(2, D.Cons(0, D.Cons(0, D.Cons(1, D.Cons(2, D.Cons(2, D.Nil)))))))
```

## A discarded chain

Under the `Shared` policy, a specifier can contain a chain that matches a chain
of its governor, in which case one phrase is pronounced for both, as in the
[subset test](conformance_extensions.qvr.md#a-subset-outside-coordination).
The verb `v` selects a wh phrase `w` and then a specifier headed by `n`, which
contains a second `w`. The derived string *w n v* has three words for four
leaves.

The second `w` has no rank, and `locate` leaves its tip `Unlocated`, so that
`grammar.derivation.align` reports the address of the unpronounced leaf. The
order of the top-down parse is undefined for this proof, and `annotate` and
`memory` return `D.None` for it, though the dependency of the pronounced `w`
is still recorded. The test below checks each of these four observations.

```qvr
define shared_rules() : Rules !{} =
    return {order = Directional, locality = Capacity(1), specifiers = Shared, heads = false, covert = false, rightward = false}

define shared_lexicon() : D.List[T.Entry] !{} =
    let verb = T.Item("v", Sel(OnRight, Separate, "d", Sel(OnLeft, Separate, "n", Lic(Overt, "wh", Cat("s", End)))))
    let noun = T.Item("n", Sel(OnRight, Separate, "d", Cat("n", End)))
    let wh = T.Item("w", Cat("d", Lce("wh", End)))
    return D.Cons(verb, D.Cons(noun, D.Cons(wh, D.Nil)))

define shared_proof() : T.Tree !{} =
    let predicate = T.Join(Pending, T.Leaf(0), T.Leaf(2))
    let specifier = T.Join(Pending, T.Leaf(1), T.Leaf(2))
    return T.Attract(0, Pending, T.Join(Pending, predicate, specifier))

define shared_order() : D.Option[D.List[D.Option[Int]]] !{} =
    let rules <- shared_rules()
    let entries <- shared_lexicon()
    let proof <- shared_proof()
    Leaves.ranks(rules, entries, "s", proof)

define shared_alignment() : Bool !{} =
    let rules <- shared_rules()
    let entries <- shared_lexicon()
    let proof <- shared_proof()
    let tree <- Leaves.locate(rules, entries, "s", proof)
    case tree
        D.Some(located) =>
            let result <- V.align[T.ProofStep](located, 3)
            let missing = D.Cons(0, D.Cons(1, D.Cons(1, D.Nil)))
            V.Alignment.eq[T.ProofStep](T.ProofStep.eq, result, V.Invalid(V.MissingLocation(missing)))
        _ =>
            return false

define shared_summary() : Bool !{} =
    let rules <- shared_rules()
    let entries <- shared_lexicon()
    let proof <- shared_proof()
    let visits <- S.annotate(rules, entries, "s", proof)
    let result <- S.memory(rules, entries, "s", proof)
    case (visits, result)
        (D.None, D.None) =>
            return true
        _ =>
            return false

define shared_arcs() : D.Option[D.List[Movement.Displacement]] !{} =
    let rules <- shared_rules()
    let entries <- shared_lexicon()
    let proof <- shared_proof()
    Movement.displacements(rules, entries, "s", proof)

define expected_shared() : D.Option[D.List[Movement.Displacement]] !{} =
    let wh = D.Cons(0, D.Cons(0, D.Cons(1, D.Nil)))
    let root = (D.Nil : D.List[Int])
    return D.Some(D.Cons(Movement.Landed(wh, root), D.Nil))

test "a discarded chain is unlocated and blocks the annotation" =
    expect shared_order() == D.Some(D.Cons(D.Some(2), D.Cons(D.Some(0), D.Cons(D.Some(1), D.Cons(D.None, D.Nil)))))
    expect shared_alignment()
    expect shared_summary()
    expect shared_arcs() == expected_shared()
```

For the hand-written alignment that `locate` computes, and a check that the
two agree on a proof with a repeated entry and a silent head, see
[locating repeated and silent leaves](proof.qvr.md).

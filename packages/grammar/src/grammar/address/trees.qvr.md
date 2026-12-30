---
title: "Selecting and replacing subtrees"
description: "Gives each node of a derivation tree its Gorn address, selects and replaces the subtree at an address, and measures a tree's size, depth, and domain."
---

A generalization stated over the positions of a tree needs a name for each node that does not depend on its label. This module gives each node of a [derivation tree](../derivation.qvr.md) its Gorn address, selects and replaces the subtree at an address, and measures the size, depth and domain of a tree. [`grammar.address`](../address.qvr.md) exports it together with the [relations between addresses](relations.qvr.md).

## Tree domains

Let $\mathbb{N}^{\ast}$ be the set of finite sequences of natural numbers,
with $\varepsilon$ the empty sequence and $uv$ the concatenation of $u$ and
$v$. A *tree domain* is a finite, nonempty set $D \subseteq
\mathbb{N}^{\ast}$ that satisfies two closure conditions.

$$
uv \in D \implies u \in D
\qquad\qquad
ui \in D \text{ and } j < i \implies uj \in D
$$

The first condition says that every node other than the root $\varepsilon$
has a mother, and the second that the daughters of a node are numbered
consecutively from zero. A tree with labels in $A$ is then a function $t : D
\to A$. The address stored in an
[`Occurrence`](../derivation.qvr.md) by [`leaves`](../derivation.qvr.md) and
[`fold`](../derivation.qvr.md) is an element of this domain, represented as a
list of integers.

`label` and `children` give uniform access to the label and the daughters of
a node. A leaf has no daughters, and so `children` returns the empty list for
it.

```qvr
import std.data as D
import grammar.derivation as V

#! Return the label at the root of the tree.
export define label[A : Type](tree : V.Tree[A]) : A !{} =
    case tree
        V.Tip(a, _) =>
            return a
        V.DerivationBranch(a, _) =>
            return a

#! Return the daughters of the root in order. A leaf has none.
export define children[A : Type](tree : V.Tree[A]) : D.List[V.Tree[A]] !{} =
    case tree
        V.Tip(_, _) =>
            return D.Nil
        V.DerivationBranch(_, daughters) =>
            return daughters
```

## Selecting a subtree

The subtree of $t$ at $u \in D$, written $t/u$, has the domain $\lbrace v :
uv \in D \rbrace$ and the labeling $(t/u)(v) = t(uv)$. Selection is thus a
partial operation on arbitrary sequences: it is defined exactly when $u \in
D$. `subtree` computes it by following one daughter index at a time, and it
returns `D.None` as soon as an index is negative, falls beyond the last
daughter, or would descend below a leaf. `label_at` returns the label of the
selected node under the same condition.

```qvr
#! Return the subtree at the address, or `D.None` if the address lies outside
#! the tree's domain.
export define subtree[A : Type](tree : V.Tree[A], address : D.List[Int]) : D.Option[V.Tree[A]] !{} =
    D.fold_left[Int, D.Option[V.Tree[A]]](descend, D.Some(tree), address)
where
    define descend(current : D.Option[V.Tree[A]], i : Int) : D.Option[V.Tree[A]] !{} =
        case current
            D.None =>
                return D.None
            D.Some(node) =>
                let daughters <- children[A](node)
                D.nth[V.Tree[A]](daughters, i)

#! Return the label of the node at the address, if the address is in the domain.
export define label_at[A : Type](tree : V.Tree[A], address : D.List[Int]) : D.Option[A] !{} =
    let found <- subtree[A](tree, address)
    case found
        D.None =>
            return D.None
        D.Some(node) =>
            let a <- label[A](node)
            return D.Some(a)
```

## Replacing a subtree

The dual operation $t[u \mapsto s]$ replaces the subtree at $u$ with $s$ and
leaves every node that $u$ does not dominate in place. Substitution of this
kind is what combines elementary structures in tree-rewriting formalisms, and
it also states a minimal pair: two derivations that differ in exactly one
constituent. The two operations satisfy the following laws for every $u \in
D$.

$$
t[u \mapsto s]/u = s
\qquad\qquad
t[u \mapsto t/u] = t
$$

As with selection, replacement is undefined when $u \notin D$, and `replace`
then returns `D.None`. In particular, it does not extend a tree by replacing
at an address one step beyond its last daughter, since the result of doing so
would depend on a position that the tree does not contain. The replacement
keeps the locations of its own leaves, and the locations of the other leaves
are unchanged.

```qvr
#! Replace the subtree at the address, or return `D.None` if the address lies
#! outside the tree's domain.
export define replace[A : Type](tree : V.Tree[A], address : D.List[Int], replacement : V.Tree[A]) : D.Option[V.Tree[A]] !{} =
    case (address, tree)
        (D.Nil, _) =>
            return D.Some(replacement)
        (D.Cons(i, rest), V.DerivationBranch(a, daughters)) =>
            let updated <- replace_child[A](daughters, i, rest, replacement)
            case updated
                D.None =>
                    return D.None
                D.Some(changed) =>
                    return D.Some(V.DerivationBranch(a, changed))
        _ =>
            return D.None

define replace_child[A : Type](daughters : D.List[V.Tree[A]], index : Int, rest : D.List[Int], replacement : V.Tree[A]) : D.Option[D.List[V.Tree[A]]] !{} =
    let chosen <- D.nth[V.Tree[A]](daughters, index)
    case chosen
        D.None =>
            return D.None
        D.Some(first) =>
            let changed <- replace[A](first, rest, replacement)
            case changed
                D.None =>
                    return D.None
                D.Some(child) =>
                    let before <- D.take[V.Tree[A]](index, daughters)
                    let after <- D.drop[V.Tree[A]](index + 1, daughters)
                    let updated <- D.append[V.Tree[A]](before, D.Cons(child, after))
                    return D.Some(updated)
```

Testing the second law requires a comparison of two trees. Since the type of
labels is a parameter, `equal` takes the equality on labels as an argument.
Two trees are equal just in case they have the same domain, the same label at
each address, and the same location at each leaf.

```qvr
#! Check whether two trees have the same shape, labels, and leaf locations.
export define equal[A : Type](eq : A * A -> Bool !{}, left : V.Tree[A], right : V.Tree[A]) : Bool !{} =
    V.Tree.eq[A](eq, left, right)
```

## Size and depth

The *size* of a tree is the number of its nodes, $|D|$, and its *depth* is
the length of its longest address, $\max_{u \in D} |u|$. Both are instances
of [`fold`](../derivation.qvr.md): a leaf contributes one node at depth zero, and
a branch adds one to the sum, or to the maximum, of the values computed for
its daughters. A branch without daughters has depth zero under this
definition, since its only address is $\varepsilon$.

```qvr
#! Count the nodes of the tree.
export define size[A : Type](tree : V.Tree[A]) : Int !{} =
    V.fold[A, Int](tree, one, count)
where
    define one(occurrence : V.Occurrence[A]) : Int !{} =
        return 1

    define count(a : A, address : D.List[Int], results : D.List[Int]) : Int !{} =
        let below <- D.fold_left[Int, Int](plus, 0, results)
        return below + 1

    define plus(x : Int, y : Int) : Int !{} =
        return x + y

#! Return the length of the longest address in the tree.
export define depth[A : Type](tree : V.Tree[A]) : Int !{} =
    V.fold[A, Int](tree, zero, deepest)
where
    define zero(occurrence : V.Occurrence[A]) : Int !{} =
        return 0

    define deepest(a : A, address : D.List[Int], results : D.List[Int]) : Int !{} =
        case results
            D.Nil =>
                return 0
            _ =>
                let below <- D.fold_left[Int, Int](larger, 0, results)
                return below + 1

    define larger(x : Int, y : Int) : Int !{} =
        if x < y then
            return y
        else
            return x
```

## Enumerating the domain

`domain` lists every address of a tree in
[preorder](https://en.wikipedia.org/wiki/Tree_traversal): a node comes before
its daughters, and the daughters follow in order. The length of the result is
the size of the tree, and each of its elements selects a subtree.

```qvr
#! List the addresses of the tree in preorder.
export define domain[A : Type](tree : V.Tree[A]) : D.List[D.List[Int]] !{} =
    V.fold[A, D.List[D.List[Int]]](tree, single, gather)
where
    define single(occurrence : V.Occurrence[A]) : D.List[D.List[Int]] !{} =
        let V.Occurs(_, _, address) = occurrence
        return D.Cons(address, D.Nil)

    define gather(a : A, address : D.List[Int], results : D.List[D.List[D.List[Int]]]) : D.List[D.List[Int]] !{} =
        let below <- D.concat[D.List[Int]](results)
        return D.Cons(address, below)
```

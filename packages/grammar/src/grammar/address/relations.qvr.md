---
title: "Dominance, precedence, and c-command"
description: "Relates two Gorn addresses by dominance and precedence, and two nodes of a derivation tree by c-command."
---

Binding and scope are stated in terms of structural relations between the nodes of a tree. This module defines dominance and precedence on [Gorn addresses](trees.qvr.md) and c-command on the nodes of a derivation tree. [`grammar.address`](../address.qvr.md) exports it and tests each relation on one small tree.

## Dominance and precedence

Two relations on addresses express most of the structural content of a tree.
An address $u$ *dominates* $v$, written $u \trianglelefteq v$, just in case
$u$ is a prefix of $v$. An address $u$ *precedes* $v$, written $u \prec v$,
just in case the two diverge and $u$ takes the earlier daughter at the point
of divergence.

$$
u \trianglelefteq v \iff \exists w.\ v = uw
\qquad\qquad
u \prec v \iff \exists w, u', v', i < j.\ u = wiu' \text{ and } v = wjv'
$$

Dominance is a [partial order](https://ncatlab.org/nlab/show/partial+order),
with strict part $u \triangleleft v$. The meet of two addresses in this order
is their longest common prefix, which is the address of the lowest node that
dominates both, and `common_ancestor` returns it.

```qvr
import std.data as D
import grammar.derivation as V
import grammar.address.trees as T
open T

#! Return the longest common prefix of the two addresses, i.e. the address of
#! the lowest node that dominates both.
export define common_ancestor(a : D.List[Int], b : D.List[Int]) : D.List[Int] !{} =
    case (a, b)
        (D.Cons(i, aa), D.Cons(j, bb)) if i == j =>
            let rest <- common_ancestor(aa, bb)
            return D.Cons(i, rest)
        _ =>
            return D.Nil
```

Dominance and precedence are mutually exclusive and jointly exhaustive. That
is, for any two addresses $u$ and $v$, exactly one of the following holds.

$$
u = v \qquad u \triangleleft v \qquad v \triangleleft u \qquad u \prec v
\qquad v \prec u
$$

This follows from comparing the two sequences at the first position where
they differ. If there is no such position within the shorter sequence, one is
a prefix of the other, and otherwise the daughter indices at that position
order them. The preorder that `domain` returns is the linear order in which
$u$ comes before $v$ just in case $u \triangleleft v$ or $u \prec v$.

The three relations below are defined on addresses alone, so they take no
tree and do not check that either address lies in a domain.

```qvr
#! Check whether the first address is a prefix of the second. Dominance is
#! reflexive.
export define dominates(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    let n <- D.length[Int](a)
    let start <- D.take[Int](n, b)
    D.List.eq[Int](D.eq_int, start, a)

#! Check whether the first address is a proper prefix of the second.
export define properly_dominates(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    let above <- dominates(a, b)
    let below <- dominates(b, a)
    return above && not below

#! Check whether the two addresses diverge with the first taking the earlier
#! daughter. Neither address then dominates the other.
export define precedes(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    let shared <- common_ancestor(a, b)
    let n <- D.length[Int](shared)
    let x <- D.nth[Int](a, n)
    let y <- D.nth[Int](b, n)
    case (x, y)
        (D.Some(i), D.Some(j)) =>
            return i < j
        _ =>
            return false
```

## C-command

Dominance and precedence do not by themselves determine which noun phrases can
serve as the antecedent of a reflexive. In *Jo saw herself*, the subject
neither dominates nor is dominated by the object, and the same holds of the
possessor in *Jo's sister saw herself*, which cannot be the antecedent. The
relation standardly used to separate the two cases is
[c-command](https://en.wikipedia.org/wiki/C-command), a member of the family
of command relations studied by [Barker and Pullum (1990)](https://doi.org/10.1007/BF00630515).

Let $\beta_t(u)$ be the longest proper prefix of $u$ that has at least two
daughters in $t$, if there is one. Then $u$ c-commands $v$ in $t$ just in case
the following three conditions hold.

$$
u, v \in D
\qquad\qquad
u \not\trianglelefteq v \text{ and } v \not\trianglelefteq u
\qquad\qquad
\beta_t(u) \trianglelefteq v
$$

Unlike dominance and precedence, c-command depends on the tree as well as on
the two addresses, because whether a node branches is a fact about the tree's
domain. Passing over the nonbranching nodes matters for derivations that
contain unary steps: a word that is the sole daughter of its phrase c-commands
whatever that phrase c-commands.

One might instead define the relation on the mother of $u$, which requires no
reference to the tree. While this simpler relation coincides with c-command
on trees in which every branch has at least two daughters, it would make the
result depend on whether a grammar records a unary step, and so we use the
branching-node definition. This choice does not settle which command relation
a particular analysis of binding should use.

`parent` returns the mother of an address, and `branching_ancestor` computes
$\beta_t(u)$ for any address $u$ by ascending from the mother until it reaches a
node with two daughters. `c_commands` returns false whenever either address
lies outside the domain or the first has no branching ancestor, as at the
root.

```qvr
#! Return the address of the mother, or `D.None` at the root.
export define parent(a : D.List[Int]) : D.Option[D.List[Int]] !{} =
    case a
        D.Nil =>
            return D.None
        _ =>
            let n <- D.length[Int](a)
            let mother <- D.take[Int](n - 1, a)
            return D.Some(mother)

#! Return the longest proper prefix of the address whose node has at least two
#! daughters, if there is one.
export define branching_ancestor[A : Type](tree : V.Tree[A], a : D.List[Int]) : D.Option[D.List[Int]] !{} =
    let n <- D.length[Int](a)
    let lengths <- D.range(0, n)
    let prefixes <- D.List.map[Int, D.List[Int]](prefix, lengths)
    let nearest_first <- D.reverse[D.List[Int]](prefixes)
    D.find[D.List[Int]](branches, nearest_first)
where
    define prefix(k : Int) : D.List[Int] !{} =
        D.take[Int](k, a)

    define branches(p : D.List[Int]) : Bool !{} =
        let node <- subtree[A](tree, p)
        case node
            D.None =>
                return false
            D.Some(mother) =>
                let daughters <- children[A](mother)
                case daughters
                    D.Cons(_, D.Cons(_, _)) =>
                        return true
                    _ =>
                        return false

#! Check whether the node at the first address c-commands the node at the
#! second: both are in the domain, neither dominates the other, and the lowest
#! branching node properly dominating the first dominates the second.
export define c_commands[A : Type](tree : V.Tree[A], a : D.List[Int], b : D.List[Int]) : Bool !{} =
    let commander <- subtree[A](tree, a)
    let commanded <- subtree[A](tree, b)
    let over <- dominates(a, b)
    let under <- dominates(b, a)
    let branching <- branching_ancestor[A](tree, a)
    case (commander, commanded, branching)
        (D.Some(_), D.Some(_), D.Some(p)) =>
            let reaches <- dominates(p, b)
            return reaches && not over && not under
        _ =>
            return false
```

## References

- Barker, C., & Pullum, G. K. (1990). A theory of command relations. *Linguistics and Philosophy*, 13(1), 1–34. [doi:10.1007/BF00630515](https://doi.org/10.1007/BF00630515)

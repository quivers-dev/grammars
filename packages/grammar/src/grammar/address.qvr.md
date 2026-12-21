---
title: "Addresses of derivation tree nodes"
description: "Names derivation tree nodes by Gorn address, with subtree selection and replacement, dominance, precedence, and c-command."
---

Generalizations about binding, scope, and agreement are often stated over the
positions of a tree, with labels playing no role. In *Jo saw herself*, for
instance, the reflexive is licensed because of where its antecedent sits
relative to it, and two occurrences of the label `NP` must be kept apart to
say so. Stating such a generalization over a [derivation
tree](derivation.qvr.md) requires (i) a name for each node that is independent
of its label; and (ii) the structural relations that hold between two such
names.

We follow Gorn, ["Explicit definitions and linguistic
dominoes"](https://doi.org/10.3138/9781487592769-008) (1967), in naming a node
by its *address*: the sequence of daughter indices on the path from the root.
This module defines the operations that addresses support on a
[`Tree`](derivation.qvr.md): selection and replacement of the subtree at an
address, the size and depth of a tree, and the relations of dominance,
precedence, and c-command. The operations on trees are defined in [`grammar.address.trees`](address/trees.qvr.md) and the relations in [`grammar.address.relations`](address/relations.qvr.md), and this module exports both. Its tests check each of them on one small tree.

```qvr
import std.data as D
import grammar.derivation as V
export import grammar.address.trees
export import grammar.address.relations
import grammar.address.trees as T
import grammar.address.relations as R
open T
open R
```

## A transitive clause

The tests in this section use one derivation of *Jo saw herself*, in which
each noun phrase is a unary projection of its word. The subject is at address
$0$, the verb phrase at $1$, and the object at $1 \cdot 1$. Each test thus
supports its claim for this tree and the addresses it names.

```qvr
define clause() : V.Tree[String] !{} =
    let subject = V.DerivationBranch("NP", D.Cons(V.Tip("Jo", V.AtToken(0)), D.Nil))
    let object = V.DerivationBranch("NP", D.Cons(V.Tip("herself", V.AtToken(2)), D.Nil))
    let predicate = V.DerivationBranch("VP", D.Cons(V.Tip("saw", V.AtToken(1)), D.Cons(object, D.Nil)))
    return V.DerivationBranch("S", D.Cons(subject, D.Cons(predicate, D.Nil)))

define same_address(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    D.List.eq[Int](D.eq_int, a, b)

define has_label(tree : V.Tree[String], address : D.List[Int], expected : D.Option[String]) : Bool !{} =
    let found <- label_at[String](tree, address)
    D.Option.eq[String](D.eq_string, found, expected)
```

Selection succeeds at the object and fails at each kind of address outside
the domain: a third daughter of the root, a negative index, and a position
below a leaf.

```qvr
define selects() : Bool !{} =
    let t <- clause()
    let top : D.List[Int] = D.Nil
    let object <- has_label(t, D.Cons(1, D.Cons(1, D.Nil)), D.Some("NP"))
    let root <- has_label(t, top, D.Some("S"))
    let beyond <- has_label(t, D.Cons(2, D.Nil), D.None)
    let negative <- has_label(t, D.Cons(-1, D.Nil), D.None)
    let below_leaf <- has_label(t, D.Cons(0, D.Cons(0, D.Cons(0, D.Nil))), D.None)
    return object && root && beyond && negative && below_leaf

test "selection is defined exactly on the tree domain" =
    expect selects()
```

Replacing the object with the pronoun *her* yields a tree with one node fewer,
and the two laws hold at the object's address. Replacement fails at the same
addresses at which selection does.

```qvr
define replaces() : Bool !{} =
    let t <- clause()
    let pronoun = V.Tip("her", V.AtToken(2))
    let object = D.Cons(1, D.Cons(1, D.Nil))
    let changed <- replace[String](t, object, pronoun)
    let original <- subtree[String](t, object)
    case (changed, original)
        (D.Some(minimal), D.Some(reflexive)) =>
            let selected <- subtree[String](minimal, object)
            let restored <- replace[String](minimal, object, reflexive)
            let smaller <- size[String](minimal)
            case (selected, restored)
                (D.Some(s), D.Some(r)) =>
                    let first <- equal[String](D.eq_string, s, pronoun)
                    let second <- equal[String](D.eq_string, r, t)
                    let distinct <- equal[String](D.eq_string, minimal, t)
                    return first && second && not distinct && smaller == 6
                _ =>
                    return false
        _ =>
            return false

define rejects() : Bool !{} =
    let t <- clause()
    let pronoun = V.Tip("her", V.AtToken(2))
    let beyond <- replace[String](t, D.Cons(2, D.Nil), pronoun)
    let negative <- replace[String](t, D.Cons(-1, D.Nil), pronoun)
    let below_leaf <- replace[String](t, D.Cons(0, D.Cons(0, D.Cons(0, D.Nil))), pronoun)
    let a <- D.is_some[V.Tree[String]](beyond)
    let b <- D.is_some[V.Tree[String]](negative)
    let c <- D.is_some[V.Tree[String]](below_leaf)
    return not a && not b && not c

test "replacement and selection satisfy both laws" =
    expect replaces()

test "replacement does not extend a tree" =
    expect rejects()
```

The clause has seven nodes and depth three, and its domain in preorder runs
from the root through the subject to the reflexive.

```qvr
define measures() : Bool !{} =
    let t <- clause()
    let nodes <- size[String](t)
    let deepest <- depth[String](t)
    let leaf <- depth[String](V.Tip("Jo", V.Unlocated))
    let childless : D.List[V.Tree[String]] = D.Nil
    let empty <- depth[String](V.DerivationBranch("S", childless))
    return nodes == 7 && deepest == 3 && leaf == 0 && empty == 0

define enumerates() : Bool !{} =
    let t <- clause()
    let top : D.List[Int] = D.Nil
    let addresses <- domain[String](t)
    let expected = D.Cons(top, D.Cons(D.Cons(0, D.Nil), D.Cons(D.Cons(0, D.Cons(0, D.Nil)), D.Cons(D.Cons(1, D.Nil), D.Cons(D.Cons(1, D.Cons(0, D.Nil)), D.Cons(D.Cons(1, D.Cons(1, D.Nil)), D.Cons(D.Cons(1, D.Cons(1, D.Cons(0, D.Nil))), D.Nil)))))))
    D.List.eq[D.List[Int]](same_address, addresses, expected)

test "size counts nodes and depth is the longest address" =
    expect measures()

test "the domain is listed in preorder" =
    expect enumerates()
```

The next test checks the exclusivity of the five relations exhaustively over
the forty-nine pairs of addresses in this domain, by counting how many of them
hold of each pair.

```qvr
define unit(flag : Bool) : Int !{} =
    if flag then
        return 1
    else
        return 0

define exclusive(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    let same <- same_address(a, b)
    let above <- properly_dominates(a, b)
    let below <- properly_dominates(b, a)
    let before <- precedes(a, b)
    let after <- precedes(b, a)
    let n1 <- unit(same)
    let n2 <- unit(above)
    let n3 <- unit(below)
    let n4 <- unit(before)
    let n5 <- unit(after)
    return n1 + n2 + n3 + n4 + n5 == 1

define exclusive_with(a : D.List[Int], others : D.List[D.List[Int]]) : Bool !{} =
    D.all[D.List[Int]](against, others)
where
    define against(b : D.List[Int]) : Bool !{} =
        exclusive(a, b)

define exclusive_over(todo : D.List[D.List[Int]], all : D.List[D.List[Int]]) : Bool !{} =
    D.all[D.List[Int]](row, todo)
where
    define row(a : D.List[Int]) : Bool !{} =
        exclusive_with(a, all)

define partitions() : Bool !{} =
    let t <- clause()
    let addresses <- domain[String](t)
    exclusive_over(addresses, addresses)

define orders() : Bool !{} =
    let subject = D.Cons(0, D.Nil)
    let verb = D.Cons(1, D.Cons(0, D.Nil))
    let object = D.Cons(1, D.Cons(1, D.Nil))
    let a <- precedes(subject, object)
    let b <- precedes(object, subject)
    let c <- dominates(D.Cons(1, D.Nil), object)
    let d <- dominates(object, D.Cons(1, D.Nil))
    let e <- dominates(object, object)
    let f <- properly_dominates(object, object)
    let g <- precedes(D.Cons(1, D.Nil), object)
    let lowest <- common_ancestor(verb, object)
    let h <- same_address(lowest, D.Cons(1, D.Nil))
    return a && not b && c && not d && e && not f && not g && h

test "exactly one of identity, dominance, and precedence holds of each pair" =
    expect partitions()

test "dominance is the prefix order and precedence follows the first divergence" =
    expect orders()
```

The subject *Jo* c-commands the reflexive from inside its unary noun phrase,
since the lowest branching node above it is the root. The reflexive does not
c-command *Jo*, since the lowest branching node above it is the verb phrase.
Nor does c-command hold between a node and one that it dominates, from the
root, or to or from an address outside the domain.

```qvr
define commands() : Bool !{} =
    let t <- clause()
    let top : D.List[Int] = D.Nil
    let jo = D.Cons(0, D.Cons(0, D.Nil))
    let herself = D.Cons(1, D.Cons(1, D.Cons(0, D.Nil)))
    let a <- c_commands[String](t, jo, herself)
    let b <- c_commands[String](t, herself, jo)
    let c <- c_commands[String](t, herself, D.Cons(1, D.Cons(0, D.Nil)))
    let d <- c_commands[String](t, D.Cons(1, D.Nil), herself)
    let e <- c_commands[String](t, top, herself)
    let f <- c_commands[String](t, jo, D.Cons(2, D.Nil))
    let g <- c_commands[String](t, D.Cons(2, D.Nil), jo)
    let node <- branching_ancestor[String](t, jo)
    let h <- D.Option.eq[D.List[Int]](same_address, node, D.Some(top))
    return a && not b && c && not d && not e && not f && not g && h

test "c-command passes over unary steps and excludes dominance" =
    expect commands()
```

The branching ancestor of an address is its longest proper prefix that is a branching node of the tree, whether or not the address itself is in the domain. In the test below, the address $0 \cdot 0 \cdot 0 \cdot 5$, which lies outside the domain, has the root as its branching ancestor, the object and the reflexive both have the verb phrase at $1$, and the root has none.

```qvr
define ascends() : Bool !{} =
    let t <- clause()
    let top : D.List[Int] = D.Nil
    let outside <- branching_ancestor[String](t, D.Cons(0, D.Cons(0, D.Cons(0, D.Cons(5, D.Nil)))))
    let object <- branching_ancestor[String](t, D.Cons(1, D.Cons(1, D.Nil)))
    let reflexive <- branching_ancestor[String](t, D.Cons(1, D.Cons(1, D.Cons(0, D.Nil))))
    let root <- branching_ancestor[String](t, top)
    let a <- D.Option.eq[D.List[Int]](same_address, outside, D.Some(top))
    let b <- D.Option.eq[D.List[Int]](same_address, object, D.Some(D.Cons(1, D.Nil)))
    let c <- D.Option.eq[D.List[Int]](same_address, reflexive, D.Some(D.Cons(1, D.Nil)))
    let d <- D.is_some[D.List[Int]](root)
    return a && b && c && not d

test "the branching ancestor is the longest branching proper prefix, inside or outside the domain" =
    expect ascends()
```

The last test checks the two laws of replacement at every address of the domain, for the clause and for a tree with a single leaf, and it checks that the domain lists as many addresses as the tree has nodes. Since the first law selects the subtree at each listed address, the test also confirms that every element of the domain selects a subtree.

```qvr
define laws_at(t : V.Tree[String], u : D.List[Int]) : Bool !{} =
    let pronoun = V.Tip("her", V.AtToken(2))
    let original <- subtree[String](t, u)
    let changed <- replace[String](t, u, pronoun)
    case (original, changed)
        (D.Some(s), D.Some(c)) =>
            let restored <- replace[String](t, u, s)
            let selected <- subtree[String](c, u)
            case (restored, selected)
                (D.Some(r), D.Some(x)) =>
                    let first <- equal[String](D.eq_string, x, pronoun)
                    let second <- equal[String](D.eq_string, r, t)
                    return first && second
                _ =>
                    return false
        _ =>
            return false

define laws_everywhere(t : V.Tree[String]) : Bool !{} =
    let addresses <- domain[String](t)
    let listed <- D.length[D.List[Int]](addresses)
    let nodes <- size[String](t)
    let all_hold <- D.all[D.List[Int]](holds, addresses)
    return all_hold && listed == nodes
where
    define holds(u : D.List[Int]) : Bool !{} =
        laws_at(t, u)

test "both laws hold at every address of the domain" =
    expect laws_everywhere(clause())
    expect laws_everywhere(V.Tip("Jo", V.AtToken(0)))
```

The [binding example](examples/command.qvr.md) applies these relations to the
contrast between a subject and a possessor. For the input positions of leaves,
as opposed to their positions in the proof, see
[`align`](derivation.qvr.md), and for constituents whose yields are
discontinuous during deduction, see [the two-interval chart](yield.qvr.md).

## References

- Barker, C., & Pullum, G. K. (1990). A theory of command relations. *Linguistics and Philosophy*, 13(1), 1–34. [doi:10.1007/BF00630515](https://doi.org/10.1007/BF00630515)
- Gorn, S. (1967). Explicit definitions and linguistic dominoes. In J. F. Hart & S. Takasu (Eds.), *Systems and computer science* (pp. 77–115). University of Toronto Press. [doi:10.3138/9781487592769-008](https://doi.org/10.3138/9781487592769-008)

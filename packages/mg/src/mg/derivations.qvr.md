---
title: "Checking a derivation"
description: "Explicit proof trees over a finite lexicon, an interpreter that checks them, and their projection to shared derivation trees."
---

A grammar writer needs to know whether a given analysis of a sentence is licensed by a given lexicon and set of rules. The [chain operations](operations.qvr.md) apply one step of Merge or
Move to expressions that the caller has already built. A complete analysis of
a sentence is a tree of such steps, and comparing analyses, replaying the
output of a parser, or computing a measure over a derivation requires that
tree as a value. This module defines the type `Tree` of explicit proofs over a
finite lexicon, an interpreter `derive` that checks a proof against a `Rules`
record, and a projection `project` to the derivation tree that the grammar
packages share.

An `Entry` pairs a pronunciation with a feature sequence. The syntax
`Derivation` declares the proofs over a list of such entries. Its object
sort `Tree` has one constructor for each kind of step, which the
[next section](#proofs) explains, and its data sorts `Index` and `Spell` hold
an integer index and a choice about pronunciation. The fold derived for
`Tree` is the traversal that both the interpreter and the projection use.

```qvr
import grammar.derivation as V
import grammar.interpretation as I
import mg.chains as M
import mg.operations as O
import std.data as D
open M
open O

export family Entry : Type
    constructor Item : String, Stack -> Entry

#! Leaves index the lexicon, and internal nodes record whatever the rule
#! requires beyond the information recoverable from its daughters. Tree.fold
#! traverses the proof in the order of the constructor's recursive fields.
export syntax Derivation
    sorts
        Tree : object
        Index : data [type=Int]
        Spell : data [type=Pronunciation]
    constructors
        Leaf : Index -> Tree
        Join : Spell, Tree, Tree -> Tree
        Attract : Index, Spell, Tree -> Tree

deriving (Fold) for Derivation.Tree

export family Tree : Type = Derivation.Tree
```

## Proofs

A proof is a term of the grammar

$$
t ::= \mathrm{Leaf}(i) \mid \mathrm{Join}(\pi, t_1, t_2) \mid \mathrm{Attract}(n, \pi, t),
$$

where $i$ is the zero-based index of an entry in the lexicon, $\pi$ is a
pronunciation choice (`Pending` or `Fixed`), and $n$ is the index of the chain
to move among those that match the licensor. A proof thus records exactly what
the rules do not determine. Two lexical entries can share a pronunciation
while differing in their features, as silent heads of different categories
do, and so a leaf identifies an entry by its index, which a word would not
do. In `Join`, the selector is the first subtree whatever its position in the
string. In `Attract`, the index is needed only when
[locality](chains.qvr.md#choosing-the-rules) permits several matching chains,
and is $0$ otherwise.

## One grammar for the entire tree

The interpretation of a proof is defined by recursion on its structure. For a
lexicon $\mathrm{Lex}$ whose entry $i$ is $(s_i, \gamma_i)$,

$$
\begin{aligned}
[\![\mathrm{Leaf}(i)]\!] &= \langle s_i :: \gamma_i \rangle,\\
[\![\mathrm{Join}(\pi, t_1, t_2)]\!] &= \mathrm{merge}_{\pi}([\![t_1]\!], [\![t_2]\!]),\\
[\![\mathrm{Attract}(n, \pi, t)]\!] &= \mathrm{move}_{n, \pi}([\![t]\!]),
\end{aligned}
$$

with every step evaluated under the same `Rules` record and each operation
undefined when its licensing conditions fail. A derivation thus uses the
same order, locality, and extraction conditions at every node. The function
`derive` returns the expression $[\![t]\!]$, which may still have features to
check, or `D.None` when some step is undefined or some leaf has an index
outside the lexicon. The function `realize` returns the string of that
expression just in case it [converges](chains.qvr.md#convergence) at the
designated start category.

Since [`merge`](operations.qvr.md#merge) and [`move_at`](operations.qvr.md#move) are
functions, `derive` is a deterministic bottom-up evaluation, and under
`Capacity(k)` the feature component of the expression it assigns to a subtree
ranges over a finite set: the head's features derive from a suffix of a lexical
feature sequence, and the store holds at most $k$ chains per licensee, each
likewise drawn from a finite set. Ignoring strings, `derive` thus behaves as
a bottom-up tree automaton with finitely many states, which suggests that the
proofs that `realize` accepts for a given lexicon form a
[regular tree language](https://en.wikipedia.org/wiki/Regular_tree_grammar),
though the strings they derive need not form a context-free language. The
package neither proves nor tests this claim, and the argument does not cover
`UniqueAtMove` or `Unrestricted`, under which the store is unbounded.

The generated `Tree.fold` traverses the proof for both `derive` and
[`project`](#inspecting-a-proof). For `derive`, each handler evaluates one step
under the rules and lexicon above. In particular, the Merge handler receives
the selector's result first, even when the rule pronounces the selected
expression first.
The [proof-checking tests](examples/conformance_extensions.qvr.md#proof-checking)
replay a wh question and vary the start category, the features left unchecked,
and the lexical indices.

The definitions of `derive` and `realize` follow.

```qvr
export define derive(rules : Rules, lexicon : D.List[Entry], proof : Tree) : D.Option[Expression] !{} =
    Tree.fold[D.Option[Expression]](read_entry, merge_step, move_step, proof)
where
    define read_entry(index : Int) : D.Option[Expression] !{} =
        let found <- D.nth[Entry](lexicon, index)
        case found
            D.Some(Item(text, features)) =>
                lexical(text, features)
            D.None =>
                return D.None

    define merge_step(step : Pronunciation * D.Option[Expression] * D.Option[Expression]) : D.Option[Expression] !{} =
        let (spell, selector, selected) = step
        merge(rules, spell, selector, selected)

    define move_step(step : Int * Pronunciation * D.Option[Expression]) : D.Option[Expression] !{} =
        let (which, spell, phrase) = step
        move_at(rules, phrase, which, spell)

export define realize(rules : Rules, lexicon : D.List[Entry], start : String, proof : Tree) : D.Option[String] !{} =
    let result <- derive(rules, lexicon, proof)
    complete(start, result)
```

## Interpreting a checked derivation

A semantic analysis of a minimalist derivation may depend on more than the
expression derived, for instance on the order of the premises of Merge or on
which chain Move selects. `interpretation` thus passes both the proof and its
checked expression to the analysis. The [shared interpretation
interface](../../../grammar/src/grammar/interpretation.qvr.md)
leaves the types of meanings and of semantic problems to that analysis. A
proof that `derive` rejects is itself rejected with `InvalidProof` before the
analysis is consulted, and the failure type of the composed interpreter keeps
that problem apart from those that the analysis reports.

The block below defines the problem type and `interpretation`, which composes
the check with the given interpreter by `grammar.interpretation.compose`.
The check requires only that every step be licensed; it does not require the
proof to converge.

```qvr
export family InterpretationProblem : Type deriving (Eq, Show)
    constructor InvalidProof : InterpretationProblem

#! Interpret a native proof and its checked expression with a semantic analysis.
export define interpretation[Problem : Type, Meaning : Type](
    rules : Rules, lexicon : D.List[Entry],
    semantics : I.Interpreter[Tree * Expression, Problem, Meaning],
) : I.Interpreter[Tree, I.Failure[InterpretationProblem, Problem], Meaning] !{} =
    I.compose[Tree, InterpretationProblem, Problem, Tree * Expression, Meaning](check, semantics)
where
    define check(proof : Tree) : D.Result[InterpretationProblem, Tree * Expression] !{} =
        let result <- derive(rules, lexicon, proof)
        case result
            D.Some(expression) =>
                return D.Ok((proof, expression))
            D.None =>
                return D.Err(InvalidProof)
```

## Inspecting a proof

`project` copies the shape of a proof into a
[`grammar.derivation.Tree`](../../../grammar/src/grammar/derivation.qvr.md)
labeled by `ProofStep`. A `MergeStep` retains the pronunciation choice and has
the selector and the selected expression as its children, in that order. A
`MoveStep` retains both the index passed to `move_at` and the pronunciation
choice, and has the original subtree as its only child. A tip labeled
`LexicalEntry(i)` stands for the lexical entry with index $i$.

Two uses of one entry have the same label, and they are distinguished by their
*address*, the list of zero-based child indices on the path from the root,
which `grammar.derivation.leaves` returns with each tip. Every tip of a
projected proof initially has the location `Unlocated`. The projection is
total and does not check the proof, and so it also applies to a tree that
`derive` rejects.

There are two ways to locate the tips. A caller that has an alignment from
another source can pass it to `grammar.derivation.map_locations`, as the
[example on repeated and silent leaves](examples/proof.qvr.md) does by hand.
For a proof that converges, [`mg.memory.leaves.locate`](memory/leaves.qvr.md#locating-tips-in-the-input)
computes the location of every tip from the proof itself, placing each
pronounced occurrence at a token and each silent occurrence at a boundary.

The label type and the projection are defined as follows.

```qvr
export family ProofStep : Type deriving (Eq)
    constructor LexicalEntry : Int -> ProofStep
    constructor MergeStep : Pronunciation -> ProofStep
    constructor MoveStep : Int, Pronunciation -> ProofStep

export define project(proof : Tree) : V.Tree[ProofStep] !{} =
    Tree.fold[V.Tree[ProofStep]](tip, merge_step, move_step, proof)
where
    define tip(index : Int) : V.Tree[ProofStep] !{} =
        return V.Tip(LexicalEntry(index), V.Unlocated)

    define merge_step(step : Pronunciation * V.Tree[ProofStep] * V.Tree[ProofStep]) : V.Tree[ProofStep] !{} =
        let (spell, selector, selected) = step
        return V.DerivationBranch(MergeStep(spell), D.Cons(selector, D.Cons(selected, D.Nil)))

    define move_step(step : Int * Pronunciation * V.Tree[ProofStep]) : V.Tree[ProofStep] !{} =
        let (which, spell, child) = step
        return V.DerivationBranch(MoveStep(which, spell), D.Cons(child, D.Nil))
```

A proof to check can be written directly or returned by
[`recognize`](recognizer.qvr.md). For measures of the memory that a top-down
parser needs to build a proof, see [`mg.memory`](memory.qvr.md).

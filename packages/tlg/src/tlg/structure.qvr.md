---
title: "Structures and calculi"
description: "The syntaxes of calculi, of structured sequents with modes and brackets, and of frames, with the folds that validate a sequent under a calculus."
---

An antecedent must record more once association is a permission that a grammar may withhold. In the associative Lambek calculus the antecedent of a sequent is
a list of formulas, and the comma that separates them is associative by
convention. Without that convention the antecedent must record how its formulas
are grouped: a binary tree with hypotheses $A$ and $B$ is distinct from a single
leaf labeled $A \bullet B$, and both can serve as antecedents in the
nonassociative calculus $\mathbf{NL}$, where a product rule relates what each
entails ([Jäger, 2002, §2.1, Fig. 1](https://aclanthology.org/W02-2221/)).

This module defines the two parameters of every judgment the
[proof checker](proof.qvr.md) makes: (i) a *calculus*, given as the list of
structural and logical permissions added to $\mathbf{NL}$; and (ii) a
*structured sequent*, whose antecedent is a tree with mode-labeled forks and
unary brackets. It then defines the validation that a sequent and a calculus
must pass together before any rule applies.

Patterns, laws, and calculi are terms of the
[syntax](https://quivers.dev/reference/qvr/object-languages/) `Calculi`,
antecedents and sequents are terms of `Structures`, and frames are terms of
`Frames`. The functions that traverse these terms are [derived
folds](https://quivers.dev/reference/qvr/meta-and-deriving/#fold) of the three
syntaxes and of the syntax of categories.

## Structural permissions

Formulas are the [categories](../../../categorial/src/categorial.qvr.md)
of the `categorial` package, which owns the type `C.Category` and its modes. In
a multimodal calculus ([Moortgat, 1996](https://doi.org/10.1007/BF00159344)), each binary mode $m$
has its own product and divisions, each unary mode has its own pair of
modalities, and the plain mode is written without an index. The formulas are
thus generated as follows.

$$
A, B ::= p \mid A \slash_m B \mid B \backslash_m A \mid A \bullet_m B \mid \Diamond_m A \mid \Box_m^{\downarrow} A \mid \mathbf{1} \mid A \wedge B \mid A \vee B.
$$

A calculus is $\mathbf{NL}$, which admits only the plain binary mode, or a
calculus extended by one law, written `With(law, calc)`. The table lists the
laws with the inference each licenses, read from conclusion to premise for the
structural ones.

| Law | Effect |
|---|---|
| `BinaryMode(m)`, `UnaryMode(m)` | declare the connectives of mode $m$ |
| `WithUnit`, `Additives`, `ProductFree` | admit $\mathbf{1}$, admit $\wedge$ and $\vee$, or exclude every product |
| `AllowEmpty` | admit the empty antecedent |
| `Associate(m)`, `Exchange(m)` | rebracket or reorder at forks of mode $m$ |
| `Link(i, j)` | prove a conclusion with a fork of mode $i$ from a premise with that fork in mode $j$ |
| `Postulate(P, Q)` | prove a conclusion matching the pattern $P$ from the premise that instantiates $Q$ |
| `Weaken(d, m)`, `Contract(m)`, `Expand(m)` | discard a sister, duplicate a subtree, or merge two equal sisters |

A `BinaryMode` introduces a family of divisions and a product, while a
`UnaryMode` introduces a pair of adjoints. Specifying association or exchange
for one mode leaves the other modes unaffected, and so a single grammar can
combine a rigid mode for one dependency with a flexible mode for another. A
postulate is stated over patterns, in which `Slot(i)` is a variable ranging over
subtrees, `Fork(m, P, Q)` matches a fork of mode $m$, and `Mark(m, P)` matches a
bracket of mode $m$.

The block below declares the syntax `Calculi`, which extends the syntax
`Categories` of `categorial` with the sorts `Pattern`, `Law`, and `Calculus`.
`laws` is a fold of a calculus that lists its laws, the outermost first, and
`enabled` reports whether a law is among them. Both are pure and total. On
`NL`, `enabled` returns `true` for `BinaryMode(C.Plain)` alone, so the plain
connectives need no declaration.

```qvr
import categorial as C
import std.data as D

#! The patterns of structural postulates, the laws, and the calculi that license
#! them. Each variable of a pattern ranges over an entire subtree, a law indexed by
#! mode applies only to the corresponding family of connectives, and a calculus
#! extends NL by adding each structural or logical permission separately.
export syntax Calculi extends C.Categories
    sorts
        Pattern : object
        Law : object
        Calculus : object
        Variable : data [type=Int]
    constructors
        Slot : Variable -> Pattern
        Fork : Mode, Pattern, Pattern -> Pattern
        Mark : Mode, Pattern -> Pattern
        BinaryMode : Mode -> Law
        UnaryMode : Mode -> Law
        Associate : Mode -> Law
        Exchange : Mode -> Law
        Link : Mode, Mode -> Law
        Postulate : Pattern, Pattern -> Law
        Expand : Mode -> Law
        Contract : Mode -> Law
        Weaken : C.Direction, Mode -> Law
        AllowEmpty : Law
        WithUnit : Law
        ProductFree : Law
        Additives : Law
        NL : Calculus
        With : Law, Calculus -> Calculus

deriving (Fold) for Calculi.Pattern

deriving (Fold) for Calculi.Calculus

export family Pattern : Type = Calculi.Pattern

export family Law : Type = Calculi.Law

export family Calculus : Type = Calculi.Calculus

#! List the laws added to NL, the outermost first.
export define laws(calc : Calculus) : D.List[Law] !{} =
    Calculi.Calculus.fold[D.List[Law]](none, added, calc)
where
    define none(nothing : Unit) : D.List[Law] !{} =
        return D.Nil
    define added(law : Law, rest : D.List[Law]) : D.List[Law] !{} =
        return D.Cons(law, rest)

export define enabled(calc : Calculus, law : Law) : Bool !{} =
    let added <- laws(calc)
    D.member[Law](Calculi.Law.eq, law, D.Cons(BinaryMode(C.Plain), added))
```

## Presets

Adding association to $\mathbf{NL}$ gives $\mathbf{L}$, in which the bracketing
of an antecedent may vary while its leaf order remains fixed. To permit movement
of an argument without giving up that order in general, enclose the argument in
a unary bracket of mode $k$ and add the two postulates of `marked_exchange`,

$$
\langle \Gamma \rangle^k \circ_m \Delta \ \longleftrightarrow\ \Delta \circ_m \langle \Gamma \rangle^k,
$$

or add only one of them to permit movement in one direction. The [one-way
movement example](examples/conformance.qvr.md#a-local-postulate) illustrates the
difference. A lexical item can thus be made mobile by assigning it a category of
the form $\Diamond_k \Box_k^{\downarrow} A$: the left rule for $\Diamond_k$
introduces the bracket, the postulate moves the bracketed constituent, and the
left rule for $\Box_k^{\downarrow}$ removes the bracket at the landing site.

The three presets follow. `associative` returns $\mathbf{L}$.
`marked_exchange(m, k, calc)` adds both directions of the postulate to `calc`
and declares neither mode, so the caller adds `BinaryMode(m)` and
`UnaryMode(k)` where they are not already present. `admits_empty` holds of a
calculus with either `AllowEmpty` or `WithUnit`.

```qvr
#! L allows reassociation of a nonempty antecedent.
export define associative() : Calculus !{} =
    return With(Associate(C.Plain), NL)

#! Either sister may exchange places with the other if it bears the designated
#! bracket. The two directions share the same mode declarations.
export define marked_exchange(m : C.Mode, k : C.Mode, calc : Calculus) : Calculus !{} =
    let left = Fork(m, Mark(k, Slot(0)), Slot(1))
    let right = Fork(m, Slot(1), Mark(k, Slot(0)))
    return With(Postulate(left, right), With(Postulate(right, left), calc))

#! Adding the multiplicative unit also licenses the empty antecedent axiom.
export define admits_empty(calc : Calculus) : Bool !{} =
    let allow <- enabled(calc, AllowEmpty)
    let with_unit <- enabled(calc, WithUnit)
    return allow || with_unit
```

## Antecedents

Antecedents are generated by the grammar in (1), where $\epsilon$ is the empty
structure, $\circ_m$ a fork of mode $m$, and $\langle\ \rangle^m$ a bracket.

$$
\Gamma, \Delta ::= \epsilon \mid A \mid (\Gamma \circ_m \Delta) \mid \langle \Gamma \rangle^m
\tag{1}
$$

A sequent $\Gamma \vdash A$ is `Entails(x, a)`. The *width* of an antecedent is
its number of hypotheses, counted irrespective of forks and brackets.
`hypotheses` is a fold of a structure that lists them from left to right, and
`width` is the length of that list.

Antecedents and sequents are terms of the syntax `Structures`, whose two
equations state that the empty structure is an identity for the plain fork,
$\epsilon \circ \Gamma = \Gamma = \Gamma \circ \epsilon$, and for no other
mode. `combine` is the normalizing builder of a fork. Its result equals
`Combine(m, x, y)` up to the two equations, and it is in normal form when both
arguments are. `comma` is `combine` at the plain mode.

The constructor `Combine` itself retains an empty daughter until
validation has established that the calculus admits it, and normalization
preserves any bracket around an empty structure, since $\langle \epsilon
\rangle^m$ remains a constituent.

`sequence` builds a right-branching tree from a list of hypotheses and returns
`Empty` for the empty list. A different bracketing can affect derivability in
$\mathbf{NL}$, though it has no effect in a calculus with plain association.
The block below declares `Structures` and defines `hypotheses`, `width`,
`combine`, `comma`, and `sequence`, all of them pure and total.

```qvr
#! Antecedents and sequents. The empty antecedent is an identity for the plain
#! fork only, and a bracket enclosing it remains a constituent.
export syntax Structures extends C.Categories
    sorts
        Structure : object
        Sequent : object
    constructors
        Empty : Structure
        Hyp : Category -> Structure
        Combine : Mode, Structure, Structure -> Structure
        Bracket : Mode, Structure -> Structure
        Entails : Structure, Category -> Sequent
    equations [strategy=nodewise]
        left_identity : Combine(Plain, Empty, X) ~> X
        right_identity : Combine(Plain, X, Empty) ~> X

deriving (Fold) for Structures.Structure

export family Structure : Type = Structures.Structure

export family Sequent : Type = Structures.Sequent

#! List the hypotheses from left to right, irrespective of the forks and brackets
#! enclosing them.
export define hypotheses(x : Structure) : D.List[C.Category] !{} =
    Structures.Structure.fold[D.List[C.Category]](none, one, both, inside, x)
where
    define none(nothing : Unit) : D.List[C.Category] !{} =
        return D.Nil
    define one(a : C.Category) : D.List[C.Category] !{} =
        return D.Cons(a, D.Nil)
    define both(m : C.Mode, left : D.List[C.Category], right : D.List[C.Category]) : D.List[C.Category] !{} =
        D.append[C.Category](left, right)
    define inside(m : C.Mode, inner : D.List[C.Category]) : D.List[C.Category] !{} =
        return inner

#! Count each hypothesis once.
export define width(x : Structure) : Int !{} =
    let found <- hypotheses(x)
    D.length[C.Category](found)

#! The result equals `Combine(m, x, y)` up to the identity equations, and it is
#! in normal form when both arguments are.
export define combine(m : C.Mode, x : Structure, y : Structure) : Structure !{} =
    Structures.Structure.build.Combine(m, x, y)

export define comma(x : Structure, y : Structure) : Structure !{} =
    combine(C.Plain, x, y)

#! Right-branch the formulas in their original order.
export define sequence(xs : D.List[C.Category]) : Structure !{} =
    D.List.fold[C.Category, Structure](none, followed, xs)
where
    define none(nothing : Unit) : Structure !{} =
        return Empty
    define followed(a : C.Category, rest : Structure) : Structure !{} =
        comma(Hyp(a), rest)
```

## The distinguished occurrence

A proof can use two occurrences of the same formula differently. The rules thus
refer to the occurrence affected by an inference through a *frame*
$\Delta[\ ]$, a tree with one hole, represented as the path from the selected
subtree to the root together with the sibling at each fork. Frames are terms
of the syntax `Frames`, which extends `Structures`. Filling the hole of
$\Delta[\ ]$ with $\Gamma$ gives $\Delta[\Gamma]$, computed by `plug`, a fold
of the frame. Since
`plug` rebuilds each fork with `combine`, filling a hole with `Empty` beside a
plain sister returns the sister alone. The same frame locates the lexical terms
affected by the inference in the
[semantic interpretation](semantics.qvr.md#from-a-frame-to-a-position). The
block below declares `Frames` and defines `plug`, which is pure and total.

```qvr
#! A frame is the path from the hole to the root, with the sibling at each fork.
export syntax Frames extends Structures
    sorts
        Frame : object
    constructors
        Here : Frame
        First : Mode, Structure, Frame -> Frame
        Second : Mode, Structure, Frame -> Frame
        Inside : Mode, Frame -> Frame
    equations [strategy=nodewise]
        first_identity : First(Plain, Empty, F) ~> F
        second_identity : Second(Plain, Empty, F) ~> F

deriving (Fold) for Frames.Frame

export family Frame : Type = Frames.Frame

#! Filling the hole restores each sibling in its original position and preserves
#! the brackets enclosing the selected subtree.
#! The result is in normal form when the frame and the structure are.
export define plug(frame : Frame, x : Structure) : Structure !{} =
    let fill <- Frames.Frame.fold[Structure -> Structure !{}](here, first, second, inside, frame)
    fill(x)
where
    define here(nothing : Unit) : Structure -> Structure !{} =
        return y -> y
    define first(m : C.Mode, right : Structure, outer : Structure -> Structure !{}) : Structure -> Structure !{} =
        return y -> beside(m, y, right, outer)
    define second(m : C.Mode, left : Structure, outer : Structure -> Structure !{}) : Structure -> Structure !{} =
        return y -> beside(m, left, y, outer)
    define inside(m : C.Mode, outer : Structure -> Structure !{}) : Structure -> Structure !{} =
        return y -> outer(Bracket(m, y))
    define beside(m : C.Mode, left : Structure, right : Structure, outer : Structure -> Structure !{}) : Structure !{} =
        let joined <- combine(m, left, right)
        outer(joined)
```

An empty sister at a plain fork adds nothing to the structure around the hole,
and the two equations of `Frames` remove it. The test below normalizes two
frames with such a sister, one whose sister itself contains an empty daughter
of a plain fork, and one with an empty sister in another mode, which
normalization keeps.

The first two properties check the two statements about `combine` under
[Antecedents](#antecedents) on generated structures. The third checks that
normalizing a frame before filling it changes the result only up to the
identity equations.

```qvr
test "an empty sister leaves a frame at a plain fork only" =
    let a = Hyp(C.Atom("a"))
    let m = C.Restricted("m")
    let target = Second(C.Plain, a, Here)
    expect Frames.Frame.normalize(First(C.Plain, Empty, target)) == target
    expect Frames.Frame.normalize(Second(C.Plain, a, Second(C.Plain, Empty, Here))) == target
    expect Frames.Frame.normalize(Second(C.Plain, Combine(C.Plain, Empty, a), Here)) == target
    expect Frames.Frame.normalize(First(m, Empty, Here)) == First(m, Empty, Here)

property "a combination equals the fork up to the identity equations" [cases=200, size=4, seed=5] forall (m : C.Mode, x : Structure, y : Structure) =
    expect Structures.Structure.equal_modulo(combine(m, x, y), Combine(m, x, y))

property "normal arguments give a normal combination" [cases=200, size=4, seed=7] forall (m : C.Mode, x : Structure, y : Structure) =
    let left = Structures.Structure.normalize(x)
    let right = Structures.Structure.normalize(y)
    expect combine(m, left, right) == Structures.Structure.normalize(Combine(m, x, y))

property "filling a frame commutes with normalizing it" [cases=200, size=4, seed=3] forall (frame : Frame, x : Structure) =
    expect Structures.Structure.equal_modulo(plug(Frames.Frame.normalize(frame), x), plug(frame, x))
```

## Checking a sequent

A sequent is well formed under a calculus if (i) each connective in it belongs
to a declared mode or an admitted group; (ii) each fork and bracket of the
antecedent bears a declared mode; (iii) the antecedent is empty only if the
calculus admits that; and (iv) each formula has a canonical form, which
requires its feature bundles to be consistent.

An underspecified noun may [unify](../../../categorial/src/categorial/unification.qvr.md)
with a singular noun, though the two categories remain distinct after
normalization. The identity axiom requires equality of the normalized
categories, both of which must belong to the signature. Thus a sequent with an
ill-formed formula on both sides is still invalid. See the
[identity and agreement examples](examples/conformance.qvr.md#features-and-identity).

The private functions below implement conditions (i) through (iv).
`well_formed` is a fold of a formula that checks (i). `formula` returns the
canonical form of a well-formed formula and `D.None` otherwise, and
`antecedent` is a fold of a structure that does the same for it, normalizing
plain forks with `combine` on the way.

```qvr
# Membership in the signature is decided before identity is tested, since even a
# repeated formula may contain a forbidden connective.
define well_formed(calc : Calculus, a : C.Category) : Bool !{} =
    C.Categories.Category.fold[Bool](atom, featured, division, division, product, unary, unary, one, additive, additive, a)
where
    define atom(name : String) : Bool !{} =
        return true
    define featured(name : String, features : C.Bundle) : Bool !{} =
        return true
    define division(m : C.Mode, result : Bool, argument : Bool) : Bool !{} =
        let declared <- enabled(calc, BinaryMode(m))
        return declared && result && argument
    define product(m : C.Mode, left : Bool, right : Bool) : Bool !{} =
        let declared <- enabled(calc, BinaryMode(m))
        let forbidden <- enabled(calc, ProductFree)
        return declared && not forbidden && left && right
    define unary(m : C.Mode, inner : Bool) : Bool !{} =
        let declared <- enabled(calc, UnaryMode(m))
        return declared && inner
    define one(nothing : Unit) : Bool !{} =
        enabled(calc, WithUnit)
    define additive(left : Bool, right : Bool) : Bool !{} =
        let admitted <- enabled(calc, Additives)
        return admitted && left && right

define formula(calc : Calculus, a : C.Category) : D.Option[C.Category] !{} =
    let ok <- well_formed(calc, a)
    if ok then
        let c <- C.canonical(a)
        return c
    else
        return D.None

define antecedent(calc : Calculus, x : Structure) : D.Option[Structure] !{} =
    Structures.Structure.fold[D.Option[Structure]](empty, hypothesis, fork, bracket, x)
where
    define empty(nothing : Unit) : D.Option[Structure] !{} =
        let admitted <- admits_empty(calc)
        if admitted then
            return D.Some(Empty)
        else
            return D.None
    define hypothesis(a : C.Category) : D.Option[Structure] !{} =
        let checked <- formula(calc, a)
        case checked
            D.Some(b) =>
                return D.Some(Hyp(b))
            D.None =>
                return D.None
    define fork(m : C.Mode, left : D.Option[Structure], right : D.Option[Structure]) : D.Option[Structure] !{} =
        let declared <- enabled(calc, BinaryMode(m))
        case (left, right)
            (D.Some(y), D.Some(z)) if declared =>
                let joined <- combine(m, y, z)
                return D.Some(joined)
            _ =>
                return D.None
    define bracket(m : C.Mode, inner : D.Option[Structure]) : D.Option[Structure] !{} =
        let declared <- enabled(calc, UnaryMode(m))
        case inner
            D.Some(y) if declared =>
                return D.Some(Bracket(m, y))
            _ =>
                return D.None
```

## Checking a structural postulate

A law `Postulate(P, Q)` licenses the backward step from a conclusion that
matches $P$ to the premise that instantiates $Q$. It is valid if (i) the two
patterns contain the same variables, each occurring once per pattern; (ii) every
mode in either pattern is declared; and (iii) $|P| \geq |Q|$, where $|\cdot|$
counts the forks and marks of a pattern. Condition (i) makes the postulate
linear: it can permute subtrees and move or remove brackets, but it can neither
copy nor delete a hypothesis. Condition (iii) ensures that a backward step never
enlarges the structure, which keeps this part of the search space finite.

Condition (iii) excludes postulates that introduce a bracket when read from
conclusion to premise, some of which are of linguistic interest. Admitting them
would let search generate unboundedly deep structures, and the
[contraction budget](proof.qvr.md#contraction) shows what bounding such a rule
costs in completeness. The restriction applies to search and checking alike, so
a certificate cannot use a postulate that validation rejects.

Weakening, contraction, and expansion have separate rules, each of which a
grammar can license independently of these linear postulates. A `Link` or a
`Contract` must likewise name declared binary modes. See
[instantiation](postulate.qvr.md) for the correspondence between variables and
lexical occurrences.

The private function `profile` folds a pattern into the three quantities that
these conditions compare: whether every mode of the pattern is declared, its
number of forks and marks, and the list of its variables. The exported
function `canonical` combines these checks. It returns the
normalized sequent when every postulate, link, and contraction of the calculus
is valid and both sides of the sequent are well formed, and `D.None` otherwise,
without saying which condition failed.

```qvr
# Read backwards, a postulate can permute resources or remove brackets. Linearity
# and the bound on structural nodes keep this part of the search finite.
define profile(calc : Calculus, p : Pattern) : Bool * Int * D.List[Int] !{} =
    Calculi.Pattern.fold[Bool * Int * D.List[Int]](slot, fork, mark, p)
where
    define slot(i : Int) : Bool * Int * D.List[Int] !{} =
        return (true, 0, D.Cons(i, D.Nil))
    define fork(m : C.Mode, left : Bool * Int * D.List[Int], right : Bool * Int * D.List[Int]) : Bool * Int * D.List[Int] !{} =
        let declared <- enabled(calc, BinaryMode(m))
        let (a, i, xs) = left
        let (b, j, ys) = right
        let variables <- D.append[Int](xs, ys)
        return (a && b && declared, i + j + 1, variables)
    define mark(m : C.Mode, inner : Bool * Int * D.List[Int]) : Bool * Int * D.List[Int] !{} =
        let declared <- enabled(calc, UnaryMode(m))
        let (a, i, xs) = inner
        return (a && declared, i + 1, xs)

define linear(calc : Calculus, conclusion : Pattern, premise : Pattern) : Bool !{} =
    let (a, i, xs) <- profile(calc, conclusion)
    let (b, j, ys) <- profile(calc, premise)
    let l <- D.sort[Int](D.ord_int, xs)
    let r <- D.sort[Int](D.ord_int, ys)
    let unique <- D.set_from_list[Int](D.ord_int, xs)
    let variables <- D.set_size[Int](unique)
    let occurrences <- D.length[Int](xs)
    let same <- D.List.eq[Int](D.eq_int, l, r)
    return a && b && i >= j && same && variables == occurrences

# A mode introduced by the premise must belong to the declared signature.
define declared_modes(calc : Calculus) : Bool !{} =
    let added <- laws(calc)
    D.all[Law](declared, added)
where
    define declared(law : Law) : Bool !{} =
        case law
            Postulate(p, q) =>
                linear(calc, p, q)
            Link(i, j) =>
                let a <- enabled(calc, BinaryMode(i))
                let b <- enabled(calc, BinaryMode(j))
                return a && b
            Contract(i) =>
                enabled(calc, BinaryMode(i))
            _ =>
                return true

#! Normalize notational variants within the signature, preserving the feature
#! distinctions that determine whether identity applies.
export define canonical(calc : Calculus, s : Sequent) : D.Option[Sequent] !{} =
    let Entails(x, a) = s
    let declared <- declared_modes(calc)
    let left <- antecedent(calc, x)
    let right <- formula(calc, a)
    case (left, right)
        (D.Some(y), D.Some(b)) if declared =>
            return D.Some(Entails(y, b))
        _ =>
            return D.None
```

## An empty proof obligation

Both `AllowEmpty` and `WithUnit` admit a sequent with an empty root, though
only `WithUnit` also licenses the formula $\mathbf{1}$. The example checks
three cases: $\mathbf{NL}$ rejects the sequent $\epsilon \vdash a/a$, adding
`AllowEmpty` accepts it unchanged, and `AllowEmpty` alone still rejects a goal
of $\mathbf{1}$.

```qvr example
let a = C.Atom("a")
let s = Entails(Empty, C.Forward(C.Plain, a, a))
expect canonical(calc=NL, s=s) == D.None
expect canonical(calc=With(AllowEmpty, NL), s=s) == D.Some(s)
expect canonical(calc=With(AllowEmpty, NL), s=Entails(Empty, C.One)) == D.None
```

The [cut-free rules](rules.qvr.md) are stated over the structures and frames
defined here, and [`tlg.count`](count.qvr.md) classifies the laws by whether
they preserve the multiset of hypotheses.

## References

- Jäger, G. (2002). Residuation, structural rules and context freeness. In *Proceedings of the Sixth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+6)* (pp. 151–158). Association for Computational Linguistics. [aclanthology.org/W02-2221](https://aclanthology.org/W02-2221/)
- Moortgat, M. (1996). Multimodal linguistic inference. *Journal of Logic, Language and Information*, 5(3–4), 349–385. [doi:10.1007/BF00159344](https://doi.org/10.1007/BF00159344)

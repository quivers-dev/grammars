---
title: "Inspecting a proof and its premises"
description: "Reads premise order, hypothetical arguments, rejected inferences, and word alignment off the tree that inspecting a certificate returns."
---

A grammar writer often needs to see which inference stands at which sequent of a proof and where a rejected proof first goes wrong. A goal can follow from an antecedent by several proofs,
each of which specifies how its premises establish the goal. When two such
proofs assign different meanings, or when a hand-written proof fails, the
Boolean answer from [`check`](../proof.qvr.md#certificates) does not say why. To
see the inferences that a particular proof uses, pass its certificate to
[`inspect`](../proof.qvr.md#inspecting-a-proof), which checks the certificate
and returns a tree whose labels preserve the sequents and rules, or else the
position and reason of the first rejected inference.

The sections below examine five properties of the result in turn: the order of
premises, the treatment of a hypothetical argument, the path reported for a
rejected inference, the canonical form of the sequents, and the alignment of
equal hypotheses with word positions.

## The order of premises

A proof that applies $A/B$ to $B$ proves the argument $B$ and then proves that
$A$ satisfies the continuation, as follows.

$$
\frac{B \vdash B \qquad A \vdash A}{A/B \circ B \vdash A}\ {/}L
$$

These proofs occupy children 0 and 1 of the left division inference,
respectively. Their order in the tree is determined by their roles in the
proof, while their lexical positions require an alignment with the input. The
helper `has_issue` requires `inspect` to return a given diagnostic and `check`
to reject the same certificate, and `division_view` requires the tree of a
two-premise proof to have the expected label at the root and at each leaf.

```qvr
import std.data as D
import categorial as C
import grammar.derivation as V
import tlg.structure as T
import tlg.rules as R
import tlg.proof as P
open T

define has_issue(calc : Calculus, root : Sequent, proof : P.Proof, expected : P.Issue) : Bool !{} =
    let result <- P.inspect(calc, root, proof)
    let valid <- P.check(calc, root, proof)
    case result
        D.Err(issue) =>
            let same <- P.Issue.eq(issue, expected)
            return same && not valid
        D.Ok(_) =>
            return false

define division_view(root : Sequent, arg : Sequent, body : Sequent, rule : R.Step) : Bool !{} =
    let proof = P.Split(rule, P.Close, P.Close)
    let result <- P.inspect(NL, root, proof)
    let valid <- P.check(NL, root, proof)
    case result
        D.Ok(V.DerivationBranch(label, D.Cons(V.Tip(first, V.Unlocated), D.Cons(V.Tip(second, V.Unlocated), D.Nil)))) =>
            let root_ok <- P.ProofNode.eq(label, P.Justified(root, rule))
            let arg_ok <- P.ProofNode.eq(first, P.Justified(arg, R.Identity))
            let body_ok <- P.ProofNode.eq(second, P.Justified(body, R.Identity))
            return valid && root_ok && arg_ok && body_ok
        _ =>
            return false

test "inspection keeps the exact left division rule and the premise order" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let arg = Entails(Hyp(b), b)
    let body = Entails(Hyp(a), a)
    let step = R.Premises(R.DivisionL(C.Right, Here), arg, body)
    let root = Entails(Combine(C.Plain, Hyp(C.Forward(C.Plain, a, b)), Hyp(b)), a)
    expect division_view(root, arg, body, step)
```

## Introducing a hypothetical argument

A proof of $(A \bullet B)/B$ from $A$ introduces $B$ as a hypothesis and proves
the product from $A$ and $B$, as follows.

$$
\frac{\dfrac{A \vdash A \qquad B \vdash B}{A \circ B \vdash A \bullet B}\ {\bullet}R}{A \vdash (A \bullet B)/B}\ {/}R
$$

The division rule has one child, which in turn has a child for each factor.
The identity for the hypothetical $B$ belongs to the proof even though the
lexical antecedent contains just $A$, and so a leaf of the tree cannot in
general be equated with a word.

```qvr
define unary_view(root : Sequent, premise : Sequent, rule : R.Step, product_rule : R.Step) : Bool !{} =
    let certificate = P.Apply(rule, P.Split(product_rule, P.Close, P.Close))
    let result <- P.inspect(NL, root, certificate)
    let valid <- P.check(NL, root, certificate)
    case result
        D.Ok(V.DerivationBranch(label, D.Cons(V.DerivationBranch(child, D.Cons(_, D.Cons(V.Tip(_, V.Unlocated), D.Nil))), D.Nil))) =>
            let root_ok <- P.ProofNode.eq(label, P.Justified(root, rule))
            let child_ok <- P.ProofNode.eq(child, P.Justified(premise, product_rule))
            return valid && root_ok && child_ok
        _ =>
            return false

test "a hypothetical argument remains unlocated under division introduction" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let pair = C.Tensor(C.Plain, a, b)
    let root = Entails(Hyp(a), C.Forward(C.Plain, pair, b))
    let premise = Entails(Combine(C.Plain, Hyp(a), Hyp(b)), pair)
    let rule = R.Premise(R.DivisionR(C.Right), premise)
    let product_rule = R.Premises(R.ProductR, Entails(Hyp(a), a), Entails(Hyp(b), b))
    expect unary_view(root, premise, rule, product_rule)
```

## Rejected inferences

The product $A \bullet (B \bullet C)$ has a premise proving $A$ and a second
premise proving $B \bullet C$. If the latter contains a malformed certificate
for $B$, the reported path is $[1, 0]$: child 1 of the root, then child 0 of
that node. The second expectation tests the order in which errors are reported
by making the $A$ premise fail as well. Its path $[0]$ precedes $[1, 0]$ in the
parent-first, left-to-right traversal, and so it is the one reported.

The second test holds the sequent fixed and varies the kind of error. Closing a
product sequent directly yields `CannotClose`, and passing the premises of
the product rule in the wrong order yields `UnlicensedStep`, since the reversed
instance is not among those available at the root.

```qvr
test "inspection locates the first invalid premise in the certificate" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let c = C.Atom("c")
    let x = Entails(Hyp(a), a)
    let y = Entails(Hyp(b), b)
    let z = Entails(Hyp(c), c)
    let pair = Entails(Combine(C.Plain, Hyp(b), Hyp(c)), C.Tensor(C.Plain, b, c))
    let root = Entails(Combine(C.Plain, Hyp(a), Combine(C.Plain, Hyp(b), Hyp(c))), C.Tensor(C.Plain, a, C.Tensor(C.Plain, b, c)))
    let step = R.Premises(R.ProductR, x, pair)
    let nested = R.Premises(R.ProductR, y, z)
    let invalid = P.Apply(R.Identity, P.Close)
    let rest = P.Split(nested, invalid, P.Close)
    let proof = P.Split(step, P.Close, rest)
    expect has_issue(NL, root, proof, P.At(D.Cons(1, D.Cons(0, D.Nil)), y, P.WrongArity(R.Identity, 1)))
    expect has_issue(NL, root, P.Split(step, invalid, rest), P.At(D.Cons(0, D.Nil), x, P.WrongArity(R.Identity, 1)))

test "a valid sequent can reject an incorrect rule or a premature close" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let x = Entails(Hyp(a), a)
    let y = Entails(Hyp(b), b)
    let root = Entails(Combine(C.Plain, Hyp(a), Hyp(b)), C.Tensor(C.Plain, a, b))
    let reversed = R.Premises(R.ProductR, y, x)
    expect has_issue(NL, root, P.Close, P.At(D.Nil, root, P.CannotClose))
    expect has_issue(NL, root, P.Split(reversed, P.Close, P.Close), P.At(D.Nil, root, P.UnlicensedStep(reversed)))
```

## The unit and canonical categories

The unit rule closes a proof of $\mathbf{1}$ from an empty antecedent when the
calculus licenses the unit. Under $\mathbf{NL}$, the same sequent is outside
the signature, and the diagnostic is `IllFormedRoot`. For identities, the
sequent in the returned tree uses the
[canonical category](../structure.qvr.md#checking-a-sequent). Two orders of
writing the pairs of one feature bundle can thus form a single identity.

```qvr
define closes_as(calc : Calculus, root : Sequent, canonical_root : Sequent, step : R.Step) : Bool !{} =
    let result <- P.inspect(calc, root, P.Close)
    let valid <- P.check(calc, root, P.Close)
    case result
        D.Ok(V.Tip(label, V.Unlocated)) =>
            let same <- P.ProofNode.eq(label, P.Justified(canonical_root, step))
            return valid && same
        _ =>
            return false

test "inspection records the closing rule and the canonical sequent" =
    let root = Entails(Empty, C.One)
    let unsorted = C.Featured("N", C.Feature("p", "3", C.Feature("n", "sg", C.Empty)))
    let sorted = C.Featured("N", C.Feature("n", "sg", C.Feature("p", "3", C.Empty)))
    let identity = Entails(Hyp(unsorted), sorted)
    expect closes_as(With(WithUnit, NL), root, root, R.UnitR)
    expect has_issue(NL, root, P.Close, P.At(D.Nil, root, P.IllFormedRoot))
    expect closes_as(NL, identity, Entails(Hyp(sorted), sorted), R.Identity)
```

## Aligning equal hypotheses

In a proof of $A \bullet A$ from two hypotheses $A$, the same identity occurs
twice, with each occurrence proving a different factor. The proof itself gives
both leaves the same sequent and rule. A caller that knows independently that
the two hypotheses correspond to two successive words can assign them word
indices from their addresses in the proof tree, using `map_locations` of
[`grammar.derivation`](https://github.com/quivers-dev/grammars/blob/main/packages/grammar/src/grammar/derivation.qvr.md).

```qvr
define word_location(occurrence : V.Occurrence[P.ProofNode]) : V.Location !{} =
    let V.Occurs(_, _, path) = occurrence
    case path
        D.Cons(i, D.Nil) =>
            return V.AtToken(i)
        _ =>
            return V.Unlocated

define align_two() : Bool !{} =
    let a = C.Atom("a")
    let leaf = Entails(Hyp(a), a)
    let root = Entails(Combine(C.Plain, Hyp(a), Hyp(a)), C.Tensor(C.Plain, a, a))
    let step = R.Premises(R.ProductR, leaf, leaf)
    let result <- P.inspect(NL, root, P.Split(step, P.Close, P.Close))
    case result
        D.Ok(tree) =>
            let initial <- V.leaves[P.ProofNode](tree)
            let annotated <- V.map_locations[P.ProofNode](tree, word_location)
            let ordered <- V.leaves[P.ProofNode](annotated)
            case (initial, ordered)
                (D.Cons(V.Occurs(a0, V.Unlocated, D.Cons(0, D.Nil)), D.Cons(V.Occurs(a1, V.Unlocated, D.Cons(1, D.Nil)), D.Nil)), D.Cons(V.Occurs(b0, V.AtToken(0), D.Cons(0, D.Nil)), D.Cons(V.Occurs(b1, V.AtToken(1), D.Cons(1, D.Nil)), D.Nil))) =>
                    let equal <- P.ProofNode.eq(a0, a1)
                    let first_ok <- P.ProofNode.eq(a0, b0)
                    let second_ok <- P.ProofNode.eq(a1, b1)
                    return equal && first_ok && second_ok
                _ =>
                    return false
        D.Err(_) =>
            return false

test "a caller can locate equal hypotheses by proof address" =
    expect align_two()
```

The caller determines the alignment in this example. A
[chart grammar](../chart.qvr.md) fixes the correspondence between hypotheses
and tokens through its lexical rules, and the
[semantic interpretation](../semantics.qvr.md) relies on the left-to-right order
of hypotheses for the same purpose.

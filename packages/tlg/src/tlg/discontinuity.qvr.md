---
title: "Discontinuity by labeled natural deduction"
description: "Checks labeled natural deductions in the style of Hepple, whose four implications let abstraction leave a medial gap, with a deduction that derives the type and label of a proposed derivation."
---

Abstraction must sometimes discharge a hypothesis that is not at the edge of the string. If a verb combines with its object and then with a modifier,
abstracting over the object leaves a gap between the verb and the modifier.
Since ordinary division introduction discharges a hypothesis only at the
periphery of the antecedent, this derivation requires a different implication.
[Hepple (1994, pp. 1236–1238)](https://doi.org/10.3115/991250.991353) distinguishes two such
implications according to whether it is the functor or the argument that
contains the gap, and controls them by attaching to each formula in a
[natural deduction](https://ncatlab.org/nlab/show/natural+deduction) a *label*
that records the string the proof has built.

This module checks proposed derivations in that labeled calculus with a
[deduction](https://quivers.dev/guides/deduction/). A derivation is given as a
term, and the deduction derives its type and its label, or nothing if the
derivation is rejected. The module does not search for a derivation of a type.

The sections below define the four implications, the labels and the equations
that govern them, and then the side conditions on abstraction, application,
and product elimination. The [displacement calculus](hypersequent.qvr.md)
treats the same phenomena with a sequent calculus over sorted types, in which an
indexed separator marks the position that a split label leaves open here.

## Four implications

Each implication is characterized by where the string of the argument,
$\psi$, goes relative to the string of the functor, $\phi$. Write $L(\phi)$
and $R(\phi)$ for the initial and final parts of a string split at an
unspecified point. The table gives the label of an application for each of the
four operators.

| Operator | Type | Label of the application |
|---|---|---|
| `Prefixation` | $A/B$ | $\phi \cdot \psi$ |
| `Suffixation` | $B \backslash A$ | $\psi \cdot \phi$ |
| `Extraction` | $A \uparrow B$ | $L(\phi) \cdot \psi \cdot R(\phi)$ |
| `Infixation` | $B \downarrow A$ | $L(\psi) \cdot \phi \cdot R(\psi)$ |

In extraction, the functor surrounds its argument. In infixation, the argument
surrounds its functor. A type is an atom `Base(p)`, a product `Tensor(A, B)`,
or an implication `Implication(o, A, B)` with the operator $o$, the result $A$
first and the argument $B$ second, following the convention for ordinary
divisions.

Types, labels, and derivations are terms of one
[syntax](https://quivers.dev/reference/qvr/object-languages/), `Labelled`,
which the block below declares. The next two sections introduce its other
sorts and its three equations.

```qvr
import std.semiring

object Point : FinSet 1

export syntax Labelled
    sorts
        Type : object
        Operator : object
        Marker : object
        Label : object
        Derivation : object
        Name : data
        Number : data [type=Int]
    constructors
        Prefixation : Operator
        Suffixation : Operator
        Extraction : Operator
        Infixation : Operator
        Base : Name -> Type
        Implication : Operator, Type, Type -> Type
        Tensor : Type, Type -> Type
        Token : Number, Type -> Marker
        Initial : Label -> Marker
        Final : Label -> Marker
        Splice : Label -> Marker
        Nil : Label
        Cons : Marker, Label -> Label
        Assume : Number, Type -> Derivation
        Use : Derivation, Derivation -> Derivation
        Abstract : Operator, Number, Derivation -> Derivation
        Pair : Derivation, Derivation -> Derivation
        Unpack : Derivation, Number, Number, Derivation -> Derivation
    equations
        hepple : Cons(Initial(m), Cons(Final(m), t)) ~> Cons(Splice(m), t)
        empty : Cons(Splice(Nil), t) ~> t
        append : Cons(Splice(Cons(h, s)), t) ~> Cons(h, Cons(Splice(s), t))
```

## The label of a proof

A derivation is built from five constructors. `Assume(i, A)` introduces the
hypothesis numbered $i$ with type $A$, and if a word occurs twice, each
occurrence must have its own number. In `Use(p, q)` the first child applies to
the second irrespective of their relative order in the resulting string, since
the type of $p$ determines that order. `Abstract(o, i, p)` discharges
occurrence $i$ with the implication $o$. `Pair(p, q)` introduces a product, and
`Unpack(p, i, j, q)` eliminates one, binding the two components of the product
proved by $p$ to the occurrences $i$ and $j$ of $q$ in the order in which they
occur.

A label is a sequence of markers, built from `Nil` and `Cons`. A marker is a
whole occurrence $\mathsf{Token}(i, A)$ or one half, $L(m)$ or $R(m)$, of a
sequence of markers $m$ that has been split, written `Initial(m)` and
`Final(m)`. A fourth marker, `Splice(m)`, occurs only in a label that is not
yet in normal form, as the [next section](#marker-equivalence) explains.

The items of the deduction are requests and their answers. For each derivation
$p$ for which $\mathsf{infer}(p)$ is requested, the deduction derives
$\mathsf{has}(p, A, \ell)$ when $p$ establishes the type $A$ with the label
$\ell$. A rule that concatenates two labels $x$ and $y$ likewise requests
`app(x, y)`, and the signature `Lists` answers with `appended(x, y, z)`, where
$z$ is the normal form of the concatenation.

```qvr
#! Prepend the first label to the second and normalize the result.
export deduction signature Lists
    constructor app : Labelled.Label, Labelled.Label -> Item [terms=built]
    constructor appended : Labelled.Label, Labelled.Label, Labelled.Label -> Item [terms=normalized]
    rule append_labels : app(X, Y) |- appended(X, Y, Cons(Splice(X), Y))
```

## Marker equivalence

The markers $L(m)$ and $R(m)$ identify complementary parts of $m$ without
specifying how many words belong to either part. When they become adjacent in
that order, the calculus identifies their concatenation with $m$
([Hepple, 1994, p. 1237, axiom 4](https://doi.org/10.3115/991250.991353)), by the equation

$$
L(m) \cdot R(m) = m.
$$

The syntax `Labelled` states this equation as three oriented rules. `hepple`
rewrites an adjacent pair `Initial(m)`, `Final(m)` to the marker `Splice(m)`,
and it applies only to the two halves of the same sequence. `append` and
`empty` then move the markers of $m$ one at a time in front of the rest of the
label, so that `Splice(m)` followed by a label $t$ has the normal form
$m \cdot t$.

Replacing $L(m) \cdot R(m)$ by $m$ can expose a further pair of adjacent
halves, as can discharging a hypothesis that stood between them. If $m$ is
split around a hypothesis $i$, for instance, the label
$L(m) \cdot i \cdot R(m)$ retains both markers, and discharging $i$ by
extraction makes them adjacent. Normalization rewrites each such pair in turn.

The item constructors `appended` and `has` are declared with
`terms=normalized`, so each label that enters one of them, from the conclusion
of a rule or from a query, is replaced by its normal form. A proposed label is
thus compared with the derived one modulo the equations. The item constructors
of the rules that inspect a label marker by marker are declared with
`terms=built`, and those rules match the constructors of the label as it was
built.

## Resources and order

Each rule that combines two proofs requires that they use disjoint resources,
so that no occurrence is consumed twice. A label can mention both halves of a
split resource, though the two halves share a number. Requiring that no number
of one label occur in the other thus suffices to check the disjointness
conditions of clauses Σ.2–3 and Σ.10–11 of
[Hepple (1994)](https://doi.org/10.3115/991250.991353).

The signature `Resources` states this check with two requests. `abs(i, l)` is
answered by $\mathsf{absent}(i, \ell)$ when the number $i$ occurs nowhere in
$\ell$, including inside its split markers, and `disj(l, l')` is answered by
$\mathsf{disjoint}(\ell, \ell')$ when every number of $\ell$ is absent from
$\ell'$.

```qvr
#! Both halves of a split marker contribute the number of the same resource.
export deduction signature Resources
    extends Lists
    constructor abs : Int, Labelled.Label -> Item [terms=built]
    constructor absent : Int, Labelled.Label -> Item [terms=built]
    constructor disj : Labelled.Label, Labelled.Label -> Item [terms=built]
    constructor disjoint : Labelled.Label, Labelled.Label -> Item [terms=built]
    rule abs_nil : abs(N, Nil) |- absent(N, Nil)
    rule abs_token_ask : abs(N, Cons(Token(K, A), T)) |- abs(N, T)
    rule abs_token : abs(N, Cons(Token(K, A), T)), absent(N, T) |- absent(N, Cons(Token(K, A), T)) when N != K
    rule abs_initial_in : abs(N, Cons(Initial(M), T)) |- abs(N, M)
    rule abs_initial_rest : abs(N, Cons(Initial(M), T)) |- abs(N, T)
    rule abs_initial : abs(N, Cons(Initial(M), T)), absent(N, M), absent(N, T) |- absent(N, Cons(Initial(M), T))
    rule abs_final_in : abs(N, Cons(Final(M), T)) |- abs(N, M)
    rule abs_final_rest : abs(N, Cons(Final(M), T)) |- abs(N, T)
    rule abs_final : abs(N, Cons(Final(M), T)), absent(N, M), absent(N, T) |- absent(N, Cons(Final(M), T))
    rule disj_nil : disj(Nil, Y) |- disjoint(Nil, Y)
    rule disj_token_in : disj(Cons(Token(N, A), T), Y) |- abs(N, Y)
    rule disj_token_rest : disj(Cons(Token(N, A), T), Y) |- disj(T, Y)
    rule disj_token : disj(Cons(Token(N, A), T), Y), absent(N, Y), disjoint(T, Y) |- disjoint(Cons(Token(N, A), T), Y)
    rule disj_initial_in : disj(Cons(Initial(M), T), Y) |- disj(M, Y)
    rule disj_initial_rest : disj(Cons(Initial(M), T), Y) |- disj(T, Y)
    rule disj_initial : disj(Cons(Initial(M), T), Y), disjoint(M, Y), disjoint(T, Y) |- disjoint(Cons(Initial(M), T), Y)
    rule disj_final_in : disj(Cons(Final(M), T), Y) |- disj(M, Y)
    rule disj_final_rest : disj(Cons(Final(M), T), Y) |- disj(T, Y)
    rule disj_final : disj(Cons(Final(M), T), Y), disjoint(M, Y), disjoint(T, Y) |- disjoint(Cons(Final(M), T), Y)
```

## Abstraction

An ordinary division requires the discharged occurrence to be peripheral,
whereas extraction allows a whole token to be discharged at any position. In
the three rules below, $i$ is the marker of the discharged hypothesis, whose
type is $B$.

$$
\frac{\phi \cdot i \cdot \chi : A}{\phi \cdot \chi : A \uparrow B}
\qquad\qquad
\frac{\phi \cdot i : A}{\phi : A / B}
\qquad\qquad
\frac{i \cdot \phi : A}{\phi : B \backslash A}
$$

In infixation it is the material outside a contiguous block that is discharged:
the parts at opposite edges of the label must reduce to the bound occurrence
when juxtaposed (Σ.8–9), and the block they enclose is the label of the result,
as in the following rule.

$$
\frac{\chi_1 \cdot \phi \cdot \chi_2 : A \qquad \chi_1 \cdot \chi_2 = i}{\phi : B \downarrow A}
$$

Each abstraction must leave at least one resource free, which is the labeled
counterpart of the Lambek restriction on empty antecedents. Either outside
piece of an infixation may itself be empty, provided the two together are not.

The signature `Abstraction` declares the request $\mathsf{infer}(p)$ and its
answer $\mathsf{has}(p, A, \ell)$, and it states the four abstractions over two
further items. $\mathsf{picked}(i, \ell, B, \phi, \chi)$ holds when the token
$i$ of type $B$ occurs at the top level of $\ell = \phi \cdot i \cdot \chi$,
that is, outside every split marker, and
$\mathsf{splitted}(\ell, \phi, \chi)$ holds of every division of $\ell$ into
$\phi \cdot \chi$.

```qvr
#! Infixation discharges the outside of a split. The other implications
#! discharge a whole occurrence, subject to the appropriate edge conditions.
export deduction signature Abstraction
    extends Resources
    constructor infer : Labelled.Derivation -> Item
    constructor has : Labelled.Derivation, Labelled.Type, Labelled.Label -> Item [terms=normalized]
    constructor pick : Int, Labelled.Label -> Item [terms=built]
    constructor picked : Int, Labelled.Label, Labelled.Type, Labelled.Label, Labelled.Label -> Item [terms=built]
    constructor split : Labelled.Label -> Item [terms=built]
    constructor splitted : Labelled.Label, Labelled.Label, Labelled.Label -> Item [terms=built]
    rule pick_here : pick(I, Cons(Token(I, B), T)) |- picked(I, Cons(Token(I, B), T), B, Nil, T)
    rule pick_ask : pick(I, Cons(M, T)) |- pick(I, T)
    rule pick_later : pick(I, Cons(M, T)), picked(I, T, B, L, R) |- picked(I, Cons(M, T), B, Cons(M, L), R)
    rule split_here : split(X) |- splitted(X, Nil, X)
    rule split_ask : split(Cons(M, T)) |- split(T)
    rule split_later : split(Cons(M, T)), splitted(T, L, R) |- splitted(Cons(M, T), Cons(M, L), R)
    rule abstract_body : infer(Abstract(O, I, P)) |- infer(P)
    rule abstract_pick : infer(Abstract(O, I, P)), has(P, A, X) |- pick(I, X)
    rule extract_rest : infer(Abstract(Extraction, I, P)), has(P, A, X), picked(I, X, B, L, R) |- app(L, R)
    rule extract_abstract : infer(Abstract(Extraction, I, P)), has(P, A, X), picked(I, X, B, L, R), appended(L, R, Cons(M, T)) |- has(Abstract(Extraction, I, P), Implication(Extraction, A, B), Cons(M, T))
    rule prefix_abstract : infer(Abstract(Prefixation, I, P)), has(P, A, X), picked(I, X, B, Cons(M, T), Nil) |- has(Abstract(Prefixation, I, P), Implication(Prefixation, A, B), Cons(M, T))
    rule suffix_abstract : infer(Abstract(Suffixation, I, P)), has(P, A, X), picked(I, X, B, Nil, Cons(M, T)) |- has(Abstract(Suffixation, I, P), Implication(Suffixation, A, B), Cons(M, T))
    rule infix_split : infer(Abstract(Infixation, I, P)), has(P, A, X) |- split(X)
    rule infix_split_rest : infer(Abstract(Infixation, I, P)), has(P, A, X), splitted(X, L, Y) |- split(Y)
    rule infix_outside : infer(Abstract(Infixation, I, P)), has(P, A, X), splitted(X, L, Y), splitted(Y, Cons(M, T), R) |- app(L, R)
    rule infix_abstract : infer(Abstract(Infixation, I, P)), has(P, A, X), splitted(X, L, Y), splitted(Y, Cons(M, T), R), appended(L, R, Cons(Token(I, B), Nil)) |- has(Abstract(Infixation, I, P), Implication(Infixation, A, B), Cons(M, T))
```

## Application and product elimination

Application requires that the type of the first proof be one of the four
implications, that its argument type equal the type of the second proof, and
that the two labels be disjoint. It then orders the labels by the operator,
according to the table above, and the label of the result is normalized.

Product elimination replaces two adjacent assumptions by the label of the proof
of the product (Σ.7). The two assumptions must be present as whole occurrences,
in the order of the factors, which rules out a replacement that would reach
inside one half of an unresolved marker. The item $\mathsf{spliced}$ states
this replacement.

`Hepple` is the Boolean deduction that extends `Abstraction` with the rules for
assumption, application, product introduction, and product elimination. Its
item $\mathsf{concludes}(p)$ holds when $p$ establishes some type and label.

```qvr
#! The two hypotheses replaced by the product marker must occur next to one
#! another in the order of the factors.
export deduction Hepple[W = std.semiring.Boolean] : Point -> Point
    extends Abstraction
    constructor spl : Int, Labelled.Type, Int, Labelled.Type, Labelled.Label, Labelled.Label -> Item [terms=built]
    constructor spliced : Int, Labelled.Type, Int, Labelled.Type, Labelled.Label, Labelled.Label, Labelled.Label -> Item [terms=built]
    constructor concludes : Labelled.Derivation -> Item
    rule assume : infer(Assume(I, A)) |- has(Assume(I, A), A, Cons(Token(I, A), Nil))
    rule use_functor : infer(Use(P, Q)) |- infer(P)
    rule use_argument : infer(Use(P, Q)) |- infer(Q)
    rule use_disjoint : infer(Use(P, Q)), has(P, Implication(O, A, B), F), has(Q, B, Y) |- disj(F, Y)
    rule prefix_order : infer(Use(P, Q)), has(P, Implication(Prefixation, A, B), F), has(Q, B, Y), disjoint(F, Y) |- app(F, Y)
    rule prefix : infer(Use(P, Q)), has(P, Implication(Prefixation, A, B), F), has(Q, B, Y), disjoint(F, Y), appended(F, Y, Z) |- has(Use(P, Q), A, Z)
    rule suffix_order : infer(Use(P, Q)), has(P, Implication(Suffixation, A, B), F), has(Q, B, Y), disjoint(F, Y) |- app(Y, F)
    rule suffix : infer(Use(P, Q)), has(P, Implication(Suffixation, A, B), F), has(Q, B, Y), disjoint(F, Y), appended(Y, F, Z) |- has(Use(P, Q), A, Z)
    rule extract_order : infer(Use(P, Q)), has(P, Implication(Extraction, A, B), F), has(Q, B, Y), disjoint(F, Y) |- app(Y, Cons(Final(F), Nil))
    rule extract : infer(Use(P, Q)), has(P, Implication(Extraction, A, B), F), has(Q, B, Y), disjoint(F, Y), appended(Y, Cons(Final(F), Nil), Z) |- has(Use(P, Q), A, Cons(Initial(F), Z))
    rule infix_order : infer(Use(P, Q)), has(P, Implication(Infixation, A, B), F), has(Q, B, Y), disjoint(F, Y) |- app(F, Cons(Final(Y), Nil))
    rule infix : infer(Use(P, Q)), has(P, Implication(Infixation, A, B), F), has(Q, B, Y), disjoint(F, Y), appended(F, Cons(Final(Y), Nil), Z) |- has(Use(P, Q), A, Cons(Initial(Y), Z))
    rule pair_first : infer(Pair(P, Q)) |- infer(P)
    rule pair_second : infer(Pair(P, Q)) |- infer(Q)
    rule pair_disjoint : infer(Pair(P, Q)), has(P, A, F), has(Q, B, Y) |- disj(F, Y)
    rule pair_join : infer(Pair(P, Q)), has(P, A, F), has(Q, B, Y), disjoint(F, Y) |- app(F, Y)
    rule pair : infer(Pair(P, Q)), has(P, A, F), has(Q, B, Y), disjoint(F, Y), appended(F, Y, Z) |- has(Pair(P, Q), Tensor(A, B), Z)
    rule splice_here_ask : spl(I, A, J, B, F, Cons(Token(I, A), Cons(Token(J, B), T))) |- app(F, T)
    rule splice_here : spl(I, A, J, B, F, Cons(Token(I, A), Cons(Token(J, B), T))), appended(F, T, Z) |- spliced(I, A, J, B, F, Cons(Token(I, A), Cons(Token(J, B), T)), Z)
    rule splice_ask : spl(I, A, J, B, F, Cons(M, T)) |- spl(I, A, J, B, F, T)
    rule splice_later : spl(I, A, J, B, F, Cons(M, T)), spliced(I, A, J, B, F, T, Z) |- spliced(I, A, J, B, F, Cons(M, T), Cons(M, Z))
    rule unpack_source : infer(Unpack(P, I, J, Q)) |- infer(P)
    rule unpack_body : infer(Unpack(P, I, J, Q)) |- infer(Q)
    rule unpack_disjoint : infer(Unpack(P, I, J, Q)), has(P, Tensor(A, B), F), has(Q, C, Y) |- disj(F, Y)
    rule unpack_splice : infer(Unpack(P, I, J, Q)), has(P, Tensor(A, B), F), has(Q, C, Y), disjoint(F, Y) |- spl(I, A, J, B, F, Y)
    rule unpack : infer(Unpack(P, I, J, Q)), has(P, Tensor(A, B), F), has(Q, C, Y), disjoint(F, Y), spliced(I, A, J, B, F, Y, Z) |- has(Unpack(P, I, J, Q), C, Z)
    rule concluded : infer(P), has(P, A, L) |- concludes(P)
```

## What a reading establishes

An item $\mathsf{has}(p, A, \ell)$ establishes that the derivation $p$ has type
$A$. The word order can be read off $\ell$ when it consists entirely of `Token`
markers. If some occurrences are still split, resolving their order requires an
account of lexical string terms and of normalization of directional proof terms,
as discussed by [Hepple (1994, p. 1238)](https://doi.org/10.3115/991250.991353), which this
module does not implement. The [medial-gap proof](examples/conformance.qvr.md#a-medial-gap)
illustrates when abstraction gives a label consisting entirely of tokens.

`reads(p, a, l)` asks whether $p$ establishes the type $a$ with the label $l$,
and `accepts(p)` asks whether it establishes any reading. Both queries start
from the single fact $\mathsf{infer}(p)$ and [search for a
certificate](https://quivers.dev/reference/qvr/composable-deductions/#finite-boolean-witnesses)
of the requested item, with an item limit of 10,000 and a work limit of
1,000,000. The deduction's certificate checker replays a certificate that the
search finds before the answer is `Proved`. The table gives the condition for
each of the four verdicts, and the block after it defines `Verdict` and the two
queries.

| Verdict | Condition |
| --- | --- |
| `Proved` | The checker accepts the certificate. |
| `Refuted` | The search exhausts the consequences of the fact without finding the requested item. |
| `Incomplete` | The search reaches a bound before settling the question. |
| `Rejected` | The query is malformed or the checker refuses the certificate. |

```qvr
#! The answer to a question put to the checker.
export family Verdict : Type deriving (Eq, Show)
    constructor Proved : Verdict
    constructor Refuted : Verdict
    constructor Incomplete : Verdict
    constructor Rejected : Verdict

#! Search for the item from the request for the derivation, and replay the
#! certificate found.
define derives(p : Labelled.Derivation, goal : Hepple.Item) : Verdict !{} =
    let facts = Hepple.weighted_cons(Hepple.infer(p), true, Hepple.weighted_nil)
    let found <- Hepple.Certificate.search(facts, goal, 10000, 1000000, Hepple.SearchOrder.Earliest)
    case found
        Hepple.WitnessResult.Proved(certificate) =>
            let replayed <- Hepple.Certificate.check(facts, goal, certificate)
            case replayed
                Hepple.WitnessResult.Valid =>
                    return Proved
                Hepple.WitnessResult.Invalid_certificate(_, _) =>
                    return Rejected
                Hepple.WitnessResult.Invalid_query(_) =>
                    return Rejected
                Hepple.WitnessResult.Proved(_) =>
                    return Rejected
                Hepple.WitnessResult.Refuted =>
                    return Rejected
                Hepple.WitnessResult.Incomplete(_) =>
                    return Rejected
        Hepple.WitnessResult.Refuted =>
            return Refuted
        Hepple.WitnessResult.Incomplete(_) =>
            return Incomplete
        Hepple.WitnessResult.Invalid_query(_) =>
            return Rejected
        Hepple.WitnessResult.Valid =>
            return Rejected
        Hepple.WitnessResult.Invalid_certificate(_, _) =>
            return Rejected

#! Whether the derivation establishes the type `a` with the label `l`.
export define reads(p : Labelled.Derivation, a : Labelled.Type, l : Labelled.Label) : Verdict !{} =
    let result <- derives(p, Hepple.has(p, a, l))
    return result

#! Whether the derivation establishes any reading.
export define accepts(p : Labelled.Derivation) : Verdict !{} =
    let result <- derives(p, Hepple.concludes(p))
    return result
```

## A resource cannot apply to itself

A functor and its argument must be distinct occurrences. The derivation below
reuses occurrence 0, and `accepts` answers `Refuted` even though the types fit.

```qvr example
let a = Base("a")
let b = Base("b")
expect accepts(p=Use(Assume(0, Implication(Prefixation, a, b)), Assume(0, b))) == Refuted
```

The [lexical charts](displacement.qvr.md) recognize strings with these two
implications when at most one gap is open, and the
[hypersequent checker](hypersequent.qvr.md) generalizes them to any number of
indexed separators.

## References

- Hepple, M. (1994). Discontinuity and the Lambek calculus. In *COLING 1994 Volume 2: The 15th International Conference on Computational Linguistics* (pp. 1235–1239). [doi:10.3115/991250.991353](https://doi.org/10.3115/991250.991353)

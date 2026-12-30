---
title: "Checking displacement proofs at arbitrary sorts"
description: "A deduction that checks sequent proofs in the displacement calculus D at any sort, with each wrap indexed by the separator it fills."
---

A proof in the displacement calculus whose types have several separators needs a checker. The [lexical charts for displacement](displacement.qvr.md)
handle a constituent with at most one separator. Analyses of cross-serial
dependencies and of constructions with several interacting gaps need a string
with $n$ separators and a way to say which of them an operation targets. The
displacement calculus $\mathbf{D}$ of [Morrill, Valentín, & Fadda
(2011)](https://doi.org/10.1007/s10849-010-9129-2) provides both, by assigning every type a *sort* and indexing
the wrapping operation by the separator it fills.

This module is a checker for explicit proofs in a sequent presentation of
$\mathbf{D}$. It is stated as a
[deduction](https://quivers.dev/guides/deduction/) whose items are requests and
answers about formulas, tapes, and proofs. Given a proof, the deduction derives
the sequent that the proof concludes, and a query searches for that derivation
and replays it with the deduction's certificate checker. The module does not
search for a proof of a sequent.

A constituent of sort $n$ consists of $n + 1$ segments with $n$ separators.
Concatenation combines two constituents end to end, and wrap inserts one
constituent at the $k$th separator of another. Each operation has a product
and two residuals, which form a residuated triple, and the types of both
families are defined by sort ([Morrill & Valentín, 2010, §2,
(2)](https://aclanthology.org/W10-4406/)). Their Fig. 1 gives the rules of the
sequent calculus. A proof can use either triple at any well-formed sort, and
the checker rejects a proof that wraps at the wrong separator even when the
sorts agree, as the
[indexed displacement examples](examples/conformance.qvr.md#sorted-displacement)
show.

## The object language

Formulas, the antecedents described by configurations and contexts, the tapes
that a configuration denotes, and proofs are terms of one
[syntax](https://quivers.dev/reference/qvr/object-languages/), `Displacement`,
which the block below declares. The later sections explain each sort where the
rules first use it. Both
residuals take the result first in the code, following the convention for the
ordinary divisions: `Divide(Right, Wrap(k), C, B)` is $C \uparrow_k B$ and
`Divide(Left, Wrap(k), C, A)` is $A \downarrow_k C$. An atom carries its sort as
its second field.

```qvr
import std.semiring

object Point : FinSet 1

export syntax Displacement
    sorts
        Formula : object
        Operation : object
        Side : object
        Tape : object
        Configuration : object
        Context : object
        Proof : object
        Name : data
        Count : data [type=Int]
    constructors
        Concat : Operation
        Wrap : Count -> Operation
        Right : Side
        Left : Side
        Atom : Name, Count -> Formula
        I : Formula
        J : Formula
        Product : Operation, Formula, Formula -> Formula
        Divide : Side, Operation, Formula, Formula -> Formula
        End : Tape
        Segment : Formula, Count, Tape -> Tape
        Separator : Tape -> Tape
        Empty : Configuration
        Gap : Configuration
        Vector : Formula -> Configuration
        Combine : Operation, Configuration, Configuration -> Configuration
        Here : Context
        First : Operation, Context, Configuration -> Context
        Second : Operation, Configuration, Context -> Context
        Identity : Formula -> Proof
        UnitR : Formula -> Proof
        UnitL : Context, Formula, Proof -> Proof
        ProductR : Operation, Proof, Proof -> Proof
        ProductL : Context, Operation, Formula, Formula, Proof -> Proof
        DivisionR : Side, Operation, Configuration, Formula, Proof -> Proof
        DivisionL : Context, Side, Operation, Formula, Proof, Proof -> Proof
        Cut : Context, Proof, Proof -> Proof
```

## Sorts and residuals

Let $1$ be the separator and let strings be taken over the vocabulary extended
with it. The sort $s(\alpha)$ of a string is the number of separators it
contains. The two operations are concatenation, $\alpha + \beta$, and the
$k$th wrap, $\alpha \times_k \beta$, which replaces the $k$th separator of
$\alpha$ by $\beta$ and is defined for $1 \leq k \leq s(\alpha)$. Thus

$$
s(\alpha + \beta) = s(\alpha) + s(\beta), \qquad s(\alpha \times_k \beta) = s(\alpha) + s(\beta) - 1.
$$

Types are sorted accordingly. Each operation has a product and two residuals,
related by the residuation laws

$$
A \bullet B \vdash C \iff A \vdash C / B \iff B \vdash A \backslash C,
\qquad\qquad
A \odot_k B \vdash C \iff A \vdash C \uparrow_k B \iff B \vdash A \downarrow_k C,
$$

and the sort of a residual is whatever makes the corresponding product well
sorted, as the next two displays state for concatenation and for wrap.

$$
s(A \bullet B) = s(A) + s(B), \qquad s(C / B) = s(B \backslash C) = s(C) - s(B),
$$

$$
s(A \odot_k B) = s(A) + s(B) - 1, \qquad s(C \uparrow_k B) = s(C) + 1 - s(B), \qquad s(A \downarrow_k C) = s(C) + 1 - s(A).
$$

The continuous unit $I$ has sort zero and the discontinuous unit $J$, the
separator as a type, has sort one. A formula is well sorted only if every sort
computed this way is nonnegative and every wrap index is in range. The index
$k$ must name a separator of the *outer* constituent: the functor itself for
$C \uparrow_k B$, and the argument $A$ for $A \downarrow_k C$.

The signature `Sorts` answers the request $\mathsf{measure}(A)$ with
$\mathsf{sorted}(A, n)$ just in case $A$ is well sorted and has sort $n$. Each
rule for a compound computes its sort in the conclusion from the sorts of its
two immediate subformulas, and the guard of the rule states the conditions on
those sorts and on the wrap index. For instance, `down_divide` computes
$s(C) + 1 - s(A)$ from $M = s(C)$ and $N = s(A)$, and its guard requires that
$N \le M + 1$ and that the separator numbered $k$ occur in $A$. No item is
derived for an ill-sorted formula, including an atom declared with a negative
sort.

```qvr
#! Compute the sort of each well-sorted subformula.
export deduction signature Sorts
    constructor measure : Displacement.Formula -> Item
    constructor sorted : Displacement.Formula, Int -> Item
    rule atom : measure(Atom(P, N)) |- sorted(Atom(P, N), N) when N >= 0
    rule unit_i : measure(I) |- sorted(I, 0)
    rule unit_j : measure(J) |- sorted(J, 1)
    rule product_first : measure(Product(O, A, B)) |- measure(A)
    rule product_second : measure(Product(O, A, B)) |- measure(B)
    rule divide_result : measure(Divide(D, O, A, B)) |- measure(A)
    rule divide_argument : measure(Divide(D, O, A, B)) |- measure(B)
    rule concat_product : measure(Product(Concat, A, B)), sorted(A, M), sorted(B, N) |- sorted(Product(Concat, A, B), M + N)
    rule wrap_product : measure(Product(Wrap(K), A, B)), sorted(A, M), sorted(B, N) |- sorted(Product(Wrap(K), A, B), M + N - 1) when K >= 1 && K <= M
    rule concat_divide : measure(Divide(D, Concat, A, B)), sorted(A, M), sorted(B, N) |- sorted(Divide(D, Concat, A, B), M - N) when M >= N
    rule up_divide : measure(Divide(Right, Wrap(K), A, B)), sorted(A, M), sorted(B, N) |- sorted(Divide(Right, Wrap(K), A, B), M + 1 - N) when K >= 1 && K <= M + 1 - N
    rule down_divide : measure(Divide(Left, Wrap(K), A, B)), sorted(A, M), sorted(B, N) |- sorted(Divide(Left, Wrap(K), A, B), M + 1 - N) when N <= M + 1 && K >= 1 && K <= N
```

## Hyperconfigurations

The antecedent of a sequent in $\mathbf{D}$ is a *hyperconfiguration*: a
sequence of type occurrences and separators in which a type of positive sort
appears with its own separators either open or filled. A `Configuration` is a
description of one, built from the empty configuration, a bare separator `Gap`,
the vector $\vec{A}$ of a formula, and the two operations ([Morrill &
Valentín, 2010, §2, (3)–(4)](https://aclanthology.org/W10-4406/)). The vector
of a formula of sort $n$ is the alternation

$$
\vec{A} = A^{0},\ 1,\ A^{1},\ 1,\ \dots,\ 1,\ A^{n}
$$

of its $n + 1$ segments with $n$ separators. Different descriptions can denote
the same hyperconfiguration, and the canonical sequence of pieces that a
description denotes is a `Tape`: `Segment(A, i, t)` is the $i$th segment of
$A$ followed by $t$, `Separator(t)` is a separator followed by $t$, and `End`
is the empty tape.

The signature `Tapes` answers four requests. It derives
$\mathsf{vector}(A, t)$ when $A$ is well sorted and $t$ is the tape of
$\vec{A}$, $\mathsf{appended}(t, u, v)$ when $v$ is the concatenation of $t$
and $u$, $\mathsf{inserted}(k, t, u, v)$ when $v$ is the wrap of $u$ at the
$k$th separator of $t$, and $\mathsf{flattened}(X, t)$ when $t$ is the tape of
the configuration $X$. A wrap index that names no separator leaves its request
unanswered.

Flattening preserves the formula and index of each segment. Thus
reassociating a concatenation leaves the tape unchanged, while inserting an
expression at the wrong separator changes it. After a wrap, the remaining
separators are numbered from one in order of occurrence for the next wrap.

```qvr
#! At sort two, A/B and A ↑ B each have an initial, a medial, and a final segment.
export deduction signature Tapes
    extends Sorts
    constructor vec : Displacement.Formula -> Item
    constructor segments : Displacement.Formula, Int, Int -> Item
    constructor segmented : Displacement.Formula, Int, Int, Displacement.Tape -> Item
    constructor vector : Displacement.Formula, Displacement.Tape -> Item
    constructor app : Displacement.Tape, Displacement.Tape -> Item
    constructor appended : Displacement.Tape, Displacement.Tape, Displacement.Tape -> Item
    constructor ins : Int, Displacement.Tape, Displacement.Tape -> Item
    constructor inserted : Int, Displacement.Tape, Displacement.Tape, Displacement.Tape -> Item
    constructor comb : Displacement.Operation, Displacement.Tape, Displacement.Tape -> Item
    constructor combined : Displacement.Operation, Displacement.Tape, Displacement.Tape, Displacement.Tape -> Item
    constructor flat : Displacement.Configuration -> Item
    constructor flattened : Displacement.Configuration, Displacement.Tape -> Item
    rule vec_measure : vec(A) |- measure(A)
    rule vec_segments : vec(A), sorted(A, N) |- segments(A, 0, N)
    rule segments_next : segments(A, M, N) |- segments(A, M + 1, N) when M < N
    rule segments_last : segments(A, N, N) |- segmented(A, N, N, Segment(A, N, End))
    rule segments_step : segments(A, M, N), segmented(A, P, N, T) |- segmented(A, M, N, Segment(A, M, Separator(T))) when M < N && P == M + 1
    rule vec_done : vec(A), sorted(A, N), segmented(A, 0, N, T) |- vector(A, T)
    rule app_end : app(End, Y) |- appended(End, Y, Y)
    rule app_segment_ask : app(Segment(A, M, X), Y) |- app(X, Y)
    rule app_segment : app(Segment(A, M, X), Y), appended(X, Y, Z) |- appended(Segment(A, M, X), Y, Segment(A, M, Z))
    rule app_separator_ask : app(Separator(X), Y) |- app(X, Y)
    rule app_separator : app(Separator(X), Y), appended(X, Y, Z) |- appended(Separator(X), Y, Separator(Z))
    rule ins_here_ask : ins(K, Separator(X), Y) |- app(Y, X) when K == 1
    rule ins_here : ins(K, Separator(X), Y), appended(Y, X, Z) |- inserted(K, Separator(X), Y, Z) when K == 1
    rule ins_separator_ask : ins(K, Separator(X), Y) |- ins(K - 1, X, Y) when K > 1
    rule ins_separator : ins(K, Separator(X), Y), inserted(P, X, Y, Z) |- inserted(K, Separator(X), Y, Separator(Z)) when K > 1 && P == K - 1
    rule ins_segment_ask : ins(K, Segment(A, M, X), Y) |- ins(K, X, Y)
    rule ins_segment : ins(K, Segment(A, M, X), Y), inserted(K, X, Y, Z) |- inserted(K, Segment(A, M, X), Y, Segment(A, M, Z))
    rule comb_concat_ask : comb(Concat, T, U) |- app(T, U)
    rule comb_concat : comb(Concat, T, U), appended(T, U, V) |- combined(Concat, T, U, V)
    rule comb_wrap_ask : comb(Wrap(K), T, U) |- ins(K, T, U)
    rule comb_wrap : comb(Wrap(K), T, U), inserted(K, T, U, V) |- combined(Wrap(K), T, U, V)
    rule flat_empty : flat(Empty) |- flattened(Empty, End)
    rule flat_gap : flat(Gap) |- flattened(Gap, Separator(End))
    rule flat_vector_ask : flat(Vector(A)) |- vec(A)
    rule flat_vector : flat(Vector(A)), vector(A, T) |- flattened(Vector(A), T)
    rule flat_first : flat(Combine(O, X, Y)) |- flat(X)
    rule flat_second : flat(Combine(O, X, Y)) |- flat(Y)
    rule flat_combine_ask : flat(Combine(O, X, Y)), flattened(X, T), flattened(Y, U) |- comb(O, T, U)
    rule flat_combine : flat(Combine(O, X, Y)), flattened(X, T), flattened(Y, U), combined(O, T, U, V) |- flattened(Combine(O, X, Y), V)
```

## Distinguished hyperoccurrences

A left rule acts on one occurrence within the antecedent. Because that
occurrence may be discontinuous, its context is more than a prefix and a
suffix: other material can sit in its gaps. Write $\Delta\langle\Gamma\rangle$
for a hyperconfiguration with the distinguished hyperoccurrence $\Gamma$. A
`Context` records the path to the occurrence, and recording what fills its gaps
amounts to applying `First(Wrap(k), ...)` to the context once for each
insertion. The signature `Contexts` answers the request $\mathsf{fill}(F, t)$
with $\mathsf{filled}(F, t, u)$, where $u$ is the tape of the context $F$ with
the tape $t$ at its distinguished position.

```qvr
#! A distinguished hyperoccurrence can surround any number of fixed infixes.
export deduction signature Contexts
    extends Tapes
    constructor fill : Displacement.Context, Displacement.Tape -> Item
    constructor filled : Displacement.Context, Displacement.Tape, Displacement.Tape -> Item
    rule fill_here : fill(Here, T) |- filled(Here, T, T)
    rule fill_first_ask : fill(First(O, F, X), T) |- fill(F, T)
    rule fill_first_other : fill(First(O, F, X), T) |- flat(X)
    rule fill_first_comb : fill(First(O, F, X), T), filled(F, T, U), flattened(X, V) |- comb(O, U, V)
    rule fill_first : fill(First(O, F, X), T), filled(F, T, U), flattened(X, V), combined(O, U, V, W) |- filled(First(O, F, X), T, W)
    rule fill_second_ask : fill(Second(O, X, F), T) |- fill(F, T)
    rule fill_second_other : fill(Second(O, X, F), T) |- flat(X)
    rule fill_second_comb : fill(Second(O, X, F), T), filled(F, T, U), flattened(X, V) |- comb(O, V, U)
    rule fill_second : fill(Second(O, X, F), T), filled(F, T, U), flattened(X, V), combined(O, V, U, W) |- filled(Second(O, X, F), T, W)
```

## Proofs

A proof is a term whose constructors are the rules of the calculus. With
$\circ$ standing for either operation and $\vec{A} \circ \Gamma$ for the
corresponding combination of hyperconfigurations, the rules that the checker
accepts are the following, where $\Lambda$ is the empty configuration. The
first display gives the axioms and cut, the second the rules for a product, and
the third the rules for a right residual.

$$
\frac{}{\vec{A} \Rightarrow A}\ \mathrm{Id}
\qquad
\frac{}{\Lambda \Rightarrow I}\ IR
\qquad
\frac{}{1 \Rightarrow J}\ JR
\qquad
\frac{\Gamma \Rightarrow A \qquad \Delta\langle\vec{A}\rangle \Rightarrow C}{\Delta\langle\Gamma\rangle \Rightarrow C}\ \mathrm{Cut}
$$

$$
\frac{\Gamma \Rightarrow A \qquad \Delta \Rightarrow B}{\Gamma \circ \Delta \Rightarrow A \circ B}\ {\circ}R
\qquad
\frac{\Delta\langle\vec{A} \circ \vec{B}\rangle \Rightarrow C}{\Delta\langle\overrightarrow{A \circ B}\rangle \Rightarrow C}\ {\circ}L
$$

$$
\frac{\Gamma \circ \vec{B} \Rightarrow A}{\Gamma \Rightarrow A \mathbin{/\negthinspace \negthinspace /} B}\ R
\qquad
\frac{\Gamma \Rightarrow B \qquad \Delta\langle\vec{A}\rangle \Rightarrow C}{\Delta\langle\overrightarrow{A \mathbin{/\negthinspace \negthinspace /} B} \circ \Gamma\rangle \Rightarrow C}\ L
$$

Here $A \mathbin{/\negthinspace \negthinspace /} B$ stands for the right residual of the operation,
$A / B$ or $A \uparrow_k B$. The left residuals $B \backslash A$ and
$B \downarrow_k A$ have the mirror-image rules, with the argument on the other
side of the operation. The unit left rules replace $\Lambda$ by $\vec{I}$, or
$1$ by $\vec{J}$, at a distinguished position.

`ProductR` combines two premises. `DivisionR` records the antecedent that
remains after the argument is discharged, since the premise alone does not
determine where that argument was. `DivisionL` takes the proof of the argument
first and the continuation second.

For each proof $p$ for which $\mathsf{infer}(p)$ is requested, the signature
`Proofs` derives $\mathsf{has}(p, t, A)$ when $p$ proves the sequent whose
antecedent has the tape $t$ and whose goal is $A$. A rule requests the
conclusions of its subproofs and the tapes it compares, and it answers only
once all of them are derived. A goal is concluded only if it is well sorted.

In each left rule, and in cut, filling the specified context with the
distinguished occurrence must recover the entire antecedent of the
continuation. A rule states this requirement by using one tape $t$ in both its
premise $\mathsf{has}(q, t, C)$ and the item
$\mathsf{filled}(F, \mathit{before}, t)$ for the occurrence before the
inference, and it concludes with the tape of the same context filled with the
replacement. The checker thus detects both an incorrect separator index and a
continuation belonging to a different context.

```qvr
#! The conclusion of a finite proof depends on the validity of every premise,
#! including the identification of the distinguished occurrence in its context.
export deduction signature Proofs
    extends Contexts
    constructor infer : Displacement.Proof -> Item
    constructor has : Displacement.Proof, Displacement.Tape, Displacement.Formula -> Item
    rule identity_ask : infer(Identity(A)) |- vec(A)
    rule identity : infer(Identity(A)), vector(A, T) |- has(Identity(A), T, A)
    rule unit_right_i : infer(UnitR(I)) |- has(UnitR(I), End, I)
    rule unit_right_j : infer(UnitR(J)) |- has(UnitR(J), Separator(End), J)
    rule unit_left_premise : infer(UnitL(F, A, P)) |- infer(P)
    rule unit_left_vec : infer(UnitL(F, A, P)) |- vec(A)
    rule unit_left_after : infer(UnitL(F, A, P)), vector(A, V) |- fill(F, V)
    rule unit_left_i_before : infer(UnitL(F, I, P)) |- fill(F, End)
    rule unit_left_j_before : infer(UnitL(F, J, P)) |- fill(F, Separator(End))
    rule unit_left_i : infer(UnitL(F, I, P)), has(P, T, C), filled(F, End, T), vector(I, V), filled(F, V, U) |- has(UnitL(F, I, P), U, C)
    rule unit_left_j : infer(UnitL(F, J, P)), has(P, T, C), filled(F, Separator(End), T), vector(J, V), filled(F, V, U) |- has(UnitL(F, J, P), U, C)
    rule product_right_first : infer(ProductR(O, P, Q)) |- infer(P)
    rule product_right_second : infer(ProductR(O, P, Q)) |- infer(Q)
    rule product_right_comb : infer(ProductR(O, P, Q)), has(P, T, A), has(Q, U, B) |- comb(O, T, U)
    rule product_right_measure : infer(ProductR(O, P, Q)), has(P, T, A), has(Q, U, B) |- measure(Product(O, A, B))
    rule product_right : infer(ProductR(O, P, Q)), has(P, T, A), has(Q, U, B), combined(O, T, U, V), sorted(Product(O, A, B), N) |- has(ProductR(O, P, Q), V, Product(O, A, B))
    rule product_left_premise : infer(ProductL(F, O, A, B, P)) |- infer(P)
    rule product_left_first : infer(ProductL(F, O, A, B, P)) |- vec(A)
    rule product_left_second : infer(ProductL(F, O, A, B, P)) |- vec(B)
    rule product_left_whole : infer(ProductL(F, O, A, B, P)) |- vec(Product(O, A, B))
    rule product_left_comb : infer(ProductL(F, O, A, B, P)), vector(A, T), vector(B, U) |- comb(O, T, U)
    rule product_left_before : infer(ProductL(F, O, A, B, P)), vector(A, T), vector(B, U), combined(O, T, U, V) |- fill(F, V)
    rule product_left_after : infer(ProductL(F, O, A, B, P)), vector(Product(O, A, B), W) |- fill(F, W)
    rule product_left : infer(ProductL(F, O, A, B, P)), has(P, X, C), vector(A, T), vector(B, U), combined(O, T, U, V), filled(F, V, X), vector(Product(O, A, B), W), filled(F, W, Y) |- has(ProductL(F, O, A, B, P), Y, C)
    rule division_right_premise : infer(DivisionR(D, O, X, B, P)) |- infer(P)
    rule division_right_rest : infer(DivisionR(D, O, X, B, P)) |- flat(X)
    rule division_right_argument : infer(DivisionR(D, O, X, B, P)) |- vec(B)
    rule over_right_comb : infer(DivisionR(Right, O, X, B, P)), flattened(X, T), vector(B, U) |- comb(O, T, U)
    rule under_right_comb : infer(DivisionR(Left, O, X, B, P)), flattened(X, T), vector(B, U) |- comb(O, U, T)
    rule division_right_measure : infer(DivisionR(D, O, X, B, P)), has(P, Y, A) |- measure(Divide(D, O, A, B))
    rule over_right : infer(DivisionR(Right, O, X, B, P)), has(P, Y, A), flattened(X, T), vector(B, U), combined(O, T, U, Y), sorted(Divide(Right, O, A, B), N) |- has(DivisionR(Right, O, X, B, P), T, Divide(Right, O, A, B))
    rule under_right : infer(DivisionR(Left, O, X, B, P)), has(P, Y, A), flattened(X, T), vector(B, U), combined(O, U, T, Y), sorted(Divide(Left, O, A, B), N) |- has(DivisionR(Left, O, X, B, P), T, Divide(Left, O, A, B))
    rule division_left_argument : infer(DivisionL(F, D, O, A, P, Q)) |- infer(P)
    rule division_left_body : infer(DivisionL(F, D, O, A, P, Q)) |- infer(Q)
    rule division_left_result : infer(DivisionL(F, D, O, A, P, Q)) |- vec(A)
    rule division_left_before : infer(DivisionL(F, D, O, A, P, Q)), vector(A, T) |- fill(F, T)
    rule division_left_functor : infer(DivisionL(F, D, O, A, P, Q)), has(P, X, B) |- vec(Divide(D, O, A, B))
    rule over_left_comb : infer(DivisionL(F, Right, O, A, P, Q)), has(P, X, B), vector(Divide(Right, O, A, B), V) |- comb(O, V, X)
    rule under_left_comb : infer(DivisionL(F, Left, O, A, P, Q)), has(P, X, B), vector(Divide(Left, O, A, B), V) |- comb(O, X, V)
    rule over_left_after : infer(DivisionL(F, Right, O, A, P, Q)), has(P, X, B), vector(Divide(Right, O, A, B), V), combined(O, V, X, W) |- fill(F, W)
    rule under_left_after : infer(DivisionL(F, Left, O, A, P, Q)), has(P, X, B), vector(Divide(Left, O, A, B), V), combined(O, X, V, W) |- fill(F, W)
    rule over_left : infer(DivisionL(F, Right, O, A, P, Q)), has(P, X, B), has(Q, Y, C), vector(A, T), filled(F, T, Y), vector(Divide(Right, O, A, B), V), combined(O, V, X, W), filled(F, W, Z) |- has(DivisionL(F, Right, O, A, P, Q), Z, C)
    rule under_left : infer(DivisionL(F, Left, O, A, P, Q)), has(P, X, B), has(Q, Y, C), vector(A, T), filled(F, T, Y), vector(Divide(Left, O, A, B), V), combined(O, X, V, W), filled(F, W, Z) |- has(DivisionL(F, Left, O, A, P, Q), Z, C)
    rule cut_argument : infer(Cut(F, P, Q)) |- infer(P)
    rule cut_body : infer(Cut(F, P, Q)) |- infer(Q)
    rule cut_formula : infer(Cut(F, P, Q)), has(P, X, A) |- vec(A)
    rule cut_before : infer(Cut(F, P, Q)), has(P, X, A), vector(A, T) |- fill(F, T)
    rule cut_after : infer(Cut(F, P, Q)), has(P, X, A) |- fill(F, X)
    rule cut : infer(Cut(F, P, Q)), has(P, X, A), has(Q, Y, C), vector(A, T), filled(F, T, Y), filled(F, X, Z) |- has(Cut(F, P, Q), Z, C)
```

## Checking the claimed conclusion

`Checker` is the Boolean deduction that extends `Proofs`. Its request
$\mathsf{verify}(p, X, A)$ asks for the conclusion of $p$ and the tape of $X$,
and $\mathsf{checked}(p, X, A)$ holds when the proof concludes the sequent with
the antecedent $X$ and the goal $A$.

Four queries are exported. `check` asks whether a proof concludes a given
sequent, `accepts` asks only whether it concludes some sequent, and `sort_is`
and `well_sorted` ask about the sort of a formula. Each starts from one request
and [searches for a
certificate](https://quivers.dev/reference/qvr/composable-deductions/#finite-boolean-witnesses)
of the corresponding item, with an item limit of 10,000 and a work limit of
1,000,000, and the deduction's certificate checker replays a certificate that
the search finds before the answer is `Proved`.

If the search exhausts the consequences of the request without finding the
requested item, the answer is `Refuted`. A type whose sort would be negative,
for instance, satisfies no rule of `Sorts`, and the [sort
tests](examples/conformance.qvr.md#sorted-displacement) thus require `Refuted`
for an identity proof over such a type. If the search reaches a limit first,
the answer is `Incomplete`, and a malformed query or a certificate that fails
to replay yields `Rejected`.

The checker accepts cut, so a proof may be assembled from lemmas.
Since cut is admissible in the displacement calculus ([Morrill, Valentín, &
Fadda, 2011](https://doi.org/10.1007/s10849-010-9129-2)), accepting it does not enlarge the set of
sequents derivable in that calculus.

```qvr
export deduction Checker[W = std.semiring.Boolean] : Point -> Point
    extends Proofs
    constructor concludes : Displacement.Proof -> Item
    constructor sortable : Displacement.Formula -> Item
    constructor verify : Displacement.Proof, Displacement.Configuration, Displacement.Formula -> Item
    constructor checked : Displacement.Proof, Displacement.Configuration, Displacement.Formula -> Item
    rule concluded : infer(P), has(P, T, A) |- concludes(P)
    rule well_sorted : measure(A), sorted(A, N) |- sortable(A)
    rule verify_proof : verify(P, X, A) |- infer(P)
    rule verify_antecedent : verify(P, X, A) |- flat(X)
    rule verified : verify(P, X, A), has(P, T, A), flattened(X, T) |- checked(P, X, A)

#! The answer to a question put to the checker.
export family Verdict : Type deriving (Eq, Show)
    constructor Proved : Verdict
    constructor Refuted : Verdict
    constructor Incomplete : Verdict
    constructor Rejected : Verdict

#! Search for the goal from one request, and replay the certificate found.
define derives(request : Checker.Item, goal : Checker.Item) : Verdict !{} =
    let facts = Checker.weighted_cons(request, true, Checker.weighted_nil)
    let found <- Checker.Certificate.search(facts, goal, 10000, 1000000, Checker.SearchOrder.Earliest)
    case found
        Checker.WitnessResult.Proved(certificate) =>
            let replayed <- Checker.Certificate.check(facts, goal, certificate)
            case replayed
                Checker.WitnessResult.Valid =>
                    return Proved
                Checker.WitnessResult.Invalid_certificate(_, _) =>
                    return Rejected
                Checker.WitnessResult.Invalid_query(_) =>
                    return Rejected
                Checker.WitnessResult.Proved(_) =>
                    return Rejected
                Checker.WitnessResult.Refuted =>
                    return Rejected
                Checker.WitnessResult.Incomplete(_) =>
                    return Rejected
        Checker.WitnessResult.Refuted =>
            return Refuted
        Checker.WitnessResult.Incomplete(_) =>
            return Incomplete
        Checker.WitnessResult.Invalid_query(_) =>
            return Rejected
        Checker.WitnessResult.Valid =>
            return Rejected
        Checker.WitnessResult.Invalid_certificate(_, _) =>
            return Rejected

#! Whether the proof concludes the antecedent `x` and the goal `a`.
export define check(p : Displacement.Proof, x : Displacement.Configuration, a : Displacement.Formula) : Verdict !{} =
    let result <- derives(Checker.verify(p, x, a), Checker.checked(p, x, a))
    return result

#! Whether the proof concludes any sequent.
export define accepts(p : Displacement.Proof) : Verdict !{} =
    let result <- derives(Checker.infer(p), Checker.concludes(p))
    return result

#! Whether the formula has the sort `n`.
export define sort_is(a : Displacement.Formula, n : Int) : Verdict !{} =
    let result <- derives(Checker.measure(a), Checker.sorted(a, n))
    return result

#! Whether the formula is well sorted.
export define well_sorted(a : Displacement.Formula) : Verdict !{} =
    let result <- derives(Checker.measure(a), Checker.sortable(a))
    return result
```

## The second separator

Wrapping a category of sort two around $I$ removes one of its two separators.
Either separator can be selected, but selecting a third yields an ill-formed
formula. The first two lines check the second separator and a third, and the
last line checks the axiom that proves $J$ from a bare separator.

```qvr example
let x = Atom("x", 2)
expect sort_is(a=Product(Wrap(2), x, I), n=1) == Proved
expect well_sorted(a=Product(Wrap(3), x, I)) == Refuted
expect check(p=UnitR(J), x=Gap, a=J) == Proved
```

The [first-order checker](first_order.qvr.md) encodes the same discontinuous
dependencies with position arguments in place of separators, as in its
[Dutch verb cluster](examples/first_order.qvr.md#a-dutch-verb-cluster), and the
[labeled calculus](discontinuity.qvr.md) encodes them with string labels.

## References

- Morrill, G., & Valentín, O. (2010). On calculus of displacement. In *Proceedings of the 10th International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+10)* (pp. 45–52). Linguistic Department, Yale University. [aclanthology.org/W10-4406](https://aclanthology.org/W10-4406/)
- Morrill, G., Valentín, O., & Fadda, M. (2011). The displacement calculus. *Journal of Logic, Language and Information*, 20(1), 1–48. [doi:10.1007/s10849-010-9129-2](https://doi.org/10.1007/s10849-010-9129-2)

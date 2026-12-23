---
title: "Normal forms for derivations"
description: "Implements the Eisner normal form and the Hockenmaier and Bisk extensions, for charts and for checking explicit proofs."
---

Composition supplies many derivations of each reading, and a parser should keep one. There are two ways to derive $X$ from the sequence $X/Y$, $Y/Z$, $Z$: compose the first two functors and apply the result to $Z$, or apply $Y/Z$ to $Z$ and then apply $X/Y$ to the resulting $Y$. Both assign the sequence the interpretation $f\ (g\ a)$. For a chain of $n$ such functors followed by their final argument, every binary bracketing is a derivation, and the number of bracketings of $n + 1$ items is the [Catalan number](https://en.wikipedia.org/wiki/Catalan_number)

$$C_n = \frac{1}{n+1}\binom{2n}{n},$$

which grows exponentially in $n$. Since these derivations do not differ in interpretation, the ambiguity among them is often termed *spurious ambiguity*.

A *normal form* selects one derivation from each class of derivations with the same interpretation, so that a parser can discard the others without losing a reading. [Eisner (1996)](https://doi.org/10.3115/981863.981874) shows that, for a grammar with application and composition, a restriction on which constituents can serve as the primary premise of a rule suffices and can be checked locally. This module implements that restriction and its extensions by [Hockenmaier and Bisk (2010)](https://aclanthology.org/C10-1053/) in two forms: (i) the chart signature `NormalForm`, whose items record how each constituent was derived; and (ii) the predicate `allows` on rule histories, which the [proof checker](proof.qvr.md) consults at each step of an explicit derivation.

The module states the restrictions and proves nothing about them. That a policy retains exactly one derivation per class is a result of the cited papers for the grammars they consider, and the checks here cover the finite cases listed under [Local restrictions](#local-restrictions).

## The directional restriction

Of the two derivations above, [Eisner (1996, §4, (7)–(11))](https://doi.org/10.3115/981863.981874) excludes the first, in which the result of a forward composition serves as the primary premise of a forward rule. Stated for both directions, the restriction is as follows.

> A constituent derived by forward composition cannot be the primary premise
> of forward application or forward composition, and a constituent derived
> by backward composition cannot be the primary premise of backward
> application or backward composition.

The restriction thus prefers right-branching derivations for forward chains and left-branching derivations for backward chains. To enforce it, an item of `NormalForm` has a fourth component that records the last rule used to derive the constituent: `fc` and `bc` mark the results of forward and backward composition, respectively, and `ot` marks every other constituent. A lexicon for the signature assigns `ot` to each entry, and the results of application are marked `ot` by the rules.

`NormalForm` extends `categorial.Categorial` with application, harmonic composition and crossed composition at degree one, in both directions. Each rule occurs once for each mark it admits on its primary premise, which gives the twelve rules below, and the mark on the secondary premise is unconstrained. The signature applies the restriction to crossed composition as well as to the harmonic composition that Eisner considers, so the result of ${>}\mathbf{B}_\times$ is marked `fc` and that of ${<}\mathbf{B}_\times$ is marked `bc`.

```qvr
# A forward composition cannot be the primary premise of a forward rule, and
# a backward composition cannot be the primary premise of a backward rule.

import categorial as C

export deduction signature NormalForm
    extends C.Categorial
    atoms ot, fc, bc
    rule fwd_app_ot : span(I, K, Fwd(X, Y), ot), span(K, J, Y, R) |- span(I, J, X, ot)
    rule fwd_app_bc : span(I, K, Fwd(X, Y), bc), span(K, J, Y, R) |- span(I, J, X, ot)
    rule bwd_app_ot : span(I, K, Y, L), span(K, J, Bwd(X, Y), ot) |- span(I, J, X, ot)
    rule bwd_app_fc : span(I, K, Y, L), span(K, J, Bwd(X, Y), fc) |- span(I, J, X, ot)
    rule fwd_comp_ot : span(I, K, Fwd(X, Y), ot), span(K, J, Fwd(Y, Z), R) |- span(I, J, Fwd(X, Z), fc)
    rule fwd_comp_bc : span(I, K, Fwd(X, Y), bc), span(K, J, Fwd(Y, Z), R) |- span(I, J, Fwd(X, Z), fc)
    rule bwd_comp_ot : span(I, K, Bwd(Y, Z), L), span(K, J, Bwd(X, Y), ot) |- span(I, J, Bwd(X, Z), bc)
    rule bwd_comp_fc : span(I, K, Bwd(Y, Z), L), span(K, J, Bwd(X, Y), fc) |- span(I, J, Bwd(X, Z), bc)
    rule fwd_cross_ot : span(I, K, Fwd(X, Y), ot), span(K, J, Bwd(Y, Z), R) |- span(I, J, Bwd(X, Z), fc)
    rule fwd_cross_bc : span(I, K, Fwd(X, Y), bc), span(K, J, Bwd(Y, Z), R) |- span(I, J, Bwd(X, Z), fc)
    rule bwd_cross_ot : span(I, K, Fwd(Y, Z), L), span(K, J, Bwd(X, Y), ot) |- span(I, J, Fwd(X, Z), bc)
    rule bwd_cross_fc : span(I, K, Fwd(Y, Z), L), span(K, J, Bwd(X, Y), fc) |- span(I, J, Fwd(X, Z), bc)

#! The policy `Inert` as a chart: a constituent marked `inert`, the result of
#! a composition of positive degree, is the primary premise of no rule. A
#! lexicon for the signature assigns `active` to each entry.
export deduction signature InertForm
    extends C.Categorial
    atoms active, inert
    rule fwd_app_active : span(I, K, Fwd(X, Y), active), span(K, J, Y, R) |- span(I, J, X, active)
    rule bwd_app_active : span(I, K, Y, L), span(K, J, Bwd(X, Y), active) |- span(I, J, X, active)
    rule fwd_comp_active : span(I, K, Fwd(X, Y), active), span(K, J, Fwd(Y, Z), R) |- span(I, J, Fwd(X, Z), inert)
    rule bwd_comp_active : span(I, K, Bwd(Y, Z), L), span(K, J, Bwd(X, Y), active) |- span(I, J, Bwd(X, Z), inert)
    rule fwd_cross_active : span(I, K, Fwd(X, Y), active), span(K, J, Bwd(Y, Z), R) |- span(I, J, Bwd(X, Z), inert)
    rule bwd_cross_active : span(I, K, Fwd(Y, Z), L), span(K, J, Bwd(X, Y), active) |- span(I, J, Fwd(X, Z), inert)

export index Origin = plain | fcomp | bcomp | fraised | braised | conjoined | opened

#! The policy `BoundedRaising` as a chart with application and composition of
#! degree one, type raising on a marker, ternary coordination, and
#! punctuation. A mark records the history of a constituent: `fcomp` and
#! `bcomp` the two directions of composition, `fraised` and `braised` the two
#! directions of raising, `conjoined` coordination, `opened` an initial mark,
#! and `plain` every other history. A lexicon for the signature assigns
#! `plain` to each entry.
export deduction signature RaisingForm
    extends C.Categorial
    atoms plain, fcomp, bcomp, fraised, braised, conjoined, opened, RaiseRight, RaiseLeft, Conj, Initial, Final
    rule raise_forward_marked[p : Origin] : span(I, J, RaiseRight(X, T), p) |- span(I, J, Fwd(T, Bwd(T, X)), fraised)
    rule raise_backward_marked[p : Origin] : span(I, J, RaiseLeft(X, T), p) |- span(I, J, Bwd(T, Fwd(T, X)), braised)
    rule fwd_app_marked[p : Origin] : span(I, K, Fwd(X, Y), p), span(K, J, Y, R) |- span(I, J, X, plain)
    rule bwd_app_marked[p : Origin] : span(I, K, Y, L), span(K, J, Bwd(X, Y), p) |- span(I, J, X, plain)
    rule fwd_comp_marked[n : Nat, p : Origin, s : Origin, e : C.Dir] : span(I, K, Fwd(X, Y), p), span(K, J, Y |e Z ... n, s) |- span(I, J, X |e Z ... n, fcomp)
    rule bwd_comp_marked[n : Nat, p : Origin, s : Origin, e : C.Dir] : span(I, K, Y |e Z ... n, s), span(K, J, Bwd(X, Y), p) |- span(I, J, X |e Z ... n, bcomp)
    rule coordinate_marked : span(I, K, X, L), span(K, M, Conj, Q), span(M, J, X, R) |- span(I, J, X, conjoined)
    rule initial_marked : span(I, K, Initial, Q), span(K, J, X, R) |- span(I, J, X, opened)
    rule final_marked[p : Origin] : span(I, K, X, p), span(K, J, Final, Q) |- span(I, J, X, plain)
    rules raise_forward_marked[p in {plain, fcomp, bcomp, fraised, braised, opened}], raise_backward_marked[p in {plain, fcomp, bcomp, fraised, braised, opened}]
    rules fwd_app_marked[p in {plain, bcomp, braised, conjoined, opened}], bwd_app_marked[p in {plain, fcomp, fraised, conjoined, opened}]
    rules fwd_comp_marked[n == 1, p in {plain, bcomp, fraised, braised, conjoined, opened}, s in {plain, fcomp, bcomp, fraised, conjoined, opened}]
    rules bwd_comp_marked[n == 1, p in {plain, fcomp, fraised, braised, conjoined, opened}, s in {plain, fcomp, bcomp, braised, conjoined, opened}]
    rules final_marked[p in {plain, fcomp, bcomp, fraised, braised, conjoined}]
```

## Tracking degree and origin

The three marks suffice when composition is unbounded in degree or limited to degree one. When a grammar bounds the degree at some $k > 1$, whether a functor can serve as the primary premise may depend on the degree of the preceding step as well as its direction. And once a grammar admits type raising, a category does not determine its own origin. A lexical entry and the result of raising can both have the category $T/(T\backslash X)$, for instance, though only the latter is subject to the constraints on raised categories.

A `History` thus records, for one constituent, the last rule used to derive it together with that rule's direction and degree. `Lexical` marks a lexical entry. `B(d, n)` marks a composition of degree $n$ in direction $d$, with application as the case $n = 0$. `Substituted(d)` and `Distributed(d, n)` mark the results of $\mathbf{S}$ and of D, `Raised(d)` and `Punctuated(d)` those of the unary rules, `Coordinated` that of coordination, and `Changed` that of a type change supplied to the proof checker. The same family describes the step being attempted, so the [proof checker](licensing.qvr.md#the-four-conditions) passes three histories to the predicate of the next section: the step and the histories of its two premises.

For a history $h$ and a direction $d$, let

$$\deg_d(h) = n \text{ if } h = \mathbf{B}^n_d, \qquad \deg_d(h) = 0 \text{ otherwise,}$$

so that $\deg_d(h) > 0$ just in case the constituent was derived by a composition of positive degree in direction $d$. The unexported function `degree` computes $\deg_d$. A second unexported function, `active`, is false of the result of substitution, of D, and of a composition of positive degree in either direction, and true of every other history.

A `Policy` selects which restrictions `allows` imposes. Both families derive `Eq` and `Show`.

```qvr
#! Record the last rule used to derive the category. A lexical quantifier can
#! have the shape of a raised expression without having undergone raising.
export family History : Type deriving (Eq, Show)
    constructor Lexical : History
    constructor B : C.Direction * Int -> History
    constructor Substituted : C.Direction -> History
    constructor Distributed : C.Direction * Int -> History
    constructor Raised : C.Direction -> History
    constructor Coordinated : History
    constructor Changed : History
    constructor Punctuated : C.Direction -> History

#! The bounded policies distinguish degrees of composition. Inert bars the
#! result of any positive-degree B, S, or D step from serving as the next
#! primary functor.
export family Policy : Type deriving (Eq, Show)
    constructor All : Policy
    constructor Eisner : Policy
    constructor Bounded : Policy
    constructor BoundedRaising : Policy
    constructor Inert : Policy

define degree(h : History, d : C.Direction) : Int !{} =
    case h
        B(side, n) =>
            let same <- C.Direction.eq(side, d)
            return select(same, n, 0)
        _ =>
            return 0

define active(h : History) : Bool !{} =
    case h
        B(_, n) =>
            return n == 0
        Substituted(_) =>
            return false
        Distributed(_, _) =>
            return false
        _ =>
            return true
```

## Local restrictions

The grammar determines the degree bound independently of the policy for selecting a normal form. In the statements below, $h_1$ and $h_2$ are the histories of the primary and secondary premises, and the step being attempted is a composition $\mathbf{B}^n_d$ unless stated otherwise. `allows(policy, step, primary, secondary)` takes the primary premise before the secondary one even when the primary occurs on the right, and for a unary step it consults only `primary`. Its type gives it no effects, so a call cannot fail, and the type checker establishes nothing further about it. Every policy rejects a composition of negative degree and a D step of degree less than one.

`All` accepts every other step. `Eisner` imposes the directional restriction, $\deg_d(h_1) = 0$, and its extension to substitution in (18) of Eisner (1996), which requires $\deg_d(h_1) < 2$ of the primary premise of $\mathbf{S}_d$. It accepts every step that is neither a composition nor a substitution.

`Bounded` distinguishes previous steps by degree, implementing constraints 1–3 of [Hockenmaier and Bisk (2010, §4.1)](https://aclanthology.org/C10-1053/). It constrains compositions only, and it rejects one if any of the following holds:

1. $\deg_d(h_1) > 0$ and $n \le 1$, that is, the result of a composition is the primary premise of application or of composition at degree one;
2. $\deg_d(h_1) = 1$, that is, the result of a composition at degree one is the primary premise of any step in the same direction; or
3. $\deg_d(h_2) > 1$ and $n > \deg_d(h_2)$, that is, the result of a composition at degree $m > 1$ is the secondary premise of a composition at a higher degree.

The first two conditions together reduce to the directional restriction when every composition has degree one. They differ from it in allowing the result of $\mathbf{B}^m_d$ with $m > 1$ to be the primary premise of $\mathbf{B}^n_d$ with $n > 1$, which a degree bound can make the only derivation available.

For grammars with type raising, `BoundedRaising` adds constraints 4–6 of Hockenmaier and Bisk (2010, §4.2) and the restriction in their §2 on crossing into an argument raised in the opposite direction. In addition to the three conditions above, it rejects (i) application whose primary premise was raised in the direction of the rule; (ii) a composition whose primary premise was raised in its direction and whose secondary premise results from a composition of higher degree in the opposite direction; (iii) a composition at degree one whose secondary premise was raised in the opposite direction; and (iv) raising the result of a coordination. It also fixes the relative order in which initial and final punctuation attach, by rejecting the step `Punctuated(C.Right)`, which attaches a final mark, on a constituent whose history is `Punctuated(C.Left)`, that is, one to which an initial mark has just attached.

Under `Inert`, a constituent whose history is not `active` cannot serve as the primary premise of application, composition, substitution, or D. The implementation checks only the rule most recently applied to the premise, which gives the local effect of the restriction that [Hoyt and Baldridge (2008, §§4.2–4.3, (43)–(46), (54)–(57))](https://aclanthology.org/P08-1038/) state on the type-logical proof. The inert status of a [slash in O-CCG](openccg.qvr.md) is a separate property of the category.

The two examples attached to `allows` below run as tests and check fourteen calls. The first separates `Eisner` from `Bounded` on a $\mathbf{B}^2$ step whose primary premise results from $\mathbf{B}^2$, checks each of the three `Bounded` conditions on one history, and checks the bound on substitution under `Eisner` at degrees one and two. The second checks rejections (i) through (iv) of `BoundedRaising` against one accepted application of a lexical functor, and one rejection under `Inert` after D. No test in this module covers the punctuation order, the two rejections shared by every policy, or `Inert` after substitution or composition.

```qvr
#! Pass the primary premise first, even when it occurs on the right.
#! example "bounded and unbounded histories separate":
#!     expect not allows(Eisner, B(C.Right, 2), B(C.Right, 2), Lexical)
#!     expect allows(Bounded, B(C.Right, 2), B(C.Right, 2), Lexical)
#!     expect not allows(Bounded, B(C.Left, 3), Lexical, B(C.Left, 2))
#!     expect allows(Bounded, B(C.Left, 2), Lexical, B(C.Left, 3))
#!     expect not allows(Bounded, B(C.Left, 2), B(C.Left, 1), Lexical)
#!     expect not allows(Bounded, B(C.Left, 0), B(C.Left, 2), Lexical)
#!     expect allows(Eisner, Substituted(C.Right), B(C.Right, 1), Lexical)
#!     expect not allows(Eisner, Substituted(C.Right), B(C.Right, 2), Lexical)
#! example "grammatical raising is distinct from a lexical category":
#!     expect not allows(BoundedRaising, B(C.Right, 0), Raised(C.Right), Lexical)
#!     expect allows(BoundedRaising, B(C.Right, 0), Lexical, Lexical)
#!     expect not allows(BoundedRaising, B(C.Right, 1), Raised(C.Right), B(C.Left, 2))
#!     expect not allows(BoundedRaising, B(C.Right, 1), Lexical, Raised(C.Left))
#!     expect not allows(BoundedRaising, Raised(C.Left), Coordinated, Lexical)
#!     expect not allows(Inert, B(C.Left, 0), Distributed(C.Right, 1), Lexical)
export define allows(policy : Policy, step : History, primary : History, secondary : History) : Bool !{} =
    case (policy, step)
        (_, B(_, n)) if n < 0 =>
            return false
        (_, Distributed(_, n)) if n < 1 =>
            return false
        (All, _) =>
            return true
        (Inert, B(_, _)) =>
            active(primary)
        (Inert, Distributed(_, _)) =>
            active(primary)
        (Inert, Substituted(_)) =>
            active(primary)
        (Eisner, B(d, _)) =>
            let n <- degree(primary, d)
            return n == 0
        (Eisner, Substituted(d)) =>
            let n <- degree(primary, d)
            return n < 2
        (BoundedRaising, Raised(_)) =>
            let conjoined <- History.eq(primary, Coordinated)
            return not conjoined
        (BoundedRaising, Punctuated(C.Right)) =>
            let initial <- History.eq(primary, Punctuated(C.Left))
            return not initial
        (_, B(d, n)) =>
            let first <- degree(primary, d)
            let second <- degree(secondary, d)
            let banned = (first > 0 && n <= 1) || first == 1 || (second > 1 && n > second)
            let raising <- Policy.eq(policy, BoundedRaising)
            if raising then
                let raised <- History.eq(primary, Raised(d))
                case secondary
                    B(other, m) =>
                        let same <- C.Direction.eq(d, other)
                        return not (banned || (raised && (n == 0 || (not same && m > n))))
                    Raised(other) =>
                        let same <- C.Direction.eq(d, other)
                        return not (banned || (raised && n == 0) || (not same && n == 1))
                    _ =>
                        return not (banned || (raised && n == 0))
            else
                return not banned
        _ =>
            return true
```

The histories defined here label the nodes of the trees that the [proof inspector](inspection.qvr.md#inspecting-a-proof) returns. To test whether two particular derivations fall in the same equivalence class, compare their skeletons with the [dependency analysis](analysis.qvr.md#equivalent-derivations).

The degree-one chart above does not settle what a normal form should do when the degree of composition is bounded. The [bounded normal forms](bounded_normal_form.qvr.md) compare two answers at bound two.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)

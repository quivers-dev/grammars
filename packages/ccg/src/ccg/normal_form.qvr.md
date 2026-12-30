---
title: "Normal forms for derivations"
description: "Implements the Eisner normal form and the Hockenmaier and Bisk extensions as chart signatures."
---

Composition can give a single reading several derivations, and a parser should keep one of them. There are two ways to derive $X$ from the sequence $X/Y$, $Y/Z$, $Z$: compose the first two functors and apply the result to $Z$, or apply $Y/Z$ to $Z$ and then apply $X/Y$ to the resulting $Y$. Both assign the sequence the interpretation $f\ (g\ a)$. For a chain of $n$ such functors followed by their final argument, every binary bracketing is a derivation, and the number of bracketings of $n + 1$ items is the [Catalan number](https://en.wikipedia.org/wiki/Catalan_number)

$$C_n = \frac{1}{n+1}\binom{2n}{n},$$

which grows exponentially in $n$. Since these derivations do not differ in interpretation, the ambiguity among them is often termed *spurious ambiguity*.

A *normal form* selects one derivation from each class of derivations with the same interpretation, so that a parser can discard the others without losing a reading. [Eisner (1996)](https://doi.org/10.3115/981863.981874) shows that, for a grammar with application and composition, a restriction on which constituents can serve as the primary premise of a rule suffices and can be checked locally. This module implements that restriction and its extensions by [Hockenmaier and Bisk (2010)](https://aclanthology.org/C10-1053/) as chart signatures whose items record how each constituent was derived.

The module states the restrictions and proves nothing about them. That a policy retains exactly one derivation per class is a result of the cited papers for the grammars they consider, and the checks here cover the finite cases listed under [Local restrictions](#local-restrictions).

## The directional restriction

Of the two derivations above, [Eisner (1996, §4, (7)–(10))](https://doi.org/10.3115/981863.981874) excludes the first, in which the result of a forward composition serves as the primary premise of a forward rule. Stated for both directions, the restriction is as follows.

> A constituent derived by forward composition cannot be the primary premise
> of forward application or forward composition, and a constituent derived
> by backward composition cannot be the primary premise of backward
> application or backward composition.

The restriction thus prefers right-branching derivations for forward chains and left-branching derivations for backward chains. To enforce it, an item of `NormalForm` has a fourth component that records the last rule used to derive the constituent: `fc` and `bc` mark the results of forward and backward composition, respectively, and `ot` marks every other constituent. A lexicon for the signature assigns `ot` to each entry, and the results of application are marked `ot` by the rules.

`NormalForm` extends `categorial.Categorial` with application, harmonic composition and crossed composition at degree one, in both directions. Each rule occurs once for each mark it admits on its primary premise, which gives the twelve rules below, and the mark on the secondary premise is unconstrained. The signature applies the restriction to crossed composition as well as to harmonic composition, as Eisner's (7) does, so the result of ${>}\mathbf{B}_\times$ is marked `fc` and that of ${<}\mathbf{B}_\times$ is marked `bc`.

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

#! A constituent marked `inert`, the result of a composition of positive
#! degree, is the primary premise of no rule. A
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

#! The restrictions on raised, coordinated and punctuated premises as a chart
#! with application and composition of degree one, type raising on a marker, ternary coordination, and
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

A mark on each item records the origin that a restriction consults. In `NormalForm` the marks `ot`, `fc` and `bc` record the direction of the composition that derived a constituent. The [bounded normal forms](bounded_normal_form.qvr.md) add marks for its degree, and `RaisingForm` records, as a value of the index `Origin`, whether a constituent results from composition, raising in either direction, coordination or an initial mark. A lexicon for each signature assigns the unmarked value to every entry, so a lexical category of the shape $T/(T\backslash X)$ is distinguished from the result of raising.

## Local restrictions

The grammar determines the degree bound independently of the normal form. In the statements below, the step being attempted is a composition $\mathbf{B}^n_d$ unless stated otherwise, and $\deg_d$ of a premise is the degree of the composition in direction $d$ that derived it, or zero.

`NormalForm` imposes the directional restriction, $\deg_d = 0$ of the primary premise. Eisner (1996, (18)) extends it to substitution, requiring $\deg_d < 2$ of the primary premise of $\mathbf{S}_d$. No signature of this module states that extension.

[`BoundedThree`](bounded_normal_form.qvr.md#comparing-charts) distinguishes previous steps by degree, implementing constraints 1–3 of [Hockenmaier and Bisk (2010, §4.1)](https://aclanthology.org/C10-1053/) at bound three. It rejects a composition if any of the following holds:

1. the primary premise has $\deg_d > 0$ and $n \le 1$, that is, the result of a composition is the primary premise of application or of composition at degree one;
2. the primary premise has $\deg_d = 1$, that is, the result of a composition at degree one is the primary premise of any step in the same direction; or
3. the secondary premise has $\deg_d = m > 1$ and $n > m$, that is, the result of a composition at degree $m > 1$ is the secondary premise of a composition at a higher degree.

The first two conditions together reduce to the directional restriction when every composition has degree one. They differ from it in allowing the result of $\mathbf{B}^m_d$ with $m > 1$ to be the primary premise of $\mathbf{B}^n_d$ with $n > 1$, which a degree bound can make the only derivation available.

For grammars with type raising, `RaisingForm` states constraints 5 and 6 of Hockenmaier and Bisk (2010, §4.2) and the restriction in their §2 on crossing into an argument raised in the opposite direction, at degree one. Their constraint 4 applies only when the secondary premise is the result of a composition of higher degree than the step itself, and so it has no instance in a chart whose compositions all have degree one. The signature rejects (i) application whose primary premise was raised in the direction of the rule; (ii) a composition at degree one whose secondary premise was raised in the opposite direction; and (iii) raising the result of a coordination. It also fixes the relative order in which initial and final punctuation attach, by giving no rule that attaches a final mark to a constituent marked `opened`, that is, one to which an initial mark has just attached.

Under `InertForm`, a constituent derived by a composition of positive degree cannot serve as the primary premise of application or composition. The signature checks only the rule most recently applied to the premise, which gives the local effect of the restriction as [Hoyt and Baldridge (2008, §4.2, (43)–(44))](https://aclanthology.org/P08-1038/) restate it, with composition returning a functor whose slash is inert. Their §4.3 derives the same restriction from a type-logical basis for the rules. The inert status of a [slash in O-CCG](openccg.qvr.md) is a separate property of the category.

The [extension examples](examples/extensions.qvr.md) check these signatures on particular lexicons, and the [derivation tests](examples/derivations.qvr.md#distinguishing-a-lexical-entry-from-a-derived-category) check one refusal of `RaisingForm`.

To test whether two particular derivations fall in the same equivalence class, compare their skeletons with the [dependency analysis](analysis.qvr.md#equivalent-derivations).

The degree-one chart above does not settle what a normal form should do when the degree of composition is bounded. The [bounded normal forms](bounded_normal_form.qvr.md) compare two answers at bound two.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)

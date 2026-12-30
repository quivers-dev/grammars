---
title: "Normal forms under a degree bound"
description: "Compares two chart normal forms for composition bounded at degree two, which differ on whether a degree-two composition may feed another."
---

A normal form may fail to retain a derivation of every reading once the grammar bounds the degree of composition. The [directional restriction](normal_form.qvr.md#the-directional-restriction) excludes a derivation on the assumption that an equivalent one survives. This module gives two chart signatures over the same degree-two rules that answer the question differently, so that a grammar can run both on one lexicon.

## Comparing charts

A potential worry about the directional restriction is that it presupposes the excluded derivation has an admissible counterpart. While this holds when the degree of composition is unbounded, a degree bound can remove the counterpart. Suppose the maximum degree is two, and consider three expressions for which one bracketing requires two consecutive compositions of degree two and the other requires a composition of degree three. Excluding the first bracketing would then eliminate the only available derivation.

Both signatures extend `DegreeTwo`, which adds to [`NormalForm`](normal_form.qvr.md#the-directional-restriction) the marks `fc2` and `bc2` and a forward and a backward composition of degree two over two transferred slashes of independent directions. `DegreeTwo` declares these two rules without instantiating them: the parameter `p` ranges over the mark of the primary premise and `q` over the mark of the result, and each extension selects the pairs it admits. The index `Tag` lists the five marks.

`GeneralizedNormalForm` records only the direction of a composition. It admits a degree-two step when the primary premise is marked `ot` or with the composition mark of the opposite direction, and it marks the result `fc` or `bc`. It also declares compositions of degree three under the same condition, so a grammar that bounds the degree at two extends `GeneralizedNormalForm[n <= 2]`. `BoundedTwo` has no rule of degree three. It marks the result of a degree-two composition `fc2` or `bc2`, admits a constituent so marked as the primary premise of another degree-two composition in either direction, and adds rules that let a constituent marked `bc2` or `fc2` serve as the primary premise of application and of composition at degree one, but only in the direction opposite to that of the composition that derived it. The derivation described above thus survives in `BoundedTwo` and not in `GeneralizedNormalForm[n <= 2]`.

[Eisner (1996, §5)](https://doi.org/10.3115/981863.981874) proposes a parser for restricted grammars that groups derivations into equivalence classes directly. `BoundedTwo` does less, in that it checks only the rule history of the primary premise, which at this bound amounts to the first two conditions of [`BoundedThree`](normal_form.qvr.md#local-restrictions), since the third requires a composition of degree three or more.

The [extension example](examples/extensions.qvr.md#changing-the-normal-form-at-a-fixed-degree-bound) checks one sequence of four words on which the two charts disagree: the chart extending `GeneralizedNormalForm[n <= 2]` finds no derivation and the chart extending `BoundedTwo` finds one. That check supports the claim for that sequence. Neither signature is shown here to retain exactly one derivation per equivalence class in general.

```qvr
import categorial as C
import ccg.normal_form as N

# The same degree-two rules yield the same category under both policies,
# though the policies associate different histories with it.
export index Tag = ot | fc | bc | fc2 | bc2

export deduction signature DegreeTwo
    extends N.NormalForm
    atoms fc2, bc2
    rule forward_two[n : Nat, p : Tag, q : Tag, e : C.Dir, f : C.Dir] : span(I, K, Fwd(X, Y), p), span(K, J, f(e(Y, U), V), R) |- span(I, J, f(e(X, U), V), q)
    rule backward_two[n : Nat, p : Tag, q : Tag, e : C.Dir, f : C.Dir] : span(I, K, f(e(Y, U), V), L), span(K, J, Bwd(X, Y), p) |- span(I, J, f(e(X, U), V), q)

#! Apply the directional restriction to mixed spines of degrees two and three
#! as well as to the homogeneous cases.
export deduction signature GeneralizedNormalForm
    extends DegreeTwo
    rules forward_two[n == 2, p in {ot, bc}, q in {fc}], backward_two[n == 2, p in {ot, fc}, q in {bc}]
    rule forward_three[n : Nat, p : Tag, e : C.Dir, f : C.Dir, g : C.Dir] : span(I, K, Fwd(X, Y), p), span(K, J, g(f(e(Y, U), V), W), R) |- span(I, J, g(f(e(X, U), V), W), fc)
    rule backward_three[n : Nat, p : Tag, e : C.Dir, f : C.Dir, g : C.Dir] : span(I, K, g(f(e(Y, U), V), W), L), span(K, J, Bwd(X, Y), p) |- span(I, J, g(f(e(X, U), V), W), bc)
    rules forward_three[n == 3, p in {ot, bc}], backward_three[n == 3, p in {ot, fc}]

#! At bound two, the result of B² can serve as the primary premise of another
#! B² in the same direction, but it cannot do so for application or B¹ in
#! that direction.
export deduction signature BoundedTwo
    extends DegreeTwo
    rules forward_two[n == 2, p in {ot, bc, fc2, bc2}, q in {fc2}], backward_two[n == 2, p in {ot, fc, bc2, fc2}, q in {bc2}]
    rule forward_after_two[n : Nat, e : C.Dir] : span(I, K, Fwd(X, Y), bc2), span(K, J, Y |e Z ... n, R) |- span(I, J, X |e Z ... n, fc)
    rule backward_after_two[n : Nat, e : C.Dir] : span(I, K, Y |e Z ... n, L), span(K, J, Bwd(X, Y), fc2) |- span(I, J, X |e Z ... n, bc)
    rules forward_after_two[n == 1], backward_after_two[n == 1]
    rule forward_after_two_apply : span(I, K, Fwd(X, Y), bc2), span(K, J, Y, R) |- span(I, J, X, ot)
    rule backward_after_two_apply : span(I, K, Y, L), span(K, J, Bwd(X, Y), fc2) |- span(I, J, X, ot)

export index Degree = ot | fc | bc | fc2 | bc2 | fc3 | bc3

#! The three bounded conditions of `ccg.normal_form` as a chart at bound
#! three. A mark records the
#! direction and degree of the composition that derived a constituent. The
#! result of a composition of positive degree in a direction is the primary
#! premise of no application or degree-one composition in that direction, the
#! result of a degree-one composition is the primary premise of no step in its
#! direction, and the result of a degree-two composition is the secondary
#! premise of no degree-three composition in its direction. The rules of
#! `N.NormalForm` cover the primary premises marked `ot`, `fc` and `bc` at
#! degrees zero and one.
export deduction signature BoundedThree
    extends DegreeTwo
    atoms fc3, bc3
    rule forward_apply_after[p : Degree] : span(I, K, Fwd(X, Y), p), span(K, J, Y, R) |- span(I, J, X, ot)
    rule backward_apply_after[p : Degree] : span(I, K, Y, L), span(K, J, Bwd(X, Y), p) |- span(I, J, X, ot)
    rule forward_one_after[n : Nat, p : Degree, e : C.Dir] : span(I, K, Fwd(X, Y), p), span(K, J, Y |e Z ... n, R) |- span(I, J, X |e Z ... n, fc)
    rule backward_one_after[n : Nat, p : Degree, e : C.Dir] : span(I, K, Y |e Z ... n, L), span(K, J, Bwd(X, Y), p) |- span(I, J, X |e Z ... n, bc)
    rule forward_two_of_three[n : Nat, p : Degree, e : C.Dir, f : C.Dir] : span(I, K, Fwd(X, Y), p), span(K, J, f(e(Y, U), V), R) |- span(I, J, f(e(X, U), V), fc2)
    rule backward_two_of_three[n : Nat, p : Degree, e : C.Dir, f : C.Dir] : span(I, K, f(e(Y, U), V), L), span(K, J, Bwd(X, Y), p) |- span(I, J, f(e(X, U), V), bc2)
    rule forward_three_of_three[n : Nat, p : Degree, s : Degree, e : C.Dir, f : C.Dir, g : C.Dir] : span(I, K, Fwd(X, Y), p), span(K, J, g(f(e(Y, U), V), W), s) |- span(I, J, g(f(e(X, U), V), W), fc3)
    rule backward_three_of_three[n : Nat, p : Degree, s : Degree, e : C.Dir, f : C.Dir, g : C.Dir] : span(I, K, g(f(e(Y, U), V), W), s), span(K, J, Bwd(X, Y), p) |- span(I, J, g(f(e(X, U), V), W), bc3)
    rules forward_apply_after[p in {bc2, bc3}], backward_apply_after[p in {fc2, fc3}]
    rules forward_one_after[n == 1, p in {bc2, bc3}], backward_one_after[n == 1, p in {fc2, fc3}]
    rules forward_two_of_three[n == 2, p in {ot, bc, fc2, bc2, fc3, bc3}], backward_two_of_three[n == 2, p in {ot, fc, bc2, fc2, bc3, fc3}]
    rules forward_three_of_three[n == 3, p in {ot, bc, fc2, bc2, fc3, bc3}, s in {ot, fc, bc, bc2, fc3, bc3}], backward_three_of_three[n == 3, p in {ot, fc, bc2, fc2, bc3, fc3}, s in {ot, fc, bc, fc2, bc3, fc3}]
```

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)

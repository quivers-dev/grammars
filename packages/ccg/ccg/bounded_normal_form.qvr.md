---
title: "Normal forms under a degree bound"
description: "Compares two chart normal forms for composition bounded at degree two, which differ on whether a degree-two composition may feed another."
---

The [directional restriction](normal_form.qvr.md#the-directional-restriction)
excludes a derivation on the assumption that an equivalent one survives.
This module asks what happens to that assumption when the degree of
composition is bounded, and gives two chart signatures that answer
differently.

## Comparing charts

A potential worry about the directional restriction is that it presupposes
the excluded derivation has an admissible counterpart. While this holds
when the degree of composition is unbounded, a degree bound can remove the
counterpart. Suppose the maximum degree is two, and consider three
expressions for which one bracketing requires two consecutive compositions
of degree two and the other requires a composition of degree three.
Excluding the first bracketing would then eliminate the only available
derivation.

Both chart grammars below bound the degree at two. To retain the derivation just
described, `BoundedTwo` distinguishes degrees one and two with the marks `fc2`
and `bc2`, where `GeneralizedNormalForm` records only the direction. The
[extension
example](examples/extensions.qvr.md#changing-the-normal-form-at-a-fixed-degree-bound)
gives a sequence on which the two charts disagree.

[Eisner (1996, §5)](https://doi.org/10.3115/981863.981874) proposes a parser
for restricted grammars that groups derivations into equivalence classes
directly. `BoundedTwo` is more modest. It checks only the rule history of
the primary premise, which at this bound amounts to the first two conditions
of [`Bounded`](normal_form.qvr.md#local-restrictions), since the third requires a composition of degree three or
more.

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
```

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)

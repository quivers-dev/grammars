---
title: "Slash modalities"
description: "Provides the four slash modes of Baldridge and Kruijff, with application, composition, substitution, D, and raising relativized to them."
---

A lexicon needs a way to say which of its slashes take part in composition. A grammar that admits crossed composition for one construction admits it for every category that fits the rule. English appears to need backward crossed composition for heavy noun phrase shift, for instance, but the unrestricted rule also derives orders that English does not allow. One response is to restrict the rule in the grammar, at the cost of a rule inventory that differs from language to language. [Baldridge and Kruijff (2003)](https://doi.org/10.3115/1067807.1067836) instead place the restriction in the lexicon: each slash bears a *modality* that states which rules it may take part in, so that the rules themselves can be the same for every grammar.

This module defines the four modalities of that proposal and the rules relativized to them: application, composition at degrees one and two, substitution, the D combinator and type raising. The signatures extend `SortedModalities` from [`categorial`](../../../categorial/src/categorial.qvr.md), which defines the constructors `ModeFwd(p, X, Y)` and `ModeBwd(p, X, Y)` for a slash of mode `p`. Each signature is a set of rule declarations and their licensed instances. The [combinator tests](examples/combinators.qvr.md#testing-permissions-on-the-two-premises) check the instances in a chart.

## The four modes

Composition involves two structural capabilities: reassociating a sequence of functors, which harmonic composition requires, and permuting it, which crossed composition requires. A mode grants a subset of the two. Write $\mathcal{L}(p)$ for the set of rule types that a slash of mode $p$ licenses in addition to application. Then

$$\mathcal{L}(\star) = \emptyset, \qquad \mathcal{L}(\diamond) = \lbrace \text{harmonic} \rbrace, \qquad \mathcal{L}(\times) = \lbrace \text{crossed} \rbrace, \qquad \mathcal{L}(\cdot) = \lbrace \text{harmonic}, \text{crossed} \rbrace.$$

The signatures call the four `Star`, `Harmonic`, `Crossed` and `Free`. Ordered by inclusion of their license sets, they form the hierarchy of [Baldridge and Kruijff (2003, §4)](https://doi.org/10.3115/1067807.1067836), which the diagram below draws with $\star$, the most restrictive mode, at the top and $\cdot$, the most permissive, at the bottom.

```mermaid
graph TD
    star["Star: application only"] --> harmonic["Harmonic: adds harmonic composition"]
    star --> crossed["Crossed: adds crossed composition"]
    harmonic --> free["Free: adds both"]
    crossed --> free
```

All four modes admit application. A rule of type $k$ applies to a primary slash of mode $p$ and a participating secondary slash of mode $q$ just in case $k \in \mathcal{L}(p) \cap \mathcal{L}(q)$. Thus even if the primary slash is free, a star on the participating slash of the secondary functor blocks composition. When both slashes license the rule, the resulting slash bears the mode of the rule itself, as in the modalized composition rules of [Baldridge and Kruijff (2003, §4)](https://doi.org/10.3115/1067807.1067836), so that composing two free slashes harmonically yields a harmonic slash:

$$\frac{X/_{p} Y \qquad Y/_{q} Z}{X/_{\diamond} Z}\ {>}\mathbf{B} \quad p, q \in \lbrace \diamond, \cdot \rbrace \qquad\qquad \frac{X/_{p} Y \qquad Y\backslash_{q} Z}{X\backslash_{\times} Z}\ {>}\mathbf{B}_\times \quad p, q \in \lbrace \times, \cdot \rbrace$$

The backward rules are symmetric. The [combinator tests](examples/combinators.qvr.md#testing-permissions-on-the-two-premises) vary the mode on one premise and check the mode on the result.

`Inventory` extends `SortedModalities` with the four modes as atoms of the sort `Mode`, and the index `Permission` ranges over their names, so that a rule schema can be instantiated at a set of modes. `ModalReified` derives a quotation for a grammar that extends it, which reads an item as a category of [`categorial.category`](../../../categorial/src/categorial/category.qvr.md) and each of the four modes as a restriction on a slash.

`ModalApplication` has one instance of each direction per mode, and `ModalComposition` adds the four degree-one rules. A slash whose mode is not one of the four matches no instance, and so it does not license even application.

```qvr
# Even when both slashes are free, the resulting slash bears the mode of the
# rule that combined them.

import categorial as C
import categorial.category as K

export index Permission = Star | Harmonic | Crossed | Free

export deduction signature Inventory
    extends C.SortedModalities
    atoms Star, Harmonic, Crossed, Free : Mode

#! The labels that name the four atoms of Inventory.
export meta define mode_labels() : Seq[String] !{} =
    return SeqCons("Star", SeqCons("Harmonic", SeqCons("Crossed", SeqCons("Free", SeqNil))))

meta define modal_quote : Morph !{} =
    let labels <- mode_labels()
    let restrictions <- C.modes("Inventory", labels)
    C.sorted_quote(restrictions)

#! Quote categories and the four modes that mark their slashes.
export deduction signature ModalReified deriving (Quote[K.Category, K.Mode via modal_quote])
    extends Inventory

export deduction signature ModalApplication
    extends Inventory
    rule forward[p : Permission] : span(I, K, ModeFwd(p, X, Y)), span(K, J, Y) |- span(I, J, X)
    rule backward[p : Permission] : span(I, K, Y), span(K, J, ModeBwd(p, X, Y)) |- span(I, J, X)
    rules forward[p in Permission], backward[p in Permission]

export deduction signature ModalComposition
    extends ModalApplication
    rule forward_harmonic[p : Permission, q : Permission] : span(I, K, ModeFwd(p, X, Y)), span(K, J, ModeFwd(q, Y, Z)) |- span(I, J, ModeFwd(Harmonic, X, Z))
    rule forward_crossed[p : Permission, q : Permission] : span(I, K, ModeFwd(p, X, Y)), span(K, J, ModeBwd(q, Y, Z)) |- span(I, J, ModeBwd(Crossed, X, Z))
    rule backward_harmonic[p : Permission, q : Permission] : span(I, K, ModeBwd(q, Y, Z)), span(K, J, ModeBwd(p, X, Y)) |- span(I, J, ModeBwd(Harmonic, X, Z))
    rule backward_crossed[p : Permission, q : Permission] : span(I, K, ModeFwd(q, Y, Z)), span(K, J, ModeBwd(p, X, Y)) |- span(I, J, ModeFwd(Crossed, X, Z))
    rules forward_harmonic[p in {Harmonic, Free}, q in {Harmonic, Free}], backward_harmonic[p in {Harmonic, Free}, q in {Harmonic, Free}]
    rules forward_crossed[p in {Crossed, Free}, q in {Crossed, Free}], backward_crossed[p in {Crossed, Free}, q in {Crossed, Free}]
```

## Generalized composition

In a composition of degree two, the secondary functor $(Y|_{q} Z)|_{m} W$ has two slashes that could bear on which rule applies. `ModalGeneralized` checks the inner one, which is adjacent to the category $Y$ that the primary seeks, and preserves the direction and mode of the outer one ([Kuhlmann, Koller, & Satta, 2010, §4.1, Figure 4](https://aclanthology.org/P10-1055/)):

$$\frac{X/_{p} Y \qquad (Y|_{q} Z)|_{m} W}{(X|_{k} Z)|_{m} W} \qquad k \in \mathcal{L}(p) \cap \mathcal{L}(q),$$

where $k$ is harmonic if the inner slash points forward and crossed if it points backward, and the inner slash of the result bears the corresponding mode. The backward rule is the mirror image. The mode $m$ is unconstrained, so a star on the outer slash survives the composition.

A composition whose transferred slashes point in different directions could also be classified by its outer slash or by all of its slashes. The [spine signatures](../ccg.qvr.md#mixed-directions) state the two other criteria, and the [recursive rules](spines.qvr.md#modal-b) extend the criterion used here to any degree.

`ModalGeneralized` adds the degree-two instances to those of `ModalComposition`.

```qvr
export index ModalDir = ModeFwd | ModeBwd

#! The inner slash determines which rule applies, leaving the direction and
#! mode of the outer slash unchanged.
export deduction signature ModalGeneralized
    extends ModalComposition
    rule forward_two[n : Nat, e : ModalDir, i : ModalDir, p : Permission, q : Permission, r : Permission] : span(I, K, ModeFwd(p, X, Y)), span(K, J, e(M, i(q, Y, Z), W)) |- span(I, J, e(M, i(r, X, Z), W))
    rule backward_two[n : Nat, e : ModalDir, i : ModalDir, p : Permission, q : Permission, r : Permission] : span(I, K, e(M, i(q, Y, Z), W)), span(K, J, ModeBwd(p, X, Y)) |- span(I, J, e(M, i(r, X, Z), W))
    rules forward_two[n == 2, i in {ModeFwd}, p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}], backward_two[n == 2, i in {ModeBwd}, p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}]
    rules forward_two[n == 2, i in {ModeBwd}, p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}], backward_two[n == 2, i in {ModeFwd}, p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}]
```

## Modal substitution

In substitution, three slashes are involved: the two that take the shared argument and the inner slash of the primary. We follow the [forward](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/grammar/ForwardSubstitution.java#L42-L54) and [backward](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/grammar/BackwardSubstitution.java#L42-L54) substitution rules of OpenCCG, which require both functors to seek the shared argument on the same side:

$$\frac{(X/_{r} Y)|_{p} Z \qquad Y|_{q} Z}{X|_{p} Z} \qquad\qquad \frac{Y|_{q} Z \qquad (X\backslash_{r} Y)|_{p} Z}{X|_{p} Z}$$

The primary's inner slash determines which functor comes first. If this slash points in the same direction as the two outer slashes, the rule is harmonic, and all three modes must license harmonic combination. Otherwise the rule is crossed, and all three must license crossed combination.

As the [three checks and the copy of the argument stack](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/grammar/AbstractSubstitutionRule.java#L65-L85) in OpenCCG show, the result retains the mode $p$ of the outer primary slash, even if that slash is free. In this respect substitution differs from composition, whose result bears the mode of the rule.

`ModalSubstitution` restricts OpenCCG's [inventory](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/synsem/SlashMode.java#L245-L300) to four modes, on the assumptions that the slashes are active and that the two occurrences of the argument are syntactically identical. The [eight-mode signature](openccg.qvr.md) allows a slash to specify a preferred direction and an activity status. The comparison with OpenCCG leaves aside variables over modes, head selection and logical forms.

`ModalSubstitution` has one harmonic and one crossed set of instances for each order of the two functors.

```qvr
export deduction signature ModalSubstitution
    extends ModalApplication
    rule substitute_right[e : ModalDir, p : Permission, r : Permission, q : Permission] : span(I, K, e(p, ModeFwd(r, X, Y), Z)), span(K, J, e(q, Y, Z)) |- span(I, J, e(p, X, Z))
    rule substitute_left[e : ModalDir, p : Permission, r : Permission, q : Permission] : span(I, K, e(q, Y, Z)), span(K, J, e(p, ModeBwd(r, X, Y), Z)) |- span(I, J, e(p, X, Z))
    rules substitute_right[e in {ModeFwd}, p in {Harmonic, Free}, r in {Harmonic, Free}, q in {Harmonic, Free}], substitute_left[e in {ModeBwd}, p in {Harmonic, Free}, r in {Harmonic, Free}, q in {Harmonic, Free}]
    rules substitute_right[e in {ModeBwd}, p in {Crossed, Free}, r in {Crossed, Free}, q in {Crossed, Free}], substitute_left[e in {ModeFwd}, p in {Crossed, Free}, r in {Crossed, Free}, q in {Crossed, Free}]
```

## D and type raising

In the D rules of [Hoyt and Baldridge (2008, §3.4, (26)–(27))](https://aclanthology.org/P08-1038/), the direction of the secondary slash matters twice:

$$\frac{X/_{p}(Y|_{r} Z) \qquad Y|_{q} W}{X|_{a}(W|_{b} Z)}$$

`ModalDistribution` compares the direction of the secondary slash with the direction of (i) the primary's outer slash, which determines whether the outer mode $a$ of the result is harmonic or crossed; and (ii) the slash embedded in the primary's argument, which determines the embedded mode $b$ in the same way. The primary's two slashes may specialize independently, so the rule requires $a \in \mathcal{L}(p)$ and $b \in \mathcal{L}(r)$. The secondary slash takes part in both comparisons, so the rule requires $a, b \in \mathcal{L}(q)$. If one comparison is harmonic and the other crossed, only a free secondary slash licenses the step.

A lexical entry of the form `LiftRight(p, X, T)` or `LiftLeft(p, X, T)` specifies which way to raise `X` and to which target `T`. Both slashes introduced by raising bear the mode `p`, as in [Baldridge and Kruijff (2003, §4)](https://doi.org/10.3115/1067807.1067836):

$$\frac{X}{T/_{p}(T\backslash_{p} X)}\ {>}\mathbf{T} \qquad\qquad \frac{X}{T\backslash_{p}(T/_{p} X)}\ {<}\mathbf{T}$$

The `where` clauses of `ModalDistribution` state the conditions on $a$, $b$, $p$, $r$ and $q$ just given. `ModalRaising` fires only on a marker, as [unmarked raising](raising.qvr.md#type-raising) does.

```qvr
#! The two slashes of the primary may specialize independently. Whenever p
#! and r require different permissions, the secondary must admit both, so q
#! must be Free.
export deduction signature ModalDistribution
    extends ModalApplication
    rule forward_d[i : ModalDir, e : ModalDir, p : Permission, r : Permission, q : Permission, a : Permission, b : Permission] : span(I, K, ModeFwd(p, X, i(r, Y, Z))), span(K, J, e(q, Y, W)) |- span(I, J, e(a, X, i(b, W, Z)))
    rule backward_d[i : ModalDir, e : ModalDir, p : Permission, r : Permission, q : Permission, a : Permission, b : Permission] : span(I, K, e(q, Y, W)), span(K, J, ModeBwd(p, X, i(r, Y, Z))) |- span(I, J, e(a, X, i(b, W, Z)))
    rules forward_d[a in {Harmonic, Crossed}, b in {Harmonic, Crossed}] where (e == ModeFwd) == (a == Harmonic) && (i == e) == (b == Harmonic) && (p == Free || p == a) && (r == Free || r == b) && (q == Free || (q == a && q == b))
    rules backward_d[a in {Harmonic, Crossed}, b in {Harmonic, Crossed}] where (e == ModeBwd) == (a == Harmonic) && (i == e) == (b == Harmonic) && (p == Free || p == a) && (r == Free || r == b) && (q == Free || (q == a && q == b))

export deduction signature ModalRaising
    extends ModalApplication
    constructor LiftRight : Mode, Item, Item -> Item
    constructor LiftLeft : Mode, Item, Item -> Item
    rule lift_right[p : Permission] : span(I, J, LiftRight(p, X, T)) |- span(I, J, ModeFwd(p, T, ModeBwd(p, T, X)))
    rule lift_left[p : Permission] : span(I, J, LiftLeft(p, X, T)) |- span(I, J, ModeBwd(p, T, ModeFwd(p, T, X)))
    rules lift_right[p in Permission], lift_left[p in Permission]
```

The [permission test](permissions.qvr.md) derives the test on a single pair of modes from the composition rules above, for use by the [category operations](rules.qvr.md) outside a chart. For derivations in which a slash also prefers a direction or can become inert, see the [O-CCG signatures](openccg.qvr.md).

## References

- Baldridge, J., & Kruijff, G.-J. M. (2003). Multi-modal combinatory categorial grammar. *Proceedings of the 10th Conference of the European Chapter of the Association for Computational Linguistics*, 211–218. [doi:10.3115/1067807.1067836](https://doi.org/10.3115/1067807.1067836)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
- Kuhlmann, M., Koller, A., & Satta, G. (2010). The importance of rule restrictions in CCG. *Proceedings of the 48th Annual Meeting of the Association for Computational Linguistics*, 534–543. [aclanthology.org/P10-1055](https://aclanthology.org/P10-1055/)

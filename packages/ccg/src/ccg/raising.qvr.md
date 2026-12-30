---
title: "Type raising, binary coordination, and punctuation"
description: "States type raising licensed by a marker, the binary analysis of coordination, and the attachment of punctuation as chart signatures."
---

Some rules change one category, and some combine a category with a word whose contribution is fixed in advance. The composition, substitution and D rules of the [root module](../ccg.qvr.md) each combine two functor categories. This module states three rules of another kind as deduction signatures over the categories of `categorial`: (i) type raising, which changes the category of one constituent; (ii) the binary analysis of coordination, which combines a coordinator with one conjunct before the other arrives; and (iii) the attachment of punctuation, which leaves the category of the adjacent constituent unchanged.

## Type raising

Type raising ($\mathbf{T}$) turns an argument of category $X$ into a functor over the functors that seek an $X$, for a target category $T$:

$$\frac{X}{T/(T\backslash X)}\ {>}\mathbf{T} \qquad\qquad \frac{X}{T\backslash(T/X)}\ {<}\mathbf{T}$$

Raising a subject $NP$ to $S/(S\backslash NP)$ lets it compose with a transitive verb before the object arrives ([Dowty, 1988](https://doi.org/10.1007/978-94-015-6878-4_7)). Since the rule applies to any $X$ and any target $T$, a chart that applied it freely would derive a new item from every item it holds, and the items so derived would themselves raise. `TypeRaising` thus fires only on a marker, `RaiseRight(X, T)` for ${>}\mathbf{T}$ or `RaiseLeft(X, T)` for ${<}\mathbf{T}$, which gives both the source and the target. The marker can occur in a lexical entry, or a grammar can introduce it with a local rule that consults the features of the source or the categories the grammar makes available.

A grammar must also decide whether a coordinated subject can itself raise. Suppose that *Jo* and *Mo* both bear the marker `RaiseRight(NP, S)`. A derivation can raise each name and coordinate the two raised expressions, or it can coordinate the two names and raise the result. `TypeRaising` allows both derivations, and `LexicalRaising` allows only the first. Its rules are declared `lexical`, which restricts them to entries of the lexicon, so that the expression *Jo and Mo* is ineligible even though it bears the same marker as *Jo* and *Mo*.

## Binary coordination

For coordination, a grammar chooses between two analyses. The [ternary rule](../ccg.qvr.md#substitution-and-coordination) combines all three expressions in a single step. In the binary analysis of [Hockenmaier and Bisk (2010, §2)](https://aclanthology.org/C10-1053/), the coordinator first combines with the right conjunct to form a constituent of category $X[\mathit{conj}]$, which then combines with a left conjunct of category $X$:

$$\frac{\mathit{conj} \qquad X}{X[\mathit{conj}]} \qquad\qquad \frac{X \qquad X[\mathit{conj}]}{X}$$

`BinaryCoordination` writes $X[\mathit{conj}]$ as `Pending(X)`. The second rule requires the two occurrences of `X` to unify, so conjuncts of different categories do not coordinate. A grammar that admitted both analyses would derive every coordination twice, and so a grammar should extend either this signature or `Coordination`.

## Punctuation

The position of a punctuation mark determines which expression it attaches to. A mark of category `Initial` combines with the expression on its right and a mark of category `Final` with the one on its left, and in both cases the result has the category of that expression.

Each signature extends `categorial.Categorial`, directly or through `RaisingMarkers`, and declares the atoms that its rules mention, so a lexicon assigns `Conj`, `Pending`, the two raising markers, `Initial` and `Final` like any other category. `RaisingMarkers` declares the two markers without a rule, and so a grammar can choose either raising signature for one lexicon. The [combinator tests](examples/combinators.qvr.md) check `BinaryCoordination` in a chart, and the [worked extension](examples/extensions.qvr.md) checks `Punctuation` and compares the two raising signatures on the same lexicon.

```qvr
import categorial as C

#! Give X conj X the binary analysis X (conj X). Use this signature in
#! grammars that omit the ternary Coordination rule.
export deduction signature BinaryCoordination
    extends C.Categorial
    atoms Conj, Pending
    rule mark_conjunct : span(I, K, Conj), span(K, J, X) |- span(I, J, Pending(X))
    rule finish_conjunction : span(I, K, X), span(K, J, Pending(X)) |- span(I, J, X)

#! A marker licenses raising from X to a particular target T. It can occur in
#! a lexical entry or be introduced by a local chart rule.
export deduction signature RaisingMarkers
    extends C.Categorial
    atoms RaiseRight, RaiseLeft

#! Raise any marked constituent, including a coordination.
export deduction signature TypeRaising
    extends RaisingMarkers
    rule raise_forward : span(I, J, RaiseRight(X, T)) |- span(I, J, Fwd(T, Bwd(T, X)))
    rule raise_backward : span(I, J, RaiseLeft(X, T)) |- span(I, J, Bwd(T, Fwd(T, X)))

#! Raise only a lexical entry bearing a marker.
export deduction signature LexicalRaising
    extends RaisingMarkers
    lexical rule raise_forward : span(I, J, RaiseRight(X, T)) |- span(I, J, Fwd(T, Bwd(T, X)))
    lexical rule raise_backward : span(I, J, RaiseLeft(X, T)) |- span(I, J, Bwd(T, Fwd(T, X)))

#! Attaching a punctuation mark preserves the category of the adjacent
#! constituent.
export deduction signature Punctuation
    extends C.Categorial
    atoms Initial, Final
    rule initial : span(I, K, Initial), span(K, J, X) |- span(I, J, X)
    rule final : span(I, K, X), span(K, J, Final) |- span(I, J, X)
```

The [typed readings](readings.qvr.md#raising-coordination-and-punctuation) interpret these rules. Raising a constituent with meaning $a$ yields $\lambda p.\ p\ a$, coordination applies the meaning of the coordinator to the two conjuncts in their surface order, and punctuation returns the meaning of the content expression.

## References

- Dowty, D. (1988). Type raising, functional composition, and non-constituent conjunction. In R. T. Oehrle, E. Bach, & D. Wheeler (Eds.), *Categorial grammars and natural language structures* (pp. 153–197). Springer. [doi:10.1007/978-94-015-6878-4_7](https://doi.org/10.1007/978-94-015-6878-4_7)
- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)

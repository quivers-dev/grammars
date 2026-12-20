---
title: "Type raising, binary coordination, and punctuation"
description: "States type raising licensed by a marker, the binary analysis of coordination, and the attachment of punctuation as chart signatures."
---

The rules of the [root module](../ccg.qvr.md) combine two categories that
both occur in the input. The rules here either change a single category or
combine a category with a word whose contribution is fixed in advance: a
coordinator or a punctuation mark. Type raising changes the category of one
constituent, the binary analysis of coordination combines a coordinator with
one conjunct before the other arrives, and punctuation leaves the category
of the constituent it attaches to unchanged. We state each in turn.

## Type raising

Type raising ($\mathbf{T}$) turns an argument into a functor over the
functors that seek it:

$$\frac{X}{T/(T\backslash X)}\ {>}\mathbf{T} \qquad\qquad \frac{X}{T\backslash(T/X)}\ {<}\mathbf{T}$$

Raising a subject $NP$ to $S/(S\backslash NP)$ lets it compose with a
transitive verb before the object arrives
([Dowty, 1988](https://doi.org/10.1007/978-94-015-6878-4_7)). Since the
rule applies to any $X$ and any target $T$, an unrestricted chart would
never finish raising. The signature thus makes raising conditional on a
marker `RaiseRight(X, T)` or `RaiseLeft(X, T)`, which names the source and
the target. The marker can occur in a lexical entry, or a grammar can
introduce it with a local rule that takes into account the features of the
source or the categories the grammar makes available.

## Binary coordination

For coordination, a grammar chooses between two analyses. The
[ternary rule](../ccg.qvr.md#substitution-and-coordination) combines all
three expressions in a single step. In the binary analysis of
[Hockenmaier and Bisk (2010, §2)](https://aclanthology.org/C10-1053/), the
coordinator first combines with the right conjunct to form a constituent,
which `Pending` marks as still requiring a left conjunct:

$$\frac{\mathit{conj} \qquad X}{X[\mathit{conj}]} \qquad\qquad \frac{X \qquad X[\mathit{conj}]}{X}$$

A grammar that admitted both analyses would derive every coordination
twice.

## Punctuation

For punctuation, the position of the mark determines which expression it
attaches to. An initial mark combines with the expression on its right and
a final mark with the one on its left, and in both cases the category of
that expression is unchanged.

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
export deduction signature TypeRaising
    extends C.Categorial
    atoms RaiseRight, RaiseLeft
    rule raise_forward : span(I, J, RaiseRight(X, T)) |- span(I, J, Fwd(T, Bwd(T, X)))
    rule raise_backward : span(I, J, RaiseLeft(X, T)) |- span(I, J, Bwd(T, Fwd(T, X)))

#! Attaching a punctuation mark preserves the category of the adjacent
#! constituent.
export deduction signature Punctuation
    extends C.Categorial
    atoms Initial, Final
    rule initial : span(I, K, Initial), span(K, J, X) |- span(I, J, X)
    rule final : span(I, K, X), span(K, J, Final) |- span(I, J, X)
```

The [meanings](readings.qvr.md#raising-coordination-and-punctuation) of
these rules are $\lambda p.\ p\ a$ for raising, the coordinator applied to
the two conjuncts in their surface order, and the meaning of the content
expression for punctuation.

## References

- Dowty, D. (1988). Type raising, functional composition, and non-constituent conjunction. In R. T. Oehrle, E. Bach, & D. Wheeler (Eds.), *Categorial grammars and natural language structures* (pp. 153–197). Springer. [doi:10.1007/978-94-015-6878-4_7](https://doi.org/10.1007/978-94-015-6878-4_7)
- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)

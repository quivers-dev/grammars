---
title: "Analyzing a proof"
description: "Reads the dependencies of a proof off its skeleton, and tests whether two proofs differ only in bracketing."
---

Two proofs of the same words may differ in which word fills which argument, or only in the order in which the rules apply. The [dependency relation](dependencies.qvr.md) is defined on the normal skeleton of a proof. A grammar obtains the skeleton of each of its proofs by attaching the [skeleton interpretation](skeletons.qvr.md) to its chart and listing the proofs of a string with `parse_proofs`, and this module reads such a skeleton and uses it to compare two proofs.

Two derivations with the same normal skeleton are instances of what is often termed *spurious ambiguity* ([Eisner, 1996](https://doi.org/10.3115/981863.981874)), and so the skeleton also gives a test for whether two proofs differ in more than their bracketing. The first section analyzes a skeleton, and the second states the test for equivalence.

## Analyzing a skeleton

The variable with de Bruijn index $i$ outside every binder stands for the meaning of the word at position $i$, and the skeleton interpretation gives each coordinator its [pointwise interpretation](dependencies.qvr.md#coordination). An `Analysis` pairs the β-normal form of a skeleton with its dependencies, listed in increasing order without repetition.

```qvr
import ccg.dependencies as T
import std.data as D
import std.syntax.lambda as L

#! The normal form of a skeleton and the dependencies it determines, in
#! increasing order without repetition.
export family Analysis : Type
    constructor Analyzed : L.Lambda.Term, D.List[T.Dependency] -> Analysis

#! Normalize a skeleton and read its dependencies.
export define analyze(skeleton : L.Lambda.Term) : Analysis !{} =
    let normal <- L.Lambda.Term.normalize(skeleton)
    let found <- T.dependencies(normal)
    return Analyzed(normal, found)

#! The normal skeleton of an analysis.
export define normal_skeleton(analysis : Analysis) : L.Lambda.Term !{} =
    let Analyzed(normal, _) = analysis
    return normal

#! The dependencies of an analysis.
export define dependencies_of(analysis : Analysis) : D.List[T.Dependency] !{} =
    let Analyzed(_, found) = analysis
    return found
```

## Equivalent derivations

We refer to two proofs of the same category over the same words as *equivalent* if their skeletons have the same β-normal form. Since β-equality is preserved by substitution, equivalent proofs receive β-equal interpretations under every choice of lexical meanings, provided that coordinators are interpreted pointwise. Equivalent proofs thus have the same dependencies. The converse can fail, since two skeletons that apply a bound variable to the same words in different orders are distinct terms that relate no word to another.

This is the relation whose classes a [normal form](normal_form.qvr.md) is meant to reduce to one derivation each. The [`NormalForm`](normal_form.qvr.md#the-directional-restriction) chart, for instance, excludes the derivation of *Jo likes Mo* that raises the subject and composes it with the verb, and it keeps the equivalent derivation by two applications. The [dependency examples](examples/dependencies.qvr.md#one-reading-two-derivations) check that the two derivations have the same analysis.

`equivalent` compares two analyses. It returns true just in case their normal skeletons are equal as de Bruijn terms, that is, up to the names of bound variables. A caller compares the analyses of proofs of one category, since an analysis does not record the category.

```qvr
#! Two analyses are equivalent when their normal skeletons are equal up to the
#! names of bound variables.
export define equivalent(first : Analysis, second : Analysis) : Bool !{} =
    let Analyzed(m, _) = first
    let Analyzed(n, _) = second
    L.Lambda.Term.eq(m, n)
```

The test compares β-normal forms and does not η-reduce them. Two proofs of a functional category whose skeletons differ only by η-conversion are thus reported as inequivalent. A true result implies equivalence as defined above, while a false result leaves open that the two interpretations are βη-equal.

The [dependency examples](examples/dependencies.qvr.md) check `analyze` and `equivalent` on raising, coordination of transitive verbs, a shared object under substitution, an attachment ambiguity, and a type change.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)

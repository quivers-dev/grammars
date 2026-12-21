---
title: "Categorial grammars"
description: "Defines categories with slashes, products, and modalities, their unification with diagnostics, and deduction signatures for grammars to extend."
---

Suppose that two grammars assign *likes* the same category. Both might combine
*likes* with *Sandy* to form a verb phrase, but only one might combine *likes*
with an expression that still requires an argument. A grammar must state this difference somewhere.

In a [categorial grammar](https://en.wikipedia.org/wiki/Categorial_grammar), the
category of an expression records which expressions it combines with and what
results. In the bidirectional notation of [Bar-Hillel
(1953)](https://doi.org/10.2307/410452), a transitive verb like *likes* is
assigned a category that seeks a noun phrase on its right and then one on its
left, and [Lambek (1958)](https://doi.org/10.1080/00029890.1958.11989160) shows
that categories of this kind form a calculus in which the two slashes are the
residuals of a product. The two grammars above thus agree on the category of
*likes* and differ only in the rules that relate categories.

This module keeps (i) the categories that can be assigned to expressions apart
from (ii) the rules that derive an expression of one category from expressions
of other categories. It provides the first as a datatype with operations for
building, decomposing, and unifying categories, and it provides the second as
[deduction signatures](https://quivers.dev/reference/qvr/composable-deductions/)
that a grammar can extend with its own atomic categories and lexical entries.
The [application example](categorial/examples/application.qvr.md) changes the
rule inventory while holding the lexicon fixed.

The definitions are in three modules, which this module exports. [`categorial.category`](categorial/category.qvr.md) defines the categories and the operations that take them apart: slashes, products, and a uniform view of the binary connectives. [`categorial.compatibility`](categorial/compatibility.qvr.md) defines the unification of categories whose atoms bear features, a diagnostic that locates the cause of a failure, and two tests built on unification. [`categorial.rules`](categorial/rules.qvr.md) relates categories to chart items and states the rules for application, harmonic composition, products, and modalities.

```qvr
export import categorial.category
export import categorial.compatibility
export import categorial.rules
```

## References

- Baldridge, J., & Kruijff, G.-J. M. (2003). Multi-modal combinatory categorial grammar. *Proceedings of the 10th Conference of the European Chapter of the Association for Computational Linguistics*, 211–218. [doi:10.3115/1067807.1067836](https://doi.org/10.3115/1067807.1067836)
- Bar-Hillel, Y. (1953). A quasi-arithmetical notation for syntactic description. *Language*, 29(1), 47–58. [doi:10.2307/410452](https://doi.org/10.2307/410452)
- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Kanazawa, M. (1992). The Lambek calculus enriched with additional connectives. *Journal of Logic, Language and Information*, 1(2), 141–171. [doi:10.1007/BF00171695](https://doi.org/10.1007/BF00171695)
- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154–170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
- Moortgat, M. (1997). Categorial type logics. In J. van Benthem & A. ter Meulen (Eds.), *Handbook of logic and language* (pp. 93–177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)
- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)

## Package references

The works below are cited in the modules and examples of this package. Each entry is followed by the places that cite it.

- Baldridge, J., & Kruijff, G.-J. M. (2003). Multi-modal combinatory categorial grammar. *Proceedings of the 10th Conference of the European Chapter of the Association for Computational Linguistics*, 211–218. [doi:10.3115/1067807.1067836](https://doi.org/10.3115/1067807.1067836)
  Cited in [`categorial`](categorial.qvr.md).

- Bar-Hillel, Y. (1953). A quasi-arithmetical notation for syntactic description. *Language*, 29(1), 47–58. [doi:10.2307/410452](https://doi.org/10.2307/410452)
  Cited in [README](../README.md), [`categorial`](categorial.qvr.md).

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
  Cited in [`categorial`](categorial.qvr.md), [`categorial.notation`](categorial/notation.qvr.md).

- Goodman, J. (1999). Semiring parsing. *Computational Linguistics*, 25(4), 573–606. [aclanthology.org/J99-4004](https://aclanthology.org/J99-4004/)
  Cited in [the application example](categorial/examples/application.qvr.md).

- Kanazawa, M. (1992). The Lambek calculus enriched with additional connectives. *Journal of Logic, Language and Information*, 1(2), 141–171. [doi:10.1007/BF00171695](https://doi.org/10.1007/BF00171695)
  Cited in [`categorial`](categorial.qvr.md), [`categorial.structure`](categorial/structure.qvr.md).

- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154–170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
  Cited in [README](../README.md), [`categorial`](categorial.qvr.md), [`categorial.notation`](categorial/notation.qvr.md), [the lambek example](categorial/examples/lambek.qvr.md).

- Moortgat, M. (1997). Categorial type logics. In J. van Benthem & A. ter Meulen (Eds.), *Handbook of logic and language* (pp. 93–177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)
  Cited in [README](../README.md), [`categorial`](categorial.qvr.md).

- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)
  Cited in [`categorial`](categorial.qvr.md), [`categorial.unification`](categorial/unification.qvr.md).

- Steedman, M. (2000). *The syntactic process*. MIT Press. [doi:10.7551/mitpress/6591.001.0001](https://doi.org/10.7551/mitpress/6591.001.0001)
  Cited in [README](../README.md).

- Uszkoreit, H. (1986). Categorial unification grammars. *Coling 1986 Volume 1: The 11th International Conference on Computational Linguistics*, 187–194. [doi:10.3115/991365.991422](https://doi.org/10.3115/991365.991422)
  Cited in [`categorial.unification`](categorial/unification.qvr.md), [the conformance example](categorial/examples/conformance.qvr.md).

- van Benthem, J. (1991). *Language in action: Categories, lambdas and dynamic logic* (Studies in Logic and the Foundations of Mathematics, Vol. 130). North-Holland. [doi:10.1016/S0049-237X(09)X7024-2](https://doi.org/10.1016/S0049-237X%2809%29X7024-2)
  Cited in [`categorial.structure`](categorial/structure.qvr.md).

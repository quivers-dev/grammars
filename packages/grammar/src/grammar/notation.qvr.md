---
title: "Writing a feature description"
description: "Provides a notation for writing feature bundles as attribute and value pairs."
---

An expression can be described as third person without specifying its number
and as singular without specifying its person. Asking whether the two
descriptions are compatible requires a way of writing each independently of
the other, preferably one closer to the attribute–value matrices of the
linguistics literature than nested constructor calls are.

This module provides a
[notation](https://quivers.dev/reference/qvr/notation/) for the [feature
bundles](features.qvr.md) of the object language `Features`, so that a
description is written as a bundle and needs no interpretation.

## Attribute–value pairs

A description is a term of the following grammar, where $k$ and $v$ range
over strings.

$$
d \ ::= \ \varnothing \quad \text{or} \quad k = v \mid d
$$

In `"person" = "3" | ∅`, the expression to the left of the vertical bar pairs
the name of an attribute with its value. The expression to the right gives
the remaining constraints, and `∅` indicates that all other attributes are
left unspecified. The vertical bar thus associates to the right, and every
description ends in `∅`.

The block below declares the notation `Attributes`, which gives each
constructor of `Features` its concrete form. A quotation in this notation is a
term of sort `Features.Bundle`, and so it preserves the order in which the
pairs are written and accepts a description that repeats an attribute with
conflicting values. [Unification](features.qvr.md) identifies reordered
descriptions and rejects inconsistent ones.

```qvr
import grammar.features as F

export notation Attributes for F.Features
    empty : "∅" => F.Empty
    field : k " = " v " | " rest => F.Feature(k, v, rest)
```

The [agreement example](examples/attributes.qvr.md) imports the notation and
applies it to person and number, checking that two orders of writing the same
pairs unify to the same bundle. This module contains no tests of its own.

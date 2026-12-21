---
title: "Writing a feature description"
description: "Provides a notation for writing feature descriptions as attribute and value pairs, and interprets each description as a feature bundle."
---

An expression can be described as third person without specifying its number
and as singular without specifying its person. Asking whether the two
descriptions are compatible requires a way of writing each independently of
the other, preferably one closer to the attribute–value matrices of the
linguistics literature than nested constructor calls are.

This module provides three things: (i) an [object
language](https://quivers.dev/reference/qvr/object-languages/) of
descriptions; (ii) a
[notation](https://quivers.dev/reference/qvr/notation/) for writing its
terms; and (iii) the interpretation of a description as a [feature
bundle](features.qvr.md).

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

The block below declares the object language `Description`, whose sort
`Bundle` has the two constructors of the grammar and whose attribute names
and values are `Label` data, and the notation `Attributes`, which gives each
constructor its concrete form.

```qvr
import grammar.features as F

export syntax Description
    sorts
        Bundle : object
        Label : data
    constructors
        Empty : -> Bundle
        Field : Label, Label, Bundle -> Bundle

export notation Attributes for Description
    empty : "∅" => Empty
    field : k " = " v " | " rest => Field(k, v, rest)
```

## Interpreting the description

The interpretation $\mathrm{bundle}$ maps each description to a bundle by
structural recursion.

$$
\mathrm{bundle}(\varnothing) = \mathtt{Empty}
\qquad
\mathrm{bundle}(k = v \mid d) = \mathtt{Feature}(k, v, \mathrm{bundle}(d))
$$

Since `bundle` preserves the order in which the pairs are written, it
distinguishes two descriptions that differ only in the order of their fields.
It also accepts a description that repeats an attribute with conflicting
values. We intend both properties. The interpretation transcribes a
description and never fails, and it is [unification](features.qvr.md) that
identifies reordered descriptions and rejects inconsistent ones.

```qvr
export define bundle(t : Description.Bundle) : F.Bundle !{} =
    case t
        Empty =>
            return F.Empty
        Field(k, v, rest) =>
            let tail <- bundle(rest)
            return F.Feature(k, v, tail)
```

The [agreement example](examples/attributes.qvr.md) imports the notation and
applies it to person and number, checking that two orders of writing the same
pairs unify to the same bundle. This module contains no tests of its own.

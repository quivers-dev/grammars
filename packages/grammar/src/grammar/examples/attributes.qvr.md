---
title: "Agreement with partial information"
description: "Unifies a person description with a number description in both orders and checks that the result rejects a conflicting plural."
---

In *the dog barks*, the verb form indicates that the subject is third person,
and the determiner and noun indicate that it is singular. Neither source
gives the whole description of the subject. If one description of a noun
phrase specifies that it is third person and another that it is singular,
the noun phrase should come out as third person singular regardless of the
order in which the two are combined, and the result should be incompatible
with a description that specifies plural number, as in *the dogs barks*.

The example writes the descriptions in [attribute
notation](../notation.qvr.md) and combines them by
[unification](../features.qvr.md). In the terms of that module, the two
partial descriptions are

$$
f = \lbrace \mathit{person} \mapsto 3 \rbrace
\qquad\qquad
g = \lbrace \mathit{number} \mapsto \mathit{sg} \rbrace
$$

and the test below checks three properties of their join: (i) $f \sqcup g$ is
defined and assigns both attributes; (ii) $f \sqcup g = g \sqcup f$; and
(iii) $(f \sqcup g) \sqcup \lbrace \mathit{number} \mapsto \mathit{pl}
\rbrace$ is undefined.

```qvr
import grammar.notation as N
import grammar.features as F
import std.data as D
open notation N.Attributes

test "person and number constrain different attributes" =
    let third = N.bundle(t=[| "person" = "3" | ∅ |])
    let singular = N.bundle(t=[| "number" = "sg" | ∅ |])
    let both = N.bundle(t=[| "number" = "sg" | "person" = "3" | ∅ |])
    let plural = N.bundle(t=[| "number" = "pl" | ∅ |])
    expect F.unify(third, singular) == D.Some(both)
    expect F.unify(singular, third) == D.Some(both)
    expect F.unify(both, plural) == D.None
```

The expected value `both` is written with `number` before `person`. Since
unification returns its result in a [canonical form](../features.qvr.md)
sorted by attribute, both orders of combination yield this one bundle, and
the equality in the test is an equality of representations and not only of
the partial functions they denote. The test covers these four bundles and no
others. The [structure sharing examples](conformance.qvr.md) treat agreement
that involves values with internal structure, or values shared between two
constituents.

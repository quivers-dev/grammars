---
title: "Minimal pairs for category operations"
description: "Compares calls to the category operations that differ in one direction, mode, or degree."
---

A combinator orders the arguments that it transfers and assigns them directions and modes. The [category operations](../rules.qvr.md) return the category that a rule derives from a pair of premises, or `None` when the rule does not apply. The tests below compare the returned categories in minimal pairs: two calls that differ in a single direction, mode or degree, one of which succeeds. Each expectation is a claim about one pair of categories built from arbitrary atoms, and no test here quantifies over categories. The [chart tests](combinators.qvr.md) check composition and substitution, where a final word selects the derived category to derive the goal.

## Degree and arity

The four slashes in `four` alternate in direction, beginning with a backward slash on the innermost argument, so the category is $(((a\backslash b)/a)\backslash b)/a$. Its target is $a$ and its arity is four. [The recursive chart](deeper.qvr.md) composes a functor with the same alternation at degree four.

The final comparison distinguishes the number of arguments a functor takes from the number of slashes in its category. A functor taking `four` as its only argument has [arity](../rules.qvr.md#targets-and-arities) one.

```qvr
# The category labels stand for arbitrary atoms, so the comparison is
# independent of the lexical entries of a particular grammar.
import categorial as C
import ccg.rules as R
import std.data as D

test "four alternating slashes have arity four" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let four = C.Forward(C.Plain, C.Backward(C.Plain, C.Forward(C.Plain, C.Backward(C.Plain, a, b), a), b), a)
    expect R.target(four) == a
    expect R.arity(four) == 4
    expect R.arity(C.Forward(C.Plain, b, four)) == 1
```

## The modes of a raised category

Raising gives both of its new slashes the mode requested, in line with the definitions of [Baldridge and Kruijff (2003, §4)](https://doi.org/10.3115/1067807.1067836).

```qvr
test "raising gives both new slashes the requested mode" =
    let h = C.Restricted("diamond")
    let x = C.Atom("X")
    let y = C.Atom("Y")
    expect R.raise_to(C.Left, h, x, y) == D.Some(C.Backward(h, y, C.Forward(h, y, x)))
```

## Sharing and embedding

In D, the secondary slash must meet both permissions when the outer step is harmonic and the embedded step crossed, and likewise at degree two, where a harmonic lift occurs inside a crossed one. A secondary whose result does not match the embedded category is rejected, as is a degree below one.

```qvr
test "mixed D needs both capabilities on its secondary slash" =
    let h = C.Restricted("diamond")
    let p = C.Restricted("cross")
    let free = C.Restricted(".")
    let x = C.Atom("X")
    let y = C.Atom("Y")
    let z = C.Atom("Z")
    let w = C.Atom("W")
    let f = C.Forward(h, x, C.Backward(p, y, z))
    expect R.distribute(C.Right, f, C.Forward(free, y, w)) == D.Some(C.Forward(h, x, C.Backward(p, w, z)))
    expect R.distribute(C.Right, f, C.Forward(h, y, w)) == D.None
    expect R.distribute(C.Right, f, C.Forward(p, y, w)) == D.None
    expect R.distribute(C.Right, f, C.Forward(free, z, w)) == D.None
    let two = C.Forward(h, x, C.Backward(p, C.Forward(h, y, x), z))
    let result = C.Forward(h, x, C.Backward(p, C.Forward(h, w, x), z))
    expect R.lifted(C.Right, 2, two, C.Forward(free, y, w)) == D.Some(result)
    expect R.lifted(C.Right, 2, two, C.Forward(h, y, w)) == D.None
    expect R.lifted(C.Right, 0, two, C.Forward(free, y, w)) == D.None
    expect R.lifted(C.Right, -1, two, C.Forward(free, y, w)) == D.None
```

## References

- Baldridge, J., & Kruijff, G.-J. M. (2003). Multi-modal combinatory categorial grammar. *Proceedings of the 10th Conference of the European Chapter of the Association for Computational Linguistics*, 211–218. [doi:10.3115/1067807.1067836](https://doi.org/10.3115/1067807.1067836)

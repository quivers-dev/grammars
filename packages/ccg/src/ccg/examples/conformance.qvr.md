---
title: "Minimal pairs for category operations"
description: "Compares calls to the category operations that differ in one direction, mode, degree, or crossing policy."
---

A combinator orders the arguments that it transfers and assigns them directions and modes. The [category operations](../rules.qvr.md) return the category that a rule derives from a pair of premises, or `None` when the rule does not apply. The tests below compare the returned categories in minimal pairs: two calls that differ in a single direction, mode, degree or policy, one of which succeeds. Each expectation is a claim about one pair of categories built from arbitrary atoms, and no test here quantifies over categories. In the [chart tests](combinators.qvr.md), a final word selects one of these categories to derive the goal.

## Three readings of a mixed spine

When the innermost and outermost slashes of the secondary functor point in opposite directions, the choice of which slash to inspect can affect which rules apply ([Kuhlmann, Koller, & Satta, 2010, §4.3](https://aclanthology.org/P10-1055/)). The test holds the premises $X/Y$ and $(Y/Z)\backslash W$ fixed and varies only the [classification](../rules.qvr.md#harmonic-and-crossed-steps) of the resulting composition. Under `Innermost` the step is harmonic, under `AnyOpposite` it is crossed, and under `Uniform` it is excluded.

The last three expectations change the degree and the direction instead. At degree one the secondary's result $Y/Z$ does not match $Y$, a backward rule finds the primary slash pointing the wrong way, and a negative degree is rejected whatever the categories.

```qvr
# The category labels stand for arbitrary atoms, so the comparison is
# independent of the lexical entries of a particular grammar.
import categorial as C
import ccg.rules as R
import std.data as D

test "innermost, all-equal and any-opposite distinguish the same transferred spine" =
    let xy = C.Forward(C.Plain, C.Atom("X"), C.Atom("Y"))
    let yzw = C.Backward(C.Plain, C.Forward(C.Plain, C.Atom("Y"), C.Atom("Z")), C.Atom("W"))
    let xzw = C.Backward(C.Plain, C.Forward(C.Plain, C.Atom("X"), C.Atom("Z")), C.Atom("W"))
    expect R.compose(C.Right, 2, R.Uniform, R.Both, xy, yzw) == D.None
    expect R.compose(C.Right, 2, R.Innermost, R.HarmonicOnly, xy, yzw) == D.Some(xzw)
    expect R.compose(C.Right, 2, R.Innermost, R.CrossedOnly, xy, yzw) == D.None
    expect R.compose(C.Right, 2, R.AnyOpposite, R.CrossedOnly, xy, yzw) == D.Some(xzw)
    expect R.compose(C.Right, 2, R.AnyOpposite, R.HarmonicOnly, xy, yzw) == D.None
    expect R.compose(C.Right, 1, R.Innermost, R.Both, xy, yzw) == D.None
    expect R.compose(C.Left, 2, R.Innermost, R.Both, xy, yzw) == D.None
    expect R.compose(C.Right, -1, R.Innermost, R.Both, xy, yzw) == D.None
```

## Degree and arity

The four slashes in `four` alternate in direction, beginning with a backward slash on the innermost argument, so the category is $(((a\backslash b)/a)\backslash b)/a$. The primary $b\backslash a$ seeks an $a$ to its left. At degree three the secondary functor still has one argument left, so what remains of its category, $a\backslash b$, fails to match the $a$ that the primary requires. At degree four, which exceeds the largest degree that the chart schemata instantiate, the categories match. [The recursive chart](deeper.qvr.md) admits the same alternation.

The final comparison distinguishes the number of arguments a functor takes from the number of slashes in its category. A functor taking `four` as its only argument has [arity](../rules.qvr.md#targets-and-arities) one.

```qvr
test "four alternating slashes require composition of degree four" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let four = C.Forward(C.Plain, C.Backward(C.Plain, C.Forward(C.Plain, C.Backward(C.Plain, a, b), a), b), a)
    let answer = C.Forward(C.Plain, C.Backward(C.Plain, C.Forward(C.Plain, C.Backward(C.Plain, b, b), a), b), a)
    expect R.compose(C.Left, 4, R.Innermost, R.HarmonicOnly, C.Backward(C.Plain, b, a), four) == D.Some(answer)
    expect R.compose(C.Left, 3, R.Innermost, R.HarmonicOnly, C.Backward(C.Plain, b, a), four) == D.None
    expect R.target(four) == a
    expect R.arity(four) == 4
    expect R.arity(C.Forward(C.Plain, b, four)) == 1
```

## Retaining the outer mode

In degree-two composition, a star on the outer slash of the secondary functor survives in the result, and the inner slash of the result bears the harmonic mode of the rule. Moving the star to the participating slash rules out composition while still allowing application, in line with the definitions of [Baldridge and Kruijff (2003, §4)](https://doi.org/10.3115/1067807.1067836). A mode name outside the [four](../permissions.qvr.md#the-test-on-one-pair) blocks even application, and raising gives both of its new slashes the mode requested.

```qvr
test "modal control specializes the participating slash and retains all outer slashes" =
    let h = C.Restricted("diamond")
    let star = C.Restricted("*")
    let free = C.Restricted(".")
    let x = C.Atom("X")
    let y = C.Atom("Y")
    let z = C.Atom("Z")
    let xy = C.Forward(free, x, y)
    let yz = C.Forward(free, y, z)
    expect R.compose(C.Right, 2, R.Innermost, R.Both, xy, C.Backward(star, yz, z)) == D.Some(C.Backward(star, C.Forward(h, x, z), z))
    expect R.compose(C.Right, 1, R.Innermost, R.Both, xy, C.Forward(star, y, z)) == D.None
    expect R.compose(C.Right, 0, R.Innermost, R.Both, C.Forward(star, x, y), y) == D.Some(x)
    expect R.compose(C.Right, 0, R.Innermost, R.Both, C.Forward(C.Restricted("unknown"), x, y), y) == D.None
    expect R.raise_to(C.Left, h, x, y) == D.Some(C.Backward(h, y, C.Forward(h, y, x)))
```

## Sharing and embedding

The two occurrences of the shared argument in substitution must agree in slash direction and in their atomic categories. They can differ in how fully specified their features are. A number feature specified on one occurrence appears in the result if the other occurrence has a compatible specification, so that $Z$ and $Z[\mathit{num} = \mathit{sg}]$ yield $Z[\mathit{num} = \mathit{sg}]$, while singular and plural do not unify.

With marked slashes, substitution preserves the free outer slash on the primary. Replacing the secondary slash with a plain or an application-only slash blocks the step.

In D, the secondary slash must meet both permissions when the outer step is harmonic and the embedded step crossed, and likewise at degree two, where a harmonic lift occurs inside a crossed one. A secondary whose result does not match the embedded category is rejected, as is a degree below one.

```qvr
test "S enforces direction and category identity on the two argument occurrences" =
    let x = C.Atom("X")
    let y = C.Atom("Y")
    let z = C.Atom("Z")
    let f = C.Backward(C.Plain, C.Forward(C.Plain, x, y), z)
    expect R.substitute(C.Right, R.CrossedOnly, f, C.Backward(C.Plain, y, z)) == D.Some(C.Backward(C.Plain, x, z))
    expect R.substitute(C.Right, R.HarmonicOnly, f, C.Backward(C.Plain, y, z)) == D.None
    expect R.substitute(C.Right, R.CrossedOnly, f, C.Forward(C.Plain, y, z)) == D.None
    expect R.substitute(C.Right, R.CrossedOnly, f, C.Backward(C.Plain, y, x)) == D.None
    let sg = C.Featured("Z", C.Feature("num", "sg", C.Empty))
    let pl = C.Featured("Z", C.Feature("num", "pl", C.Empty))
    expect R.substitute(C.Right, R.Both, f, C.Backward(C.Plain, y, sg)) == D.Some(C.Backward(C.Plain, x, sg))
    expect R.substitute(C.Right, R.Both, C.Backward(C.Plain, C.Forward(C.Plain, x, y), pl), C.Backward(C.Plain, y, sg)) == D.None
    let free_s = C.Restricted(".")
    let cross = C.Restricted("cross")
    let mixed = C.Backward(free_s, C.Forward(cross, x, y), z)
    expect R.substitute(C.Right, R.Both, mixed, C.Backward(cross, y, z)) == D.Some(C.Backward(free_s, x, z))
    expect R.substitute(C.Right, R.Both, mixed, C.Backward(C.Plain, y, z)) == D.None
    expect R.substitute(C.Right, R.Both, mixed, C.Backward(C.Restricted("*"), y, z)) == D.None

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

The [derivation tests](derivations.qvr.md) call the same operations through the proof checker, where the grammar's permission function determines which crossings are admitted.

## References

- Baldridge, J., & Kruijff, G.-J. M. (2003). Multi-modal combinatory categorial grammar. *Proceedings of the 10th Conference of the European Chapter of the Association for Computational Linguistics*, 211–218. [doi:10.3115/1067807.1067836](https://doi.org/10.3115/1067807.1067836)
- Kuhlmann, M., Koller, A., & Satta, G. (2010). The importance of rule restrictions in CCG. *Proceedings of the 48th Annual Meeting of the Association for Computational Linguistics*, 534–543. [aclanthology.org/P10-1055](https://aclanthology.org/P10-1055/)

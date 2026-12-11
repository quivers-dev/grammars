# Instantiating structural postulates

Moving a marked constituent to the left of its sister can change the position of
several words at once while preserving their order relative to one another. The
match that determines how to rearrange the subtrees thus also determines the
permutation of their lexical meanings.

## Matching the conclusion

Once the [structural language](structure.qvr.md) has established that each
variable occurs exactly once on each side of the postulate, we can match a `Slot`
against an entire subtree. The `Fork` and `Mark` patterns constrain its shape and
mode, and the resulting binding pairs the matched structure with the position of
its first hypothesis.

```qvr
import std.data as D
import tlg.structure as T
open T

family Binding : Type
    constructor Bound : Int * Structure * Int -> Binding

define capture(p : Pattern, x : Structure, start : Int) : D.Option[D.List[Binding]] !{} =
    case (p, x)
        (Slot(i), _) =>
            return D.Some(D.Cons(Bound(i, x, start), D.Nil))
        (Mark(m, child), Bracket(n, body)) if m == n =>
            let matched <- capture(child, body, start)
            return matched
        (Fork(m, l, r), Combine(n, a, b)) if m == n =>
            let length <- width(a)
            let left <- capture(l, a, start)
            let right <- capture(r, b, start + length)
            case (left, right)
                (D.Some(xs), D.Some(ys)) =>
                    let all <- D.append[Binding](xs, ys)
                    return D.Some(all)
                _ =>
                    return D.None
        _ =>
            return D.None
```

## Instantiating the premise

Each slot in the premise contributes the subtree it matched in the conclusion,
along with the interval of positions occupied by that subtree. Concatenating
these intervals in premise order gives the permutation used by [the semantic
interpretation](semantics.qvr.md). This allows us to change the form of a
postulate while leaving the interpretation fixed.

```qvr
define lookup(i : Int, env : D.List[Binding]) : D.Option[Structure * D.List[Int]] !{} =
    case env
        D.Nil =>
            return D.None
        D.Cons(Bound(j, x, start), rest) =>
            if i == j then
                let n <- width(x)
                let order <- D.range(start, start + n)
                return D.Some((x, order))
            else
                let result <- lookup(i, rest)
                return result

define build(p : Pattern, env : D.List[Binding]) : D.Option[Structure * D.List[Int]] !{} =
    case p
        Slot(i) =>
            let result <- lookup(i, env)
            return result
        Mark(m, child) =>
            let body <- build(child, env)
            case body
                D.Some((x, order)) =>
                    return D.Some((Bracket(m, x), order))
                D.None =>
                    return D.None
        Fork(m, l, r) =>
            let left <- build(l, env)
            let right <- build(r, env)
            case (left, right)
                (D.Some((x, xs)), D.Some((y, ys))) =>
                    let result <- combine(m, x, y)
                    let order <- D.append[Int](xs, ys)
                    return D.Some((result, order))
                _ =>
                    return D.None
```

## Calling the matcher

Given a validated postulate, `instantiate` returns `None` if the modes disagree
or if a required bracket or variable is missing. To check the calculus and the
sequent together, use `T.canonical`.

```qvr
#! For a validated postulate, the list gives the zero-based position in the
#! conclusion of each hypothesis in the premise.
export define instantiate(conclusion : Pattern, premise : Pattern, x : Structure) : D.Option[Structure * D.List[Int]] !{} =
    let ready <- capture(conclusion, x, 0)
    case ready
        D.Some(env) =>
            let result <- build(premise, env)
            return result
        D.None =>
            return D.None
```

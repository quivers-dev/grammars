---
title: "Locality and extraction"
description: "The Shortest Move Constraint on stores of movers and the policies that decide whether movers escape a specifier or adjunct."
---

Merge and Move in [`mg.operations`](operations.qvr.md) build stores of
movers, and the functions in this module decide which stores are allowed. The
bound on competing movers applies to every derived expression, and the
extraction policy decides how the store of a specifier or adjunct combines
with the store of the phrase that takes it. Both are fixed by the `Rules`
record of [`mg.chains`](chains.qvr.md#choosing-the-rules).

```qvr
import std.data as D
import mg.chains as M

open M
```

## Locality

The *Shortest Move Constraint* (SMC) of
[Stabler (1997)](https://doi.org/10.1007/BFb0052152) prohibits two chains of
one expression from competing for the same licensor. Writing
$\mathrm{exp}(\alpha)$ for the first licensee of a chain $\alpha$, the
constraint on a store is

$$
\bigl|\{\, i : \mathrm{exp}(\alpha_i) = {-}f \,\}\bigr| \leq 1
\quad \text{for every } f \in B,
$$

and `Capacity(k)` generalizes the bound from $1$ to $k$. The comparison uses
the exposed licensee alone. Two movers with matching exposed licensees compete
regardless of how the rest of their feature sequences differ, and regardless of
their subcategories.

It matters where the constraint is checked. An intermediate Move can expose a
licensee that another chain already bears, and so a grammar that checked the
store only after Merge would miss the resulting violation. The function
`derived` thus applies the bound to every derived expression, whichever
operation produced it, as the
[collision test](examples/conformance.qvr.md#a-collision-created-by-movement)
shows. `UniqueAtMove` instead tolerates competing chains until a licensor
looks for one of them, at which point neither can move.


```qvr
# Identification also takes the history of checking into account. An unvalued
# feature that has been checked retains its name and its position.
export define compatible_history(a : Tail, b : Tail) : Bool !{} =
    case (a, b)
        (Dotted(f, value, more), _) =>
            compatible_history(Checked(f, D.Some(value), more), b)
        (_, Dotted(f, value, more)) =>
            compatible_history(a, Checked(f, D.Some(value), more))
        (Checked(f, first, left), Checked(g, second, right)) if f == g =>
            case (first, second)
                (D.Some(x), D.Some(y)) if x != y =>
                    return false
                _ =>
                    compatible_history(left, right)
        _ =>
            Tail.eq(a, b)

# Compare exposed negative features, distinguishing a rightward licensee from an
# ordinary licensee of the same name.
export define matches(a : Tail, b : Tail) : Bool !{} =
    let left <- expose(a)
    let right <- expose(b)
    case (left[1], right[1])
        (Lce(x, _), Lce(y, _)) =>
            return x == y
        (Extrapose(x), Extrapose(y)) =>
            return x == y
        _ =>
            return false

export define occurrences(target : Tail, movers : D.List[Mover]) : Int !{} =
    case movers
        D.Nil =>
            return 0
        D.Cons(Waiting(_, _, features), rest) =>
            let more <- occurrences(target, rest)
            let same <- matches(target, features)
            return more + select(same, 1, 0)

define valid(limit : Locality, movers : D.List[Mover]) : Bool !{} =
    case (limit, movers)
        (Capacity(n), _) if n < 1 =>
            return false
        (_, D.Nil) =>
            return true
        (_, D.Cons(Waiting(_, _, features), rest)) =>
            let active <- matches(features, features)
            if not active then
                return false
            else
                case limit
                    Capacity(n) =>
                        let count <- occurrences(features, rest)
                        if count >= n then
                            return false
                        else
                            valid(limit, rest)
                    _ =>
                        valid(limit, rest)

#! Enforce the same bound on movers at each derived node, including nodes
#! introduced by operations such as Adjoin.
export define derived(rules : Rules, parts : Yield, features : Stack, movers : D.List[Mover]) : D.Option[Expression] !{} =
    let ok <- valid(rules.locality, movers)
    if ok then
        return D.Some(Expr(false, parts, features, movers))
    else
        return D.None

# Count matches from zero, skipping intervening movers with other exposed
# licensees.
export define extract(target : Tail, which : Int, full : Bool, movers : D.List[Mover]) : D.Option[Mover * D.List[Mover]] !{} =
    case movers
        D.Nil =>
            return D.None
        D.Cons(mover, rest) =>
            let Waiting(_, _, features) = mover
            let exposed <- matches(target, features)
            let entire <- compatible_history(target, features)
            let same = exposed && (not full || entire)
            if same && which == 0 then
                return D.Some((mover, rest))
            else
                let found <- extract(target, which - select(same, 1, 0), full, rest)
                case found
                    D.None =>
                        return D.None
                    D.Some(pair) =>
                        return D.Some((pair[0], D.Cons(mover, pair[1])))
```

## Extraction across a boundary

When a selector $\langle s \cdot {=}f\,\gamma, \mu \rangle$ merges with an
argument $\langle t \cdot f\,\delta, \nu \rangle$, the result has to combine
the two stores $\mu$ and $\nu$. A lexical selector has an empty store, and its
complement's movers pass through unchanged. For a derived selector, the
`specifiers` field chooses among three policies:

$$
\mu \oplus \nu =
\begin{cases}
\mu\,\nu & \text{under } \mathrm{Transparent},\\
\mu & \text{under } \mathrm{Island}, \text{ defined only if } \nu = \epsilon,\\
\mu & \text{under } \mathrm{Shared}, \text{ defined only if } \nu \text{ embeds in } \mu.
\end{cases}
$$

Under `Transparent`, the stores are concatenated, identifying only identical
[hypotheses](hypotheses.qvr.md); ordinary movers remain distinct even when they
have the same pronunciation. Under `Island`, the argument can itself move, but
nothing can move out of it.

Under `Shared`, $\nu$ *embeds in* $\mu$ when there is an injective map from the
chains of $\nu$ to the chains of $\mu$ that pairs each chain with one that has
the same remaining licensees and a compatible record of valuation. The matched
chains of $\nu$ are then discarded, so that one phrase in $\mu$ serves both
dependencies. A chain whose pronunciation is already fixed cannot be discarded.
[Coordination](coordination.qvr.md) uses the same test with the further
requirement that the map be a bijection.

The map has to be found by search. Suppose, for instance, that $\nu$ contains a
chain with an unvalued case feature and an accusative chain, and $\mu$ an
accusative and a nominative chain. Pairing the unvalued chain with the
accusative one would leave no partner for the other, though a full matching
exists. The function `shared` thus backtracks over the partners of each chain,
which the
[subset test](examples/conformance/extensions.qvr.md#a-subset-outside-coordination) and
the [agreement tests](examples/agreement.qvr.md#unvalued-and-absent-features)
exercise.

```qvr
#! Each mover dropped from the dependent must match a distinct chain of the
#! governor in its entire remaining stack. A covert mover cannot be dropped.
export define shared(governor : D.List[Mover], dependent : D.List[Mover], exact : Bool) : Bool !{} =
    case dependent
        D.Nil =>
            case governor
                D.Nil =>
                    return true
                _ =>
                    return not exact
        D.Cons(Waiting(Fixed, _, _), _) =>
            return false
        D.Cons(Waiting(Pending, _, target), rest) =>
            pair_with(target, 0, rest)
where
    define pair_with(target : Tail, index : Int, rest : D.List[Mover]) : Bool !{} =
        let remaining <- extract(target, index, true, governor)
        case remaining
            D.None =>
                return false
            D.Some(pair) =>
                let found <- shared(pair[1], rest, exact)
                if found then
                    return true
                else
                    pair_with(target, index + 1, rest)

#! The grammar can impose different extraction conditions on specifiers and
#! adjuncts.
export define inherit_movers(policy : Extraction, governor : D.List[Mover], dependent : D.List[Mover]) : D.Option[D.List[Mover]] !{} =
    case (policy, dependent)
        (_, D.Nil) =>
            return D.Some(governor)
        (Island, _) =>
            return D.None
        (Shared, _) =>
            let ok <- shared(governor, dependent, false)
            if ok then
                return D.Some(governor)
            else
                return D.None
        (Transparent, _) =>
            let joined <- unite(governor, dependent)
            return D.Some(joined)
where
    define unite(xs : D.List[Mover], ys : D.List[Mover]) : D.List[Mover] !{} =
        case xs
            D.Nil =>
                return ys
            D.Cons(item, rest) =>
                let more <- unite(rest, ys)
                case item
                    Waiting(Pending, "", Hypothesis(_, _, _)) =>
                        let duplicate <- D.member[Mover](Mover.eq, item, ys)
                        if duplicate then
                            return more
                        else
                            return D.Cons(item, more)
                    _ =>
                        return D.Cons(item, more)
```

## References

- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)

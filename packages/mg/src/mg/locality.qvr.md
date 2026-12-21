---
title: "Locality and extraction"
description: "The Shortest Move Constraint on stores of movers and the policies that decide whether movers escape a specifier or adjunct."
---

A grammar restricts which chains may wait to move at the same time and what may move out of a specifier or an adjunct. Merge and Move in [`mg.operations`](operations.qvr.md)
build stores of movers, and the functions in this module decide which stores
are allowed. The bound on competing movers applies to every derived
expression, and the extraction policy decides how the store of a specifier or
adjunct combines with the store of the phrase that takes it. Both are fields
of the `Rules` record of [`mg.chains`](chains.qvr.md#choosing-the-rules).

The module imports the standard data types and opens `mg.chains`, so that the
constructors of expressions, movers, and feature sequences appear unqualified
below.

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
constraint on a store $\alpha_1, \ldots, \alpha_k$ is

$$
\bigl|\{\, i : \mathrm{exp}(\alpha_i) = {-}f \,\}\bigr| \leq 1
\quad \text{for every } f \in B,
$$

and `Capacity(k)` generalizes the bound from $1$ to $k$. The comparison, which
`matches` implements, uses the exposed licensee alone. Two movers with matching
exposed licensees compete however the rest of their feature sequences differ,
and whatever their [subcategories](selection.qvr.md) and their record of
earlier checking. The one distinction that `matches` does draw is between an
ordinary licensee and a rightward licensee `Extrapose(f)` of the same name,
which do not compete with each other.

The constraint has to be checked at every step. An intermediate Move can
expose a licensee that another chain already bears, and so a grammar that
checked the store only after Merge would miss the resulting violation. The
function `derived` thus applies the bound to every derived expression,
whichever operation produced it, and the
[collision test](examples/conformance.qvr.md#a-collision-created-by-movement)
checks one such case. Under `UniqueAtMove`, `derived` imposes no bound, and
competing chains are tolerated until a licensor looks for one of them, at
which point neither can move.

The definitions below have the following contracts, none of which has an
effect.

- `matches(a, b)` holds just in case `a` and `b` expose licensees of the same
  kind and name. It is false when either exposes no licensee, and so
  `matches(a, a)` tests whether `a` exposes one.
- `occurrences(target, movers)` counts the movers whose exposed licensee
  matches that of `target`.
- `derived(rules, parts, features, movers)` returns the derived expression
  with those components, or `D.None` when the store is not allowed. A store is
  rejected under every setting of `locality` if one of its movers exposes no
  licensee, and under `Capacity(k)` if $k < 1$ or if more than $k$ movers
  expose the same licensee.
- `extract(target, which, full, movers)` removes the mover with index `which`,
  counting from zero, among those that match `target`, and returns it with the
  remaining movers in their original order. It returns `D.None` when fewer
  than `which + 1` movers match. With `full` set, a mover counts as a match
  only if `compatible_history` also holds.
- `compatible_history(a, b)` compares two entire licensee sequences. It holds
  just in case (i) the sequences are equal once their records of
  [case valuation](operations.qvr.md#case-valuation) are set aside and (ii)
  those records list the same features in the same order, with no two
  different values for one feature. A record with no value is compatible with
  any value.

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
    D.fold_left[Mover, Int](tally, 0, movers)
where
    define tally(total : Int, mover : Mover) : Int !{} =
        let Waiting(_, _, features) = mover
        let same <- matches(target, features)
        return total + select(same, 1, 0)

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

The example checks the two cases of `matches` that the list above
distinguishes. A licensee matches a tail that exposes a licensee of the same
name, whatever follows it, and it does not match a rightward licensee of that
name.

```qvr example
expect matches(a=Lce("k", End), b=Lce("k", Lce("wh", End)))
expect not matches(a=Lce("k", End), b=Extrapose("k"))
```

## Extraction across a boundary

When a selector $\langle s \cdot {=}f\,\gamma, \mu \rangle$ merges with an
argument $\langle t \cdot f\,\delta, \nu \rangle$, the result has to combine
the two stores $\mu$ and $\nu$. A lexical selector has an empty store, and its
complement's movers pass through unchanged. For a derived selector, the
`specifiers` field chooses among three policies, which the display defines
for a nonempty $\nu$. When $\nu$ is empty, the result is $\mu$ under every
policy.

$$
\mu \oplus \nu =
\begin{cases}
\mu\,\nu & \text{under } \mathrm{Transparent},\\
\mu & \text{under } \mathrm{Island}, \text{ defined only if } \nu = \epsilon,\\
\mu & \text{under } \mathrm{Shared}, \text{ defined only if } \nu \text{ embeds in } \mu.
\end{cases}
$$

Under `Transparent`, the stores are concatenated, and the only chains that are
identified are identical [hypotheses](hypotheses.qvr.md). Ordinary movers
remain distinct even when they have the same pronunciation and features. Under
`Island`, the argument can itself move, but nothing can move out of it.

Under `Shared`, $\nu$ *embeds in* $\mu$ when there is an injective map from the
chains of $\nu$ to the chains of $\mu$ that pairs each chain with one for
which `compatible_history` holds, that is, one with the same remaining
licensees and a compatible record of valuation. The matched chains of $\nu$
are then discarded, so that one phrase in $\mu$ satisfies both dependencies. A
chain whose pronunciation is already fixed cannot be discarded.
[Coordination](coordination.qvr.md) uses the same test with the further
requirement that the map be a bijection, which is what the `exact` argument of
`shared` requests.

The map has to be found by search. Suppose, for instance, that $\nu$ contains a
chain with an unvalued case feature and an accusative chain, and $\mu$ an
accusative and a nominative chain. Pairing the unvalued chain with the
accusative one would leave no partner for the other, though a full matching
exists. The function `shared` thus backtracks over the partners of each chain,
which is why it is written as an explicit recursion. The
[subset test](examples/conformance_extensions.qvr.md#a-subset-outside-coordination) and
the [agreement tests](examples/agreement.qvr.md#unvalued-and-absent-features)
check it on stores of one chain and of two chains, respectively.

The definitions below are `shared` and `inherit_movers`. The latter computes
$\mu \oplus \nu$ from a policy, the selector's store `governor`, and the
argument's store `dependent`, and returns `D.None` where the display leaves
the result undefined.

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

# Identical hypotheses are kept once, since a gap can be identified with
# another gap.
define unite(xs : D.List[Mover], ys : D.List[Mover]) : D.List[Mover] !{} =
    D.List.fold[Mover, D.List[Mover]](rest_of, keep, xs)
where
    define rest_of(nothing : Unit) : D.List[Mover] !{} =
        return ys
    define keep(item : Mover, more : D.List[Mover]) : D.List[Mover] !{} =
        case item
            Waiting(Pending, "", Hypothesis(_, _, _)) =>
                let duplicate <- D.member[Mover](Mover.eq, item, ys)
                if duplicate then
                    return more
                else
                    return D.Cons(item, more)
            _ =>
                return D.Cons(item, more)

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
```

## References

- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)

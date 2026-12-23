---
title: "Feature sequences"
description: "A compact quotation syntax for lexical feature sequences, with a checker that returns the corresponding stack of constructors."
---

A lexicon is easier to check when its entries read as they do in the literature. The constructors of
[`mg.chains`](chains.qvr.md#features-and-lexical-items) make every choice
explicit, and a lexicon written with them is long: the head that the
literature writes ${=}d\ {+}\mathit{wh}\ c$ is
`Sel(ByStatus, Separate, "d", Lic(Overt, "wh", Cat("c", End)))`. This module
provides a [notation](https://quivers.dev/reference/qvr/notation/) in which
the same head is quoted as `[| ="d" +"wh" "c" |]`, and a function that checks
a quotation and returns the corresponding `Stack`.

To use the notation, import `mg.notation as N` and open it with
`open notation N.Features`. Base features are string literals. A moving
argument might bear `[| "d" -"case" -"wh" |]`.

A quotation denotes a term of the abstract syntax `Sequence`, which the
declaration below defines. `Term` is the sort of feature sequences and `Name`
the sort of base features. Each constructor other than `Base` adds one feature
to a sequence: `Select`, `Left`, `Right`, `Strong`, `Weak`, and `Via` add it at
the front, and `Negative` adds a licensee at the end.

```qvr
import mg.chains as M
import std.data as D

export syntax Sequence
    sorts
        Term : object
        Name : data
    constructors
        Base : Name -> Term
        Select : Name, Term -> Term
        Left : Name, Term -> Term
        Right : Name, Term -> Term
        Strong : Name, Term -> Term
        Weak : Name, Term -> Term
        Via : Name, Term -> Term
        Negative : Term, Name -> Term
```

## Reading direction and polarity

The notation has one production for each kind of feature. With $n$ for a
quoted name and $R$ for a sequence, the table gives each production, its
reading, and the constructor of `mg.chains` to which
[`stack`](#checking-a-quotation) translates it.

| Notation | Reading | Constructor |
|---|---|---|
| `n` | category | `Cat` |
| `=n R` | selector, direction left to the grammar | `Sel` with `ByStatus` |
| `←n R` | selector, argument on the left | `Sel` with `OnLeft` |
| `→n R` | selector, argument on the right | `Sel` with `OnRight` |
| `+n R` | overt licensor | `Lic` with `Overt` |
| `~+n R` | covert licensor | `Lic` with `Covert` |
| `+n? R` | intermediate landing site | `Cycle` |
| `R -n` | licensee | `Lce` |

An equals sign leaves the direction of selection to the
[`order`](chains.qvr.md#choosing-the-rules) of the grammar, while an arrow
points to the side that the selected phrase occupies. A question mark after a
licensor, as in `+"wh"?`, marks a position through which a phrase moves
without checking its licensee (see
[case valuation](operations.qvr.md#case-valuation)). Every selector in the
notation is translated without incorporation, that is, with `Separate`.

The `notation` declaration below states these productions and their
precedence. A licensee binds more tightly than any positive feature, and the
positive features bind equally. Thus `="d" "v" -"f"` is a selector followed by
the category `"v" -"f"`; the licensee does not attach to the sequence that
begins with the selector.

```qvr
export notation Features for Sequence
    category : n => Base(n)
    structural : "=" n " " R => Select(n, R)
    before : "←" n " " R => Left(n, R)
    after : "→" n " " R => Right(n, R)
    overt : "+" n " " R => Strong(n, R)
    covert : "~+" n " " R => Weak(n, R)
    cyclic : "+" n "? " R => Via(n, R)
    licensee : R " -" n => Negative(R, n)
    licensee > structural
    structural = before
    structural = after
    structural = overt
    structural = covert
    structural = cyclic
```

## Checking a quotation

A well-formed feature sequence has all of its licensees after its category:

$$
\gamma \in \{{=}f, {+}f\}^{*} \cdot B \cdot \{{-}f\}^{*}.
$$

The notation alone does not guarantee this shape, since parentheses can attach
a licensee to a whole sequence, as in `(="d" "v") -"f"`. The function `stack`
translates a quotation by accumulating licensees until it reaches the
category, and it returns `D.None` if it reaches a selector or licensor while
licensees are pending, since accepting that order would require moving a
feature across another. A category can bear any number of licensees.

For a quotation that passes the check, `stack` returns `D.Some` of a `Stack`
that can be given directly to the
[chain operations](operations.qvr.md#merge). The exported `lexical` builds a
lexical expression from a pronunciation and a quotation in one step, by
applying [`mg.chains.lexical`](chains.qvr.md#choosing-the-rules) to the
result of `stack`, and it returns `D.None` exactly when `stack` does. The
helpers `read`, `select_side`, and `license` are private to the module.

```qvr
export define stack(term : Sequence.Term) : D.Option[M.Stack] !{} =
    read(term, M.End)

# `read` passes the licensees gathered so far down to the category that bears
# them. A fold works bottom up and would have to return a function of those
# licensees, which a function cannot build, so `read`, `select_side`, and
# `license` recurse through `stack` instead.
define read(term : Sequence.Term, tail : M.Tail) : D.Option[M.Stack] !{} =
    case (term, tail)
        (Base(n), _) =>
            return D.Some(M.Cat(n, tail))
        (Negative(rest, name), _) =>
            read(rest, M.Lce(name, tail))
        (Select(n, rest), M.End) =>
            select_side(M.ByStatus, n, rest)
        (Left(n, rest), M.End) =>
            select_side(M.OnLeft, n, rest)
        (Right(n, rest), M.End) =>
            select_side(M.OnRight, n, rest)
        (Strong(n, rest), M.End) =>
            license(M.Overt, n, rest)
        (Weak(n, rest), M.End) =>
            license(M.Covert, n, rest)
        (Via(n, rest), M.End) =>
            let checked <- stack(rest)
            case checked
                D.Some(features) =>
                    return D.Some(M.Cycle(n, features))
                _ =>
                    return D.None
        _ =>
            return D.None

define select_side(side : M.Side, name : String, rest : Sequence.Term) : D.Option[M.Stack] !{} =
    let checked <- stack(rest)
    case checked
        D.Some(features) =>
            return D.Some(M.Sel(side, M.Separate, name, features))
        _ =>
            return D.None

define license(strength : M.Strength, name : String, rest : Sequence.Term) : D.Option[M.Stack] !{} =
    let checked <- stack(rest)
    case checked
        D.Some(features) =>
            return D.Some(M.Lic(strength, name, features))
        _ =>
            return D.None

export define lexical(text : String, term : Sequence.Term) : D.Option[M.Expression] !{} =
    let checked <- stack(term)
    case checked
        D.Some(features) =>
            M.lexical(text, features)
        _ =>
            return D.None
```

The notation covers the features of the core formalism. The remaining
constructors of `Stack`, such as those for incorporation, valuation, and
adjunction, have no production and are written directly. For a lexicon in this
notation and the derivations it licenses, see the
[notation example](examples/notation.qvr.md).

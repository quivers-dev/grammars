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
fold `reader` and the helpers `selector`, `licensor`, and `cyclic` are private
to the module.

```qvr
deriving (Fold) for Sequence.Term

export define stack(term : Sequence.Term) : D.Option[M.Stack] !{} =
    let read <- reader(term)
    read(M.End)

# The fold gives each quotation a function from the licensees gathered below
# it to the checked stack: a licensee adds itself to the tail, a category
# takes the whole tail, and every other feature accepts only an empty tail.
define reader(term : Sequence.Term) : M.Tail -> D.Option[M.Stack] !{} =
    Sequence.Term.fold[M.Tail -> D.Option[M.Stack]](base, select, left, right, strong, weak, via, negative, term)
where
    define base(n : String) : M.Tail -> D.Option[M.Stack] !{} =
        return tail -> D.Some(M.Cat(n, tail))
    define select(fields : String * (M.Tail -> D.Option[M.Stack])) : M.Tail -> D.Option[M.Stack] !{} =
        let n = fields[0]
        let rest = fields[1]
        return tail -> selector(M.ByStatus, n, rest, tail)
    define left(fields : String * (M.Tail -> D.Option[M.Stack])) : M.Tail -> D.Option[M.Stack] !{} =
        let n = fields[0]
        let rest = fields[1]
        return tail -> selector(M.OnLeft, n, rest, tail)
    define right(fields : String * (M.Tail -> D.Option[M.Stack])) : M.Tail -> D.Option[M.Stack] !{} =
        let n = fields[0]
        let rest = fields[1]
        return tail -> selector(M.OnRight, n, rest, tail)
    define strong(fields : String * (M.Tail -> D.Option[M.Stack])) : M.Tail -> D.Option[M.Stack] !{} =
        let n = fields[0]
        let rest = fields[1]
        return tail -> licensor(M.Overt, n, rest, tail)
    define weak(fields : String * (M.Tail -> D.Option[M.Stack])) : M.Tail -> D.Option[M.Stack] !{} =
        let n = fields[0]
        let rest = fields[1]
        return tail -> licensor(M.Covert, n, rest, tail)
    define via(fields : String * (M.Tail -> D.Option[M.Stack])) : M.Tail -> D.Option[M.Stack] !{} =
        let n = fields[0]
        let rest = fields[1]
        return tail -> cyclic(n, rest, tail)
    define negative(fields : (M.Tail -> D.Option[M.Stack]) * String) : M.Tail -> D.Option[M.Stack] !{} =
        let rest = fields[0]
        let n = fields[1]
        return tail -> rest(M.Lce(n, tail))

define selector(side : M.Side, name : String, rest : M.Tail -> D.Option[M.Stack], tail : M.Tail) : D.Option[M.Stack] !{} =
    case tail
        M.End =>
            let checked <- rest(M.End)
            case checked
                D.Some(features) =>
                    return D.Some(M.Sel(side, M.Separate, name, features))
                _ =>
                    return D.None
        _ =>
            return D.None

define licensor(strength : M.Strength, name : String, rest : M.Tail -> D.Option[M.Stack], tail : M.Tail) : D.Option[M.Stack] !{} =
    case tail
        M.End =>
            let checked <- rest(M.End)
            case checked
                D.Some(features) =>
                    return D.Some(M.Lic(strength, name, features))
                _ =>
                    return D.None
        _ =>
            return D.None

define cyclic(name : String, rest : M.Tail -> D.Option[M.Stack], tail : M.Tail) : D.Option[M.Stack] !{} =
    case tail
        M.End =>
            let checked <- rest(M.End)
            case checked
                D.Some(features) =>
                    return D.Some(M.Cycle(name, features))
                _ =>
                    return D.None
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

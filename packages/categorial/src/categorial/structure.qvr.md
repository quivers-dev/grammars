---
title: "The argument structure of a category"
description: "Summarizes a category by its shape, spine, arity, order, polarity, and atom counts, independently of any deduction."
---

Some properties of a category do not depend on its full structure: how many arguments a verb seeks and in what order, whether a functor takes another functor as its argument, as a relative pronoun takes a clause that is missing a noun phrase, and whether the categories of the words in a sentence could combine into a sentence at all, whatever the rules. A [category](../categorial.qvr.md) is a tree of connectives, but each of these properties concerns only a summary of that tree.

This module answers such questions without reference to any deduction. It
defines (i) the *shape* of a category, which classifies its outermost
connective apart from direction and mode; (ii) its *spine*, which lists the
arguments that a functor seeks and the target it yields; (iii) its *order*,
which measures how deeply arguments are nested inside arguments; (iv) the
*polarity* of each occurrence of an atomic category; and (v) the *count* of
each atomic category, which every derivation in the Lambek calculus preserves
([van Benthem, 1991](https://doi.org/10.1016/S0049-237X%2809%29X7024-2)). As in
the root module, the result of either slash is written before its argument,
and $X \mid Y$ stands for a slash of either direction and any mode.

## Shapes

Order, polarity, and count are insensitive to the direction and mode of a
connective, and they treat the two constructors for a plain connective alike.
These three measures are thus defined over six shapes: an atomic category with
or without features, the unit, a unary operator applied to its body, a slash
with its result and argument, a product, and an additive connective. Since
`shape` is total and has one clause for each constructor of `Category`, an
operation defined by cases on shapes is defined for every category.

```qvr
import std.data as D
import categorial as C

export family Shape : Type deriving (Eq, Show)
    constructor Basic : String -> Shape
    constructor Unit : Shape
    constructor Modal : C.Category -> Shape
    constructor Residual : C.Category * C.Category -> Shape
    constructor Multiplicative : C.Category * C.Category -> Shape
    constructor Additive : C.Category * C.Category -> Shape

#! Classify the outermost connective of a category, disregarding its direction
#! and mode. A residual lists its result before its argument.
#! example "the six shapes":
#!     expect shape(C.Featured("NP", C.Feature("n", "sg", C.Empty))) == Basic("NP")
#!     expect shape(C.One) == Unit
#!     expect shape(C.Boxed(C.Restricted("i"), C.Atom("N"))) == Modal(C.Atom("N"))
#!     expect shape(C.Backward(C.Restricted("i"), C.Atom("S"), C.Atom("NP"))) == Residual(C.Atom("S"), C.Atom("NP"))
#!     expect shape(C.Tensor(C.Restricted("i"), C.Atom("A"), C.Atom("B"))) == Multiplicative(C.Atom("A"), C.Atom("B"))
#!     expect shape(C.Join(C.Atom("A"), C.Atom("B"))) == Additive(C.Atom("A"), C.Atom("B"))
export define shape(c : C.Category) : Shape !{} =
    case c
        C.Atom(x) =>
            return Basic(x)
        C.Featured(x, _) =>
            return Basic(x)
        C.One =>
            return Unit
        C.Diamond(_, x) =>
            return Modal(x)
        C.Boxed(_, x) =>
            return Modal(x)
        C.Forward(_, x, y) =>
            return Residual(x, y)
        C.Backward(_, x, y) =>
            return Residual(x, y)
        C.Tensor(_, x, y) =>
            return Multiplicative(x, y)
        C.Meet(x, y) =>
            return Additive(x, y)
        C.Join(x, y) =>
            return Additive(x, y)
```

## The spine

Consider *gives* in *Kim gives Sandy books*, which might be assigned
$((S \backslash NP) / NP) / NP$. This category seeks three arguments and yields
a sentence. In general, every category $X$ can be written in exactly one way as

$$
X = (\cdots(T \mid_n Y_n) \cdots) \mid_1 Y_1, \tag{1}
$$

where $n \ge 0$ and $T$ is not headed by a slash. $T$ is the *target* of $X$,
and the sequence $Y_1, \ldots, Y_n$, each paired with the direction and mode of
its slash, is the *spine* of $X$. The spine lists the arguments in the order in
which a functor of category $X$ combines with them, so that the outermost
argument comes first, and its length $n$ is the *arity* of $X$. Equivalently,
with $\varepsilon$ the empty sequence,

$$
\begin{aligned}
\mathrm{target}(X \mid Y) &= \mathrm{target}(X) & \mathrm{target}(T) &= T \\
\mathrm{arguments}(X \mid Y) &= (\mid, Y) \cdot \mathrm{arguments}(X) & \mathrm{arguments}(T) &= \varepsilon.
\end{aligned}
\tag{2}
$$

`curried` inverts this decomposition up to the choice of constructor for a
plain slash: it folds a spine back onto a target, so that
$\mathrm{curried}(\mathrm{target}(X), \mathrm{arguments}(X))$ is $X$ with each
plain slash on its spine written in its own constructor. The target and the
arguments themselves are returned as they were written.

The spine is the structure over which the root module states [harmonic
composition](rules.qvr.md#composition): a composition of degree $n$
requires the secondary functor to have arity at least $n$ and transfers the
first $n$ entries of its spine to the result. The spine does not extend into a
product, though. The category $S / (NP \bullet NP)$ has arity one, while the
category $(S / NP) / NP$ that the [currying
rules](rules.qvr.md#currying-a-product) derive from it has arity two.

The four operations below are total and pure, and each documented example
checks its operation on one or two categories.

```qvr
#! Return the category that remains once every argument on the spine has been
#! supplied.
#! example "a transitive verb yields a sentence":
#!     expect target(C.Forward(C.Plain, C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")), C.Atom("NP"))) == C.Atom("S")
#!     expect target(C.Tensor(C.Plain, C.Atom("NP"), C.Atom("NP"))) == C.Tensor(C.Plain, C.Atom("NP"), C.Atom("NP"))
export define target(c : C.Category) : C.Category !{} =
    let division <- C.unslash(c)
    case division
        D.Some((_, _, x, _)) =>
            let t <- target(x)
            return t
        D.None =>
            return c

#! List the arguments on the spine in the order in which the functor combines
#! with them, each with the direction and mode of its slash.
#! example "the object precedes the subject":
#!     expect arguments(C.Forward(C.Plain, C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")), C.Atom("PP"))) == D.Cons((C.Right, C.Plain, C.Atom("PP")), D.Cons((C.Left, C.Plain, C.Atom("NP")), D.Nil))
#!     expect arguments(C.Atom("NP")) == D.Nil
export define arguments(c : C.Category) : D.List[C.Direction * C.Mode * C.Category] !{} =
    let division <- C.unslash(c)
    case division
        D.Some((d, m, x, y)) =>
            let rest <- arguments(x)
            return D.Cons((d, m, y), rest)
        D.None =>
            return D.Nil

#! Count the arguments on the spine.
#! example "valence":
#!     expect arity(C.Atom("NP")) == 0
#!     expect arity(C.Forward(C.Plain, C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")), C.Atom("NP"))) == 2
#!     expect arity(C.Forward(C.Plain, C.Atom("S"), C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")))) == 1
export define arity(c : C.Category) : Int !{} =
    let spine <- arguments(c)
    let n <- D.length[C.Direction * C.Mode * C.Category](spine)
    return n

#! Build the category that seeks the listed arguments in order and then yields
#! the target.
#! example "rebuilding a transitive verb":
#!     expect curried(C.Atom("S"), D.Cons((C.Right, C.Plain, C.Atom("NP")), D.Cons((C.Left, C.Plain, C.Atom("NP")), D.Nil))) == C.Forward(C.Plain, C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")), C.Atom("NP"))
#!     expect curried(C.Atom("S"), D.Nil) == C.Atom("S")
export define curried(result : C.Category, spine : D.List[C.Direction * C.Mode * C.Category]) : C.Category !{} =
    let innermost_first <- D.reverse[C.Direction * C.Mode * C.Category](spine)
    D.fold_left[C.Direction * C.Mode * C.Category, C.Category](wrap, result, innermost_first)
where
    define wrap(inner : C.Category, argument : C.Direction * C.Mode * C.Category) : C.Category !{} =
        let (d, m, y) = argument
        C.slash(d, m, inner, y)
```

## Order

A verb seeks arguments that are themselves complete, but a relative pronoun
like *who* in *the dog who Kim likes* seeks a clause that is missing a noun
phrase, as in $(N \backslash N) / (S / NP)$. The order of a category
distinguishes these cases. It is defined in (3), where the clause for the
slashes is the usual one for categories built from slashes alone.

$$
\begin{aligned}
\mathrm{ord}(p) = \mathrm{ord}(p[\phi]) = \mathrm{ord}(I) &= 0 \\
\mathrm{ord}(X \mid Y) &= \max(\mathrm{ord}(X),\ \mathrm{ord}(Y) + 1) \\
\mathrm{ord}(X \bullet Y) = \mathrm{ord}(X \wedge Y) = \mathrm{ord}(X \vee Y) &= \max(\mathrm{ord}(X),\ \mathrm{ord}(Y)) \\
\mathrm{ord}(\Diamond X) = \mathrm{ord}(\Box X) &= \mathrm{ord}(X)
\end{aligned}
\tag{3}
$$

The last two lines of (3) are our extension of the definition to the remaining
connectives. They assume that only a slash embeds an argument, and so a
product, an additive connective, or a unary operator contributes no depth of
its own. In terms of (1), the order of a functor exceeds the order of each of
its arguments:

$$
\mathrm{ord}(X) = \max\bigl(\mathrm{ord}(T),\ \max_{1 \le i \le n} \mathrm{ord}(Y_i) + 1\bigr). \tag{4}
$$

An intransitive or transitive verb thus has order one, while the relative
pronoun above has order two, as does the category $S / (S \backslash NP)$ that
[type
raising](https://en.wikipedia.org/wiki/Combinatory_categorial_grammar#Type-raising_combinators)
assigns to a subject. Categories of order two or more tend to be those involved
in extraction and in quantifier scope, since these constructions require a
functor to bind an argument position inside its own argument.

`order` computes (3) by cases on the shape of its argument. The [structure
examples](examples/structure.qvr.md) check (4) on particular categories by
computing the order a second time from the spine.

```qvr
define larger(a : Int, b : Int) : Int !{} =
    if a < b then
        return b
    else
        return a

#! Return the depth to which arguments are nested inside arguments.
#! example "raising a subject increases its order":
#!     expect order(C.Atom("NP")) == 0
#!     expect order(C.Forward(C.Plain, C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")), C.Atom("NP"))) == 1
#!     expect order(C.Forward(C.Plain, C.Atom("S"), C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")))) == 2
#!     expect order(C.Tensor(C.Plain, C.Atom("NP"), C.Forward(C.Plain, C.Atom("S"), C.Atom("NP")))) == 1
export define order(c : C.Category) : Int !{} =
    let s <- shape(c)
    case s
        Basic(_) =>
            return 0
        Unit =>
            return 0
        Modal(x) =>
            let n <- order(x)
            return n
        Residual(x, y) =>
            let n <- order(x)
            let k <- order(y)
            let deeper <- larger(n, k + 1)
            return deeper
        Multiplicative(x, y) =>
            let n <- order(x)
            let k <- order(y)
            let deeper <- larger(n, k)
            return deeper
        Additive(x, y) =>
            let n <- order(x)
            let k <- order(y)
            let deeper <- larger(n, k)
            return deeper
```

## Polarity

In $(N \backslash N) / (S / NP)$, the relative pronoun seeks a clause that
itself seeks a noun phrase, and so the pronoun must fill the position that the
clause leaves open. The polarity of an occurrence records this difference from
a noun phrase that the pronoun would consume. An occurrence of an atomic
category is *positive* if it lies in the argument of an even number of slashes
and *negative* otherwise, a distinction that corresponds to the one between
[covariant and contravariant
positions](https://en.wikipedia.org/wiki/Covariance_and_contravariance_(computer_science))
in a function type. The root of a category is positive, the argument of a slash
has the opposite polarity from the slash itself, and every other operand has
the same polarity as its connective.

`occurrences` lists the atomic categories in a category from left to right in
the order of the constructors, that is, with the result of a slash before its
argument. For the relative pronoun, it returns $N^{+}$, $N^{-}$, $S^{-}$, and
$NP^{+}$: the pronoun yields a noun modifier, consumes a noun and a clause, and
provides the noun phrase that corresponds to the gap. A featured atom is listed
under its name, and the unit contributes no occurrence.

```qvr
export family Polarity : Type deriving (Eq, Ord, Show)
    constructor Positive : Polarity
    constructor Negative : Polarity

#! Exchange the two polarities.
export define opposite(p : Polarity) : Polarity !{} =
    case p
        Positive =>
            return Negative
        Negative =>
            return Positive

define signed(c : C.Category, p : Polarity) : D.List[Polarity * String] !{} =
    let s <- shape(c)
    case s
        Basic(x) =>
            return D.Cons((p, x), D.Nil)
        Unit =>
            return D.Nil
        Modal(x) =>
            let inner <- signed(x, p)
            return inner
        Residual(x, y) =>
            let q <- opposite(p)
            let produced <- signed(x, p)
            let consumed <- signed(y, q)
            let both <- D.append[Polarity * String](produced, consumed)
            return both
        Multiplicative(x, y) =>
            let first <- signed(x, p)
            let second <- signed(y, p)
            let both <- D.append[Polarity * String](first, second)
            return both
        Additive(x, y) =>
            let first <- signed(x, p)
            let second <- signed(y, p)
            let both <- D.append[Polarity * String](first, second)
            return both

#! List the occurrences of atomic categories with their polarities, visiting
#! the operands of each connective in the order of its constructor.
#! example "an argument of an argument is positive":
#!     expect occurrences(C.Backward(C.Plain, C.Atom("S"), C.Atom("NP"))) == D.Cons((Positive, "S"), D.Cons((Negative, "NP"), D.Nil))
#!     expect occurrences(C.Forward(C.Plain, C.Atom("S"), C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")))) == D.Cons((Positive, "S"), D.Cons((Negative, "S"), D.Cons((Positive, "NP"), D.Nil)))
#!     expect occurrences(C.One) == D.Nil
export define occurrences(c : C.Category) : D.List[Polarity * String] !{} =
    signed(c, Positive)
```

## Counting atoms

*The sleeps* can be seen not to be a sentence without trying any rule, since
the determiner $NP / N$ requires a noun and the input contains none. The count
of [van Benthem (1991)](https://doi.org/10.1016/S0049-237X%2809%29X7024-2)
makes this reasoning general. For an atomic category $p$, the count
$\mathrm{count}_p(X)$ is the number of positive occurrences of $p$ in $X$ minus
the number of negative ones, or equivalently

$$
\begin{aligned}
\mathrm{count}_p(q) = \mathrm{count}_p(q[\phi]) &= [p = q] & \mathrm{count}_p(I) &= 0 \\
\mathrm{count}_p(X \mid Y) &= \mathrm{count}_p(X) - \mathrm{count}_p(Y) & \mathrm{count}_p(X \bullet Y) &= \mathrm{count}_p(X) + \mathrm{count}_p(Y) \\
\mathrm{count}_p(\Diamond X) = \mathrm{count}_p(\Box X) &= \mathrm{count}_p(X),
\end{aligned}
\tag{5}
$$

where $[p = q]$ is $1$ if $p$ and $q$ are the same atomic category and $0$
otherwise. A sequent with antecedents $X_1, \ldots, X_n$ and succedent $Y$ is
*balanced* if

$$
\sum_{i = 1}^{n} \mathrm{count}_p(X_i) = \mathrm{count}_p(Y) \quad \text{for every atomic category } p. \tag{6}
$$

Every sequent derivable in the Lambek calculus is balanced, since each inference
preserves (6). For application, for instance,
$\mathrm{count}_p(X / Y) + \mathrm{count}_p(Y) = \mathrm{count}_p(X)$ by the
clause for the slash. The same holds of every rule in the signatures of the
[root module](../categorial.qvr.md): composition cancels the counts of the
shared category $Y$, forming a product adds the counts of its factors, and
currying replaces
$\mathrm{count}_p(X) - (\mathrm{count}_p(A) + \mathrm{count}_p(B))$ with an
equal difference. A sentence can thus be derived by those rules only if the
categories of its words balance against the category of the sentence. This
argument is given in prose only: the package checks balance on instances of
each rule and does not prove the invariant.

`count` returns the count of one atomic category. `counts` returns the count
of every atomic category at once as a finite map that omits the atomic
categories whose count is zero. Two categories thus have the same counts just
in case they have equal maps, and `balanced` compares the map for the
antecedents taken together with the map for the succedent. Since features and
modes play no role in (5), a category and its unification with another always
have the same counts.

```qvr
define weight(p : Polarity) : Int !{} =
    case p
        Positive =>
            return 1
        Negative =>
            return 0 - 1

#! Subtract the number of negative occurrences of an atomic category from the
#! number of its positive occurrences.
#! example "a raised subject still counts as one noun phrase":
#!     expect count("NP", C.Forward(C.Plain, C.Atom("S"), C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")))) == 1
#!     expect count("S", C.Forward(C.Plain, C.Atom("S"), C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")))) == 0
#!     expect count("NP", C.Backward(C.Plain, C.Atom("S"), C.Atom("NP"))) == 0 - 1
#!     expect count("PP", C.Backward(C.Plain, C.Atom("S"), C.Atom("NP"))) == 0
export define count(atom : String, c : C.Category) : Int !{} =
    let found <- occurrences(c)
    let total <- D.fold_left[Polarity * String, Int](add, 0, found)
    return total
where
    define add(sum : Int, occurrence : Polarity * String) : Int !{} =
        if occurrence[1] == atom then
            let w <- weight(occurrence[0])
            return sum + w
        else
            return sum

define nonzero(atom : String, n : Int) : Bool !{} =
    return n != 0

define tally(found : D.List[Polarity * String]) : D.FiniteMap[String, Int] !{} =
    let sums <- D.fold_left[Polarity * String, D.FiniteMap[String, Int]](add, D.MapNil, found)
    let kept <- D.map_filter[String, Int](nonzero, sums)
    return kept
where
    define add(m : D.FiniteMap[String, Int], occurrence : Polarity * String) : D.FiniteMap[String, Int] !{} =
        let w <- weight(occurrence[0])
        let next <- D.map_insert_with[String, Int](D.ord_string, D.add_int, occurrence[1], w, m)
        return next

#! Map each atomic category whose count is nonzero to that count.
#! example "the count vector of a verb phrase":
#!     expect counts(C.Backward(C.Plain, C.Atom("S"), C.Atom("NP"))) == D.MapCons("NP", 0 - 1, D.MapCons("S", 1, D.MapNil))
#!     expect counts(C.Forward(C.Plain, C.Atom("N"), C.Atom("N"))) == D.MapNil
export define counts(c : C.Category) : D.FiniteMap[String, Int] !{} =
    let found <- occurrences(c)
    let m <- tally(found)
    return m

define all_occurrences(cs : D.List[C.Category]) : D.List[Polarity * String] !{} =
    let each <- D.List.map[C.Category, D.List[Polarity * String]](occurrences, cs)
    D.concat[Polarity * String](each)

#! Check that every atomic category has the same count in the antecedents,
#! taken together, as in the succedent.
#! example "application balances and a missing noun does not":
#!     expect balanced(D.Cons(C.Atom("NP"), D.Cons(C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")), D.Nil)), C.Atom("S"))
#!     expect balanced(D.Cons(C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")), D.Cons(C.Atom("NP"), D.Nil)), C.Atom("S"))
#!     expect not balanced(D.Cons(C.Forward(C.Plain, C.Atom("NP"), C.Atom("N")), D.Cons(C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")), D.Nil)), C.Atom("S"))
export define balanced(antecedents : D.List[C.Category], succedent : C.Category) : Bool !{} =
    let found <- all_occurrences(antecedents)
    let supplied <- tally(found)
    let required <- counts(succedent)
    let same <- D.FiniteMap.eq[String, Int](D.eq_string, D.eq_int, supplied, required)
    return same

```

## The limits of the invariant

There are two respects in which balance falls short of derivability. First, for
the categories that (5) covers, it is necessary but not sufficient, since the
count is insensitive to the order of the antecedents and to the direction of
each slash: *sleeps Kim* is balanced for the same reason that *Kim sleeps* is,
though only the latter is derivable. The invariant would hold equally of a
calculus in which the antecedents could be permuted freely, and so a balanced
sequence of categories must still be parsed.

Second, (5) has no clause for the additive connectives, and none could be
added. The antecedent $X \wedge Y$ derives the succedent $X$ and, equally, the
succedent $Y$ ([Kanazawa, 1992](https://doi.org/10.1007/BF00171695)), and so a
count that every derivation preserved would have to assign $X \wedge Y$, $X$,
and $Y$ the same value.

A potential worry is thus that `count` and `balanced` accept categories
containing $\wedge$ and $\vee$ at all. We keep them total because polarity is
well defined for every category: an additive connective passes its polarity to
both operands, and `count` reports the resulting difference. While this
difference is a faithful summary of the occurrences, it cannot bear on
derivability, and so `multiplicative` should hold of every category in a
sequent before an imbalance is taken to refute it.

```qvr
#! Check that a category contains neither additive connective.
#! example "a conjunction of categories is additive":
#!     expect multiplicative(C.Forward(C.Plain, C.Tensor(C.Plain, C.Atom("A"), C.One), C.Diamond(C.Plain, C.Atom("B"))))
#!     expect not multiplicative(C.Forward(C.Plain, C.Atom("S"), C.Meet(C.Atom("NP"), C.Atom("PP"))))
export define multiplicative(c : C.Category) : Bool !{} =
    let s <- shape(c)
    case s
        Basic(_) =>
            return true
        Unit =>
            return true
        Modal(x) =>
            let ok <- multiplicative(x)
            return ok
        Residual(x, y) =>
            let ok <- both_multiplicative(x, y)
            return ok
        Multiplicative(x, y) =>
            let ok <- both_multiplicative(x, y)
            return ok
        Additive(_, _) =>
            return false

define both_multiplicative(x : C.Category, y : C.Category) : Bool !{} =
    let first <- multiplicative(x)
    if first then
        let second <- multiplicative(y)
        return second
    else
        return false
```

The [structure examples](examples/structure.qvr.md) apply these measures to
verbs, raised subjects, and relative pronouns, and they compare the result of
`balanced` with the number of derivations that a deduction finds. The spine is
built from [`slash` and
`unslash`](category.qvr.md#slashes-and-their-arguments). When every plain
slash of a category lies on its spine and its bundles are already in canonical
form, the category that `curried` reconstructs is the one that
[`canonical`](compatibility.qvr.md#testing-compatibility) returns.

## References

- Kanazawa, M. (1992). The Lambek calculus enriched with additional connectives. *Journal of Logic, Language and Information*, 1(2), 141–171. [doi:10.1007/BF00171695](https://doi.org/10.1007/BF00171695)
- van Benthem, J. (1991). *Language in action: Categories, lambdas and dynamic logic* (Studies in Logic and the Foundations of Mathematics, Vol. 130). North-Holland. [doi:10.1016/S0049-237X(09)X7024-2](https://doi.org/10.1016/S0049-237X%2809%29X7024-2)

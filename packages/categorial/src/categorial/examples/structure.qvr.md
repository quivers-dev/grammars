---
title: "Structural measures of lexical categories"
description: "Computes spines, order, polarity, and atom counts for four lexical categories and relates count balance to derivability."
---

A lexical category alone determines a good deal about what its word can do in a sentence. The category of *likes* fixes how many arguments the verb takes and
on which sides, and the category of the relative pronoun in *the dog who Kim
likes* requires its clause to be missing a noun phrase. This example applies the
[structural measures](../structure.qvr.md) to the four categories in (1) and
then compares what the measures say with the sequences of words that a small
grammar derives.

$$
\begin{aligned}
\textit{sleeps} &: S \backslash NP & \textit{likes} &: (S \backslash NP) / NP \\
\textit{who} &: (N \backslash N) / (S / NP) & \textit{Kim} \text{ (raised)} &: S / (S \backslash NP)
\end{aligned}
\tag{1}
$$

## Spines

The spine of *likes* lists its object before its subject, since the verb
combines with the object first. Decomposing a category into its target and
spine and rebuilding it should return the original category. The test
checks this for two of the categories in (1), for a slash that bears a mode,
and for a product, whose spine is empty, and it checks the target and spine of
the relative pronoun directly.

```qvr
import std.data as D
import std.semiring
import categorial as C
import categorial.structure as T

define np() : C.Category !{} =
    return C.Atom("NP")

define n() : C.Category !{} =
    return C.Atom("N")

define s() : C.Category !{} =
    return C.Atom("S")

define verb_phrase() : C.Category !{} =
    return C.Backward(C.Plain, C.Atom("S"), C.Atom("NP"))

define transitive() : C.Category !{} =
    return C.Forward(C.Plain, C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")), C.Atom("NP"))

define raised() : C.Category !{} =
    return C.Forward(C.Plain, C.Atom("S"), C.Backward(C.Plain, C.Atom("S"), C.Atom("NP")))

define relativizer() : C.Category !{} =
    return C.Forward(C.Plain, C.Backward(C.Plain, C.Atom("N"), C.Atom("N")), C.Forward(C.Plain, C.Atom("S"), C.Atom("NP")))

define respine(c : C.Category) : C.Category !{} =
    let t <- T.target(c)
    let spine <- T.arguments(c)
    T.curried(t, spine)

test "a spine determines its category" =
    expect respine(transitive()) == transitive()
    expect respine(relativizer()) == relativizer()
    expect respine(C.Backward(C.Restricted("*"), s(), np())) == C.Backward(C.Restricted("*"), s(), np())
    expect respine(C.Tensor(C.Plain, np(), verb_phrase())) == C.Tensor(C.Plain, np(), verb_phrase())
    expect T.arity(C.Tensor(C.Plain, np(), verb_phrase())) == 0
    expect T.target(relativizer()) == n()
    expect T.arguments(relativizer()) == D.Cons((C.Right, C.Plain, C.Forward(C.Plain, s(), np())), D.Cons((C.Left, C.Plain, n()), D.Nil))
```

## Order

The verbs in (1) have order one, and both the raised subject and the relative
pronoun have order two. To check the recursive definition against equation (4)
of the module, `order_from_spine` computes the order a second time as the
maximum of the order of the target and one more than the order of each
argument. The first test requires the two to agree on three of the categories
in (1) and on one category that contains a product and a unary operator. The
comparison is not fully independent, since `order_from_spine` calls `order` on
the target and on each argument.

```qvr
define deepest(spine : D.List[C.Direction * C.Mode * C.Category], least : Int) : Int !{} =
    case spine
        D.Nil =>
            return least
        D.Cons((_, _, y), rest) =>
            let k <- T.order(y)
            let others <- deepest(rest, least)
            if others < k + 1 then
                return k + 1
            else
                return others

define order_from_spine(c : C.Category) : Int !{} =
    let t <- T.target(c)
    let least <- T.order(t)
    let spine <- T.arguments(c)
    deepest(spine, least)

test "the order of a functor exceeds the order of each argument" =
    expect T.order(np()) == 0
    expect T.order(verb_phrase()) == 1
    expect T.order(transitive()) == 1
    expect T.order(raised()) == 2
    expect T.order(relativizer()) == 2
    expect T.order(C.Forward(C.Plain, s(), raised())) == 3
    expect order_from_spine(transitive()) == T.order(transitive())
    expect order_from_spine(raised()) == T.order(raised())
    expect order_from_spine(relativizer()) == T.order(relativizer())
    expect order_from_spine(C.Forward(C.Plain, C.Tensor(C.Plain, np(), raised()), C.Boxed(C.Plain, verb_phrase()))) == 2
    expect T.order(C.Forward(C.Plain, C.Tensor(C.Plain, np(), raised()), C.Boxed(C.Plain, verb_phrase()))) == 2

test "a modality or a product adds no depth of its own" =
    expect T.order(C.Diamond(C.Restricted("i"), verb_phrase())) == 1
    expect T.order(C.Tensor(C.Plain, raised(), np())) == 2
    expect T.order(C.Meet(np(), verb_phrase())) == 1
    expect T.order(C.One) == 0
```

## Polarity and counts

In the category of *who*, the noun phrase occurs positively: the pronoun
provides the noun phrase that its clause lacks. In the category of *likes*,
both noun phrases occur negatively, and so the count of `NP` is $-2$. The test
below checks these occurrences and counts, along with one instance of the
involution of `opposite`.

```qvr
test "the gap of a relative clause is a positive occurrence" =
    expect T.occurrences(relativizer()) == D.Cons((T.Positive, "N"), D.Cons((T.Negative, "N"), D.Cons((T.Negative, "S"), D.Cons((T.Positive, "NP"), D.Nil))))
    expect T.occurrences(transitive()) == D.Cons((T.Positive, "S"), D.Cons((T.Negative, "NP"), D.Cons((T.Negative, "NP"), D.Nil)))
    expect T.count("NP", relativizer()) == 1
    expect T.count("NP", transitive()) == 0 - 2
    expect T.count("N", relativizer()) == 0
    expect T.opposite(T.opposite(T.Negative)) == T.Negative
```

## Balance

Each rule of the [root module](../../categorial.qvr.md) should preserve the
count of every atomic category, as should the other inferences of the Lambek
calculus and its extension with unary operators. The first test checks one
instance each of the former (application to a transitive verb, forward and
backward composition, and the formation and currying of a product) and of the
latter (type raising, the unit, and a pair of unary operators that cancel).

The second test checks what `balanced` rejects. In *the sleeps*, the determiner
leaves a deficit of one noun, which `counts` reports directly. A sequence of
two noun phrases has a surplus, a composition whose functors do not share a
category is unbalanced in two atomic categories at once, and lowering a raised
subject to a verb phrase reverses the sign of a count.

The last two tests check that a feature and a mode do not affect a count and
that `multiplicative` rejects a category containing an additive connective.
The sequent from $NP \wedge PP$ to $NP$ in the last test is derivable but
unbalanced, which is why the invariant does not extend to such categories.

```qvr
define pair(a : C.Category, b : C.Category) : D.List[C.Category] !{} =
    return D.Cons(a, D.Cons(b, D.Nil))

define one(a : C.Category) : D.List[C.Category] !{} =
    return D.Cons(a, D.Nil)

test "application, composition, raising, and currying preserve every count" =
    let x = C.Atom("X")
    let y = C.Atom("Y")
    let z = C.Atom("Z")
    expect T.balanced(D.Cons(np(), pair(transitive(), np())), s())
    expect T.balanced(pair(C.Forward(C.Plain, x, y), C.Forward(C.Plain, y, z)), C.Forward(C.Plain, x, z))
    expect T.balanced(pair(C.Backward(C.Plain, y, z), C.Backward(C.Plain, x, y)), C.Backward(C.Plain, x, z))
    expect T.balanced(one(np()), raised())
    expect T.balanced(pair(x, y), C.Tensor(C.Plain, x, y))
    expect T.balanced(one(C.Forward(C.Plain, z, C.Tensor(C.Plain, x, y))), C.Forward(C.Plain, C.Forward(C.Plain, z, y), x))
    expect T.balanced(one(C.Backward(C.Plain, z, C.Tensor(C.Plain, x, y))), C.Backward(C.Plain, C.Backward(C.Plain, z, x), y))
    expect T.balanced(D.Nil, C.One)
    expect T.balanced(one(C.Diamond(C.Plain, C.Boxed(C.Plain, x))), x)

test "an unbalanced sequent has a surplus or a deficit of some atom" =
    let x = C.Atom("X")
    let y = C.Atom("Y")
    let z = C.Atom("Z")
    expect not T.balanced(pair(C.Forward(C.Plain, np(), n()), verb_phrase()), s())
    expect T.counts(C.Tensor(C.Plain, C.Forward(C.Plain, np(), n()), verb_phrase())) == D.MapCons("N", 0 - 1, D.MapCons("S", 1, D.MapNil))
    expect not T.balanced(pair(np(), np()), np())
    expect not T.balanced(pair(C.Forward(C.Plain, x, y), C.Forward(C.Plain, z, y)), C.Forward(C.Plain, x, z))
    expect not T.balanced(one(raised()), verb_phrase())
    expect not T.balanced(D.Nil, np())

test "features and modes do not affect a count" =
    let plural = C.Featured("NP", C.Last("number", "pl"))
    expect T.balanced(pair(plural, C.Backward(C.Restricted("*"), s(), np())), s())
    expect T.counts(plural) == T.counts(np())

test "an additive connective falls outside the invariant" =
    let either = C.Meet(np(), C.Atom("PP"))
    expect not T.balanced(one(either), np())
    expect not T.multiplicative(either)
    expect T.multiplicative(relativizer())
    expect not T.multiplicative(C.Boxed(C.Plain, C.Forward(C.Plain, s(), C.Join(np(), n()))))
```

## Outermost connectives

The operands of a shape need not be categories. `connective` replaces each
operand of the shape of a category with the value `unit` of the type `Unit`, and
the resulting `T.Shape[Unit]` records only the outermost connective. The
multiplicative unit has no operands, and its shape is the constructor `T.Unit`,
which the qualifier distinguishes from the type.

The test checks the unit, a unary operator, and a transitive verb. It also
checks that a raised subject and a verb phrase, both headed by a slash, have
the same outermost connective.

```qvr
define connective(c : C.Category) : T.Shape[Unit] !{} =
    let view <- T.shape(c)
    case view
        T.Basic(name) =>
            return T.Basic(name)
        T.Unit =>
            return T.Unit
        T.Modal(_) =>
            return T.Modal(unit)
        T.Residual(_, _) =>
            return T.Residual(unit, unit)
        T.Multiplicative(_, _) =>
            return T.Multiplicative(unit, unit)
        T.Additive(_, _) =>
            return T.Additive(unit, unit)

test "a shape without its operands is the outermost connective" =
    expect connective(C.One) == T.Unit
    expect connective(C.Diamond(C.Plain, C.One)) == T.Modal(unit)
    expect connective(transitive()) == T.Residual(unit, unit)
    expect connective(raised()) == connective(verb_phrase())
```

## Balance and derivations

The last test compares the result of `balanced` with the number of derivations
that a deduction with both rules of application finds, using the lexicon of the
[application example](application.qvr.md). For *Kim sleeps*, the sequence is
balanced and has one derivation. For *the sleeps*, it is unbalanced and has
none. For *sleeps Kim*, it is balanced and has none, since the count is
insensitive to the side on which the verb seeks its subject.

```qvr
object Word : FinSet 4
object Score : Real 1

deduction signature Nominal
    extends C.Categorial
    atoms NP, N

lexicon Words for Nominal
    atoms kim, sleeps, the, dog
    "Kim" : NP = kim
    "sleeps" : Bwd(S, NP) = sleeps
    "the" : Fwd(NP, N) = the
    "dog" : N = dog

deduction English[W = std.semiring.Counting] : Word -> Word [start=S, depth=3]
    extends Nominal, C.Application
    lexicon Words

program derivations : Word -> Score
    let chart = parse(English, sentence)
    score count = chart.goal_weight()
    return count

test "balance is necessary for a derivation but not sufficient" [numbers=float64] =
    expect T.balanced(pair(np(), verb_phrase()), s())
    expect derivations(sentence=["Kim", "sleeps"]) == 1 within 1e-9
    expect T.balanced(pair(verb_phrase(), np()), s())
    expect derivations(sentence=["sleeps", "Kim"]) == 0 within 1e-9
    expect not T.balanced(pair(C.Forward(C.Plain, np(), n()), verb_phrase()), s())
    expect derivations(sentence=["the", "sleeps"]) == 0 within 1e-9
```

For categories without additive connectives, an imbalance thus rules out a
derivation, while balance leaves the question open. A parser can use the count
to reject a sequence of lexical categories before building a chart, and the
deduction then decides the sequences that pass.

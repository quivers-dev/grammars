# First-order multiplicative intuitionistic linear logic

Suppose a verb selects a noun phrase ending where the verb begins. In first-order
multiplicative intuitionistic linear logic (MILL1), we can represent the two
endpoints of the noun phrase as arguments of a predicate, fixing the second and
universally quantifying over the first. This allows us to ask independently (i)
whether adjacent constituents agree on the position of their shared boundary and
(ii) whether the proof uses each lexical occurrence exactly once.

For the natural deductions in [Moot (2013, §2, Table
2)](https://arxiv.org/abs/1305.6238), both conditions can be checked on a
proposed proof. The [worked proofs](examples/first_order.qvr.md) illustrate how
the scope of a quantifier bears on the translation of Lambek categories and on
the analysis of a discontinuous dependency.

## Terms and formulas

We identify a predicate or function symbol by its name and arity, representing
its arguments by a list terminating in `End`. This allows us to represent a
constant as a function with an empty argument list, as well as to construct the
successor terms of §6 and the four-place predicates of §3.3.

The two quantifiers bind variables of the term sort, with `Logic.Term.var(0)`
referring to the nearest enclosing binder in either case. Quivers generates the
corresponding operations for capture-avoiding substitution.

```qvr
import std.data as D
import categorial as C

export syntax Logic
    sorts
        Term : object
        Args : object
        Formula : object
        Name : data
    constructors
        Fun : Name, Args -> Term
        End : -> Args
        Arg : Term, Args -> Args
        Pred : Name, Args -> Formula
        Tensor : Formula, Formula -> Formula
        Implies : Formula, Formula -> Formula
        All : (x : Term).Formula -> Formula
        Exists : (x : Term).Formula -> Formula

export define constant(name : String) : Logic.Term !{} =
    return Fun(name, End)

export define span(name : String, l : Logic.Term, r : Logic.Term) : Logic.Formula !{} =
    return Pred(name, Arg(l, Arg(r, End)))
```

## Scope

The value of `parameters` at the root determines which free parameters a
hypothesis or annotation may mention. For a closed sentence this value is zero.
As we descend into a proof, an index is in scope just in case it refers to one of
the parameters available at that point.

```qvr
define term_ok(t : Logic.Term, depth : Int) : Bool !{} =
    case t
        Logic.Term.var(i) =>
            return i >= 0 && i < depth
        Fun(_, xs) =>
            let ok <- args_ok(xs, depth)
            return ok

define args_ok(xs : Logic.Args, depth : Int) : Bool !{} =
    case xs
        End =>
            return true
        Arg(t, rest) =>
            let first <- term_ok(t, depth)
            let more <- args_ok(rest, depth)
            return first && more

export define scoped(a : Logic.Formula, parameters : Int) : Bool !{} =
    case a
        Pred(_, xs) =>
            let ok <- args_ok(xs, parameters)
            return parameters >= 0 && ok
        Tensor(l, r) =>
            let ok <- pair(l, r)
            return ok
        Implies(l, r) =>
            let ok <- pair(l, r)
            return ok
        All(b) =>
            let ok <- scoped(b, parameters + 1)
            return parameters >= 0 && ok
        Exists(b) =>
            let ok <- scoped(b, parameters + 1)
            return parameters >= 0 && ok
where
    define pair(l : Logic.Formula, r : Logic.Formula) : Bool !{} =
        let left <- scoped(l, parameters)
        let right <- scoped(r, parameters)
        return left && right
```

## Linear hypotheses

A term index counts enclosing quantifiers and eigenvariables, whereas a
hypothesis index counts assumptions, including those already consumed. Consuming
hypothesis 0 thus leaves the indices of the remaining hypotheses unchanged.

These two kinds of indices vary independently. In particular, when we introduce a
new parameter under a quantifier, we retain the depth at which each available
hypothesis was introduced.

```qvr
export family Proof : Type
    constructor Hyp : Int -> Proof
    constructor Abstract : Logic.Formula * Proof -> Proof
    constructor Apply : Proof * Proof -> Proof
    constructor Pair : Proof * Proof -> Proof
    constructor Unpack : Proof * Proof -> Proof
    constructor Generalize : Proof -> Proof
    constructor Specialize : Proof * Logic.Term -> Proof
    constructor Pack : Logic.Formula * Logic.Term * Proof -> Proof
    constructor Open : Proof * Proof -> Proof

family Context : Type
    constructor Empty : Context
    constructor Given : Logic.Formula * Int * Context -> Context
    constructor Spent : Context -> Context

family Result : Type
    constructor Invalid : Result
    constructor Derived : Logic.Formula * Context -> Result

define consume(i : Int, env : Context, depth : Int) : Result !{} =
    case env
        Given(a, d, rest) =>
            if i == 0 then
                let shifted <- Logic.Formula.shift(a, 0, depth - d)
                return Derived(shifted, Spent(rest))
            else
                let found <- consume(i - 1, rest, depth)
                case found
                    Derived(b, tail) =>
                        return Derived(b, Given(a, d, tail))
                    Invalid =>
                        return Invalid
        Spent(rest) if i > 0 =>
            let found <- consume(i - 1, rest, depth)
            case found
                Derived(b, tail) =>
                    return Derived(b, Spent(tail))
                Invalid =>
                    return Invalid
        _ =>
            return Invalid
```

## Multiplicatives

While checking p in `Abstract(A,p)`, we make A available as hypothesis 0. In
`Unpack(p,q)` we make the two components of the product proved by p available to
q as hypotheses 0 and 1, respectively. In both cases each new assumption must be
discharged.

In checking an application or a pair, we pass the hypotheses remaining after the
first subproof to the second. This determines the order in which we traverse the
proof, while leaving the order in which the resources can be used unrestricted.

```qvr
define multiplicative(p : Proof, env : Context, depth : Int) : Result !{} =
    case p
        Hyp(i) =>
            let result <- consume(i, env, depth)
            return result
        Abstract(a, child) =>
            let ok <- scoped(a, depth)
            let body <- derive(child, Given(a, depth, env), depth)
            case body
                Derived(b, Spent(rest)) if ok =>
                    return Derived(Implies(a, b), rest)
                _ =>
                    return Invalid
        Unpack(pair, body) =>
            let first <- derive(pair, env, depth)
            case first
                Derived(Tensor(a, b), rest) =>
                    let scope = Given(a, depth, Given(b, depth, rest))
                    let result <- derive(body, scope, depth)
                    case result
                        Derived(c, Spent(Spent(tail))) =>
                            return Derived(c, tail)
                        _ =>
                            return Invalid
                _ =>
                    return Invalid
        Apply(f, x) =>
            let result <- combine(f, x)
            return result
        Pair(x, y) =>
            let result <- combine(x, y)
            return result
        _ =>
            return Invalid
where
    define combine(x : Proof, y : Proof) : Result !{} =
        let left <- derive(x, env, depth)
        case left
            Derived(a, rest) =>
                let right <- derive(y, rest, depth)
                case (p, a, right)
                    (Pair(_, _), _, Derived(b, tail)) =>
                        return Derived(Tensor(a, b), tail)
                    (Apply(_, _), Implies(arg, goal), Derived(b, tail)) =>
                        let ok <- Logic.Formula.eq(arg, b)
                        if ok then
                            return Derived(goal, tail)
                        else
                            return Invalid
                    _ =>
                        return Invalid
            Invalid =>
                return Invalid
```

## Quantifiers

In `Generalize(p)` the parameter at term index 0 must be fresh with respect to
the hypotheses available to p. Since `consume` shifts each earlier hypothesis
past that index, the new parameter cannot occur free in any of them.

To eliminate the outer universal in the conclusion of p, `Specialize(p,t)`
instantiates its bound variable with t. The same substitution figures in
existential introduction, where `Pack(B,t,p)` establishes ∃x.B only if p
establishes B with t substituted for x.

Having established an existential by p, we can use its body as a hypothesis in
the continuation q of `Open(p,q)`, with a fresh parameter standing in for the
witness. Why must we also check that this parameter disappears from the
conclusion of q? Otherwise, from ∃x.P(x) alone we could infer P(y) for an
arbitrary y.

```qvr
define derive(p : Proof, env : Context, depth : Int) : Result !{} =
    case p
        Generalize(child) =>
            let proof <- derive(child, env, depth + 1)
            case proof
                Derived(a, rest) =>
                    return Derived(All(a), rest)
                Invalid =>
                    return Invalid
        Specialize(child, t) =>
            let ok <- term_ok(t, depth)
            let proof <- derive(child, env, depth)
            case proof
                Derived(All(body), rest) if ok =>
                    let b <- Logic.Formula.instantiate.Term(body, t)
                    return Derived(b, rest)
                _ =>
                    return Invalid
        Pack(body, t, child) =>
            let valid <- scoped(body, depth + 1)
            let ok <- term_ok(t, depth)
            let proof <- derive(child, env, depth)
            case proof
                Derived(a, rest) if valid && ok =>
                    let b <- Logic.Formula.instantiate.Term(body, t)
                    let same <- Logic.Formula.eq(a, b)
                    if same then
                        return Derived(Exists(body), rest)
                    else
                        return Invalid
                _ =>
                    return Invalid
        Open(child, body) =>
            let proof <- derive(child, env, depth)
            case proof
                Derived(Exists(a), rest) =>
                    let continuation <- derive(body, Given(a, depth + 1, rest), depth + 1)
                    case continuation
                        Derived(c, Spent(tail)) =>
                            let escaped <- Logic.Formula.occurs(c, 0)
                            if escaped then
                                return Invalid
                            else
                                let b <- Logic.Formula.shift(c, 1, -1)
                                return Derived(b, tail)
                        _ =>
                            return Invalid
                _ =>
                    return Invalid
        _ =>
            let result <- multiplicative(p, env, depth)
            return result
```

## The conclusion of a proof

Given a list of hypotheses indexed from 0, `infer` returns a formula only if the
proof consumes every hypothesis. With `check` we can further require that this
formula agree with a specified goal up to renaming of bound variables.

```qvr
define context(xs : D.List[Logic.Formula], depth : Int) : D.Option[Context] !{} =
    case xs
        D.Nil =>
            return D.Some(Empty)
        D.Cons(h, t) =>
            let ok <- scoped(h, depth)
            let tail <- context(t, depth)
            case tail
                D.Some(rest) if ok =>
                    return D.Some(Given(h, depth, rest))
                _ =>
                    return D.None

define exhausted(env : Context) : Bool !{} =
    case env
        Empty =>
            return true
        Spent(tail) =>
            let ok <- exhausted(tail)
            return ok
        _ =>
            return false

export define infer(xs : D.List[Logic.Formula], p : Proof, parameters : Int) : D.Option[Logic.Formula] !{} =
    let initial <- context(xs, parameters)
    case initial
        D.Some(env) if parameters >= 0 =>
            let result <- derive(p, env, parameters)
            case result
                Derived(a, rest) =>
                    let ok <- exhausted(rest)
                    if ok then
                        return D.Some(a)
                    else
                        return D.None
                Invalid =>
                    return D.None
        _ =>
            return D.None

export define check(xs : D.List[Logic.Formula], p : Proof, goal : Logic.Formula, parameters : Int) : Bool !{} =
    let result <- infer(xs, p, parameters)
    case result
        D.Some(a) =>
            let ok <- Logic.Formula.eq(a, goal)
            return ok
        D.None =>
            return false
```

## Universal identity

The new parameter can occur in the predicate of the sole hypothesis of the inner
proof, since we discharge that hypothesis before generalizing.

```qvr example
let a = Pred("p", Arg(Logic.Term.var(0), End))
expect check(xs=D.Nil, p=Generalize(Abstract(a, Hyp(0))), goal=All(Implies(a, a)), parameters=0)
```

## From a Lambek category to a formula

In the sort-zero case of [Table 5, equations
(1)–(3)](https://arxiv.org/abs/1305.6238), we existentially quantify over the
interior boundary of a product and universally quantify over the far endpoint of
the argument to either slash. Each translation thus introduces one binder,
requiring us to shift both existing endpoints past it.

Given one of the [shared
categories](https://quivers.dev/packages/?package=at%3A%2F%2Fdid%3Aplc%3Af5ikyd5ukm7tugfwrqb5mbpq%2Fdev.quivers.package.package%2Fcategorial&version=0.1.0&module=categorial),
`translate` returns `None` if a connective falls outside the ordinary Lambek
signature. For instance, to preserve a feature annotation we would need to
specify how the corresponding predicate takes that feature as an argument.

```qvr
define place(a : C.Category, l : Logic.Term, r : Logic.Term) : D.Option[Logic.Formula] !{} =
    case a
        C.Atom(name) =>
            let atom <- span(name, l, r)
            return D.Some(atom)
        _ =>
            let x = Logic.Term.var(0)
            let i <- Logic.Term.shift(l, 0, 1)
            let j <- Logic.Term.shift(r, 0, 1)
            let op <- C.binary(a)
            case op
                D.Some((C.Multiply(C.Plain), left, right)) =>
                    let one <- place(left, i, x)
                    let two <- place(right, x, j)
                    case (one, two)
                        (D.Some(p), D.Some(q)) =>
                            return D.Some(Exists(Tensor(p, q)))
                        _ =>
                            return D.None
                D.Some((C.Divide(dir, C.Plain), result, arg)) =>
                    if dir == C.Right then
                        let right <- division(arg, result, j, x, i, x)
                        return right
                    else
                        let left <- division(arg, result, x, i, x, j)
                        return left
                _ =>
                    return D.None
where
    define division(arg : C.Category, result : C.Category, start : Logic.Term, end : Logic.Term, out_l : Logic.Term, out_r : Logic.Term) : D.Option[Logic.Formula] !{} =
        let first <- place(arg, start, end)
        let second <- place(result, out_l, out_r)
        case (first, second)
            (D.Some(p), D.Some(q)) =>
                return D.Some(All(Implies(p, q)))
            _ =>
                return D.None

export define translate(a : C.Category, l : Logic.Term, r : Logic.Term, parameters : Int) : D.Option[Logic.Formula] !{} =
    let left <- term_ok(l, parameters)
    let right <- term_ok(r, parameters)
    if left && right && parameters >= 0 then
        let result <- place(a, l, r)
        return result
    else
        return D.None
```

Each proof must specify the instantiation of each quantifier. The checker
verifies these choices, leaving witness selection, proof search, and the
construction of proof nets outside its scope.

Since implication introduction can discharge the last remaining assumption,
translating a category into MILL1 need not preserve the Lambek restriction on
empty antecedents. Use the [sequent checker](proof.qvr.md) when an analysis
depends on this restriction.

## A lexical assignment

In the case of grammars simple in the input string (§3.2), `check_sentence` takes
one category per word in the order of the words. Numbering the boundaries of a
string of length n from 0 through n, we assign the occurrence at position i a
hypothesis spanning i to i + 1 and require the goal to span 0 to n. A grammar
assigning first-order formulas directly can use `check`.

```qvr
export define boundary(i : Int) : Logic.Term !{} =
    let label <- D.show_int(i)
    return Fun(label, End)

export define check_sentence(xs : D.List[C.Category], p : Proof, goal : C.Category) : Bool !{} =
    let n <- D.length[C.Category](xs)
    let first <- boundary(0)
    let last <- boundary(n)
    let target <- place(goal, first, last)
    let lexical <- positions(xs, 0, first)
    case (lexical, target)
        (D.Some(words), D.Some(result)) =>
            let ok <- check(words, p, result, 0)
            return ok
        _ =>
            return false
where
    define positions(rest : D.List[C.Category], i : Int, start : Logic.Term) : D.Option[D.List[Logic.Formula]] !{} =
        case rest
            D.Nil =>
                return D.Some(D.Nil)
            D.Cons(a, more) =>
                let stop <- boundary(i + 1)
                let item <- place(a, start, stop)
                let tail <- positions(more, i + 1, stop)
                case (item, tail)
                    (D.Some(h), D.Some(t)) =>
                        return D.Some(D.Cons(h, t))
                    _ =>
                        return D.None
```

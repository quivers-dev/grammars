# Checking a first-order analysis

A proposed analysis might use every lexical occurrence once but allow a variable
to escape its scope. Conversely, it might respect the scope of each quantifier
but use a lexical occurrence twice. We use the [MILL1
checker](../first_order.qvr.md) to vary these properties independently before
considering their consequences for a Lambek translation and a discontinuous verb
phrase.

## Counting occurrences

Even when the same formula occurs twice, each occurrence constitutes a distinct
hypothesis. We can reverse the order of the two factors in a tensor, but using
one hypothesis twice or leaving the other unused invalidates the proof. This
restriction also applies to the hypotheses introduced when we eliminate a tensor.

```qvr
import std.data as D
import categorial as C
import tlg.first_order as M
open M

define one_formula(a : M.Logic.Formula) : D.List[M.Logic.Formula] !{} =
    return D.Cons(a, D.Nil)

define two_formulas(a : M.Logic.Formula, b : M.Logic.Formula) : D.List[M.Logic.Formula] !{} =
    return D.Cons(a, D.Cons(b, D.Nil))

test "tensor introduction and elimination preserve linearity" =
    let a = Pred("a", End)
    let b = Pred("b", End)
    let two = two_formulas(a, a)
    let pair = one_formula(Tensor(a, b))
    expect check(xs=two, p=Pair(Hyp(0), Hyp(1)), goal=Tensor(a, a), parameters=0)
    expect infer(xs=two, p=Pair(Hyp(0), Hyp(0)), parameters=0) == D.None
    expect infer(xs=two, p=Hyp(1), parameters=0) == D.None
    expect check(xs=pair, p=Unpack(Hyp(0), Pair(Hyp(1), Hyp(0))), goal=Tensor(b, a), parameters=0)
    expect infer(xs=pair, p=Unpack(Hyp(0), Hyp(0)), parameters=0) == D.None
```

Even if we can establish the desired conclusion independently of a particular
assumption, implication introduction requires us to discharge one occurrence of
that assumption.

```qvr
test "linear implication abstracts one occurrence" =
    let a = Pred("a", End)
    let b = Pred("b", End)
    let singleton = one_formula(a)
    let identity = Abstract(a, Hyp(0))
    expect check(xs=singleton, p=Apply(identity, Hyp(0)), goal=a, parameters=0)
    expect infer(xs=singleton, p=Abstract(b, Hyp(1)), parameters=0) == D.None
    expect infer(xs=singleton, p=Apply(Abstract(b, Hyp(0)), Hyp(0)), parameters=0) == D.None
    expect infer(xs=D.Nil, p=Abstract(a, Pair(Hyp(0), Hyp(0))), parameters=0) == D.None
```

## Rigidity of a parameter

How do we prevent universal introduction from binding a parameter already free in
a hypothesis? When we read the hypothesis under the new binder, its free index
increases by one. Substituting a term under an existential should have the same
effect on the free index of the term.

```qvr
test "a quantifier cannot capture an older parameter" =
    let x = M.Logic.Term.var(0)
    let y = M.Logic.Term.var(1)
    let px = Pred("p", Arg(x, End))
    let py = Pred("p", Arg(y, End))
    let xs = one_formula(px)
    let ys = one_formula(All(Exists(span("f", y, x))))
    expect check(xs=xs, p=Generalize(Hyp(0)), goal=All(py), parameters=1)
    expect not check(xs=xs, p=Generalize(Hyp(0)), goal=All(px), parameters=1)
    expect check(xs=ys, p=Specialize(Hyp(0), x), goal=Exists(span("f", y, x)), parameters=1)
    expect not check(xs=ys, p=Specialize(Hyp(0), x), goal=Exists(span("f", x, x)), parameters=1)
    expect infer(xs=xs, p=Hyp(0), parameters=0) == D.None
    expect infer(xs=ys, p=Specialize(Hyp(0), x), parameters=0) == D.None
```

## Existential elimination

The witness introduced in eliminating an existential is available to the
continuation, where it can serve as a witness for a further existential or as the
argument of a predicate applying to every witness. But identifying it with a
parameter of a different hypothesis or allowing it to escape the continuation
would violate the eigenvariable condition, even under another quantifier.

```qvr
test "the eigenvariable is fresh and local to the continuation" =
    let x = M.Logic.Term.var(0)
    let a = Pred("p", Arg(x, End))
    let q = Pred("q", End)
    let one = one_formula(Exists(a))
    let every = two_formulas(Exists(a), All(Implies(a, q)))
    let specific = two_formulas(Exists(a), Implies(a, q))
    let use = Open(Hyp(0), Apply(Specialize(Hyp(2), x), Hyp(0)))
    expect check(xs=every, p=use, goal=q, parameters=0)
    expect check(xs=one, p=Open(Hyp(0), Pack(a, x, Hyp(0))), goal=Exists(a), parameters=0)
    expect infer(xs=one, p=Open(Hyp(0), Hyp(0)), parameters=0) == D.None
    expect infer(xs=one, p=Open(Hyp(0), Generalize(Hyp(0))), parameters=0) == D.None
    expect infer(xs=specific, p=Open(Hyp(0), Apply(Hyp(2), Hyp(0))), parameters=1) == D.None
```

## Order of quantification

Consider the two orders of quantification in [Moot (2013, §2.1, Figs.
1–2)](https://arxiv.org/abs/1305.6238). Given ∃x.∀y.f(x,y), we can choose an
arbitrary v, open the existential at w, and instantiate the universal at v,
yielding f(w,v). This same w witnesses ∃w.f(w,v). The index of v thus changes
from 1 in the continuation to 2 in the body of the new existential.

Instantiating ∀x.∃y.f(x,y) at a particular constant would give us a witness for
that constant, but we could not then generalize over the constant. This rules out
the proposed proof. Establishing underivability requires the argument in Fig. 1.

```qvr
test "a uniform witness can be used after universal introduction" =
    let x = M.Logic.Term.var(0)
    let y = M.Logic.Term.var(1)
    let z = M.Logic.Term.var(2)
    let fixed = Exists(All(span("f", y, x)))
    let varying = All(Exists(span("f", x, y)))
    let body = Pack(span("f", x, z), x, Specialize(Hyp(0), y))
    let forward = Generalize(Open(Hyp(0), body))
    let tied = All(Exists(span("f", y, x)))
    let reverse = Open(Specialize(Hyp(0), constant("a")), Pack(All(span("f", x, y)), x, Generalize(Hyp(0))))
    expect check(xs=D.Cons(fixed, D.Nil), p=forward, goal=varying, parameters=0)
    expect infer(xs=D.Cons(tied, D.Nil), p=reverse, parameters=0) == D.None
```

## Terms with internal structure

In the hierarchy of §6, each application of the successor function adds a level
to the term occurring as the argument of a predicate. From ∀x.s(x) we can thus
obtain a universal one level up by specializing at the successor of a fresh
parameter and generalizing over that parameter. For existential introduction we
hold the predicate fixed and vary only the proposed witness.

```qvr
test "a complex witness is compared structurally" =
    let x = M.Logic.Term.var(0)
    let sx = Fun("successor", Arg(x, End))
    let s = Pred("s", Arg(x, End))
    let successor = Pred("s", Arg(sx, End))
    let proof = Generalize(Specialize(Hyp(0), sx))
    let xs = one_formula(successor)
    expect check(xs=D.Cons(All(s), D.Nil), p=proof, goal=All(successor), parameters=0)
    expect check(xs=xs, p=Pack(s, sx, Hyp(0)), goal=Exists(s), parameters=1)
    expect infer(xs=xs, p=Pack(s, x, Hyp(0)), parameters=1) == D.None
    expect infer(xs=xs, p=Pack(s, sx, Hyp(0)), parameters=0) == D.None
```

## Translating both slashes and product

In [§3.2](https://arxiv.org/abs/1305.6238) the determiner occupies 4–5 and the
noun 5–6. Thus the argument of the rightward slash must begin at 5. A verb
following the noun phrase takes a leftward argument ending at 6. For a product
spanning 4–6, the position of the interior boundary at 5 can be existentially
bound. We also vary the mode of the slash while holding the atom names fixed.

```qvr
test "Lambek connectives constrain the shared endpoints" =
    let four = constant("4")
    let five = constant("5")
    let six = constant("6")
    let seven = constant("7")
    let x = M.Logic.Term.var(0)
    let np = C.Atom("np")
    let n = C.Atom("n")
    let s = C.Atom("s")
    let det = All(Implies(span("n", five, x), span("np", four, x)))
    let verb = All(Implies(span("np", x, six), span("s", x, seven)))
    let pair = Exists(Tensor(span("n", four, x), span("np", x, six)))
    expect translate(a=C.Over(np, n), l=four, r=five, parameters=0) == D.Some(det)
    expect translate(a=C.Under(s, np), l=six, r=seven, parameters=0) == D.Some(verb)
    expect translate(a=C.Times(n, np), l=four, r=six, parameters=0) == D.Some(pair)
    expect translate(a=C.Forward(C.Restricted("m"), np, n), l=four, r=five, parameters=0) == D.None
    expect translate(a=n, l=x, r=six, parameters=0) == D.None
```

In translating (np\s)/np, we introduce the end of the object at the outer binder
and the start of the subject at the inner one. The index for the end of the
object must thus increase by one where it occurs in the result of the inner
implication.

```qvr
test "the two arguments of a transitive verb have distinct endpoints" =
    let np = C.Atom("np")
    let transitive = C.Over(C.Under(C.Atom("s"), np), np)
    let x = M.Logic.Term.var(0)
    let y = M.Logic.Term.var(1)
    let l = constant("1")
    let r = constant("2")
    let object_np = span("np", r, x)
    let subject_np = span("np", x, l)
    let result = All(Implies(subject_np, span("s", x, y)))
    expect translate(a=transitive, l=l, r=r, parameters=0) == D.Some(All(Implies(object_np, result)))
```

## A Dutch verb cluster

In *Jan Henk Cecilia de nijlpaarden zag helpen voeren* (§3.3 and Appendix C), the
three verbs take four noun phrases as arguments. Each word contributes a separate
hypothesis, including the determiner *de* and the noun *nijlpaarden*. Since the
nominal and verbal parts of an infinitival phrase can be separated, the predicate
`inf` takes two pairs of endpoints.

```qvr
define inf(l : M.Logic.Term, r : M.Logic.Term, i : M.Logic.Term, j : M.Logic.Term) : M.Logic.Formula !{} =
    return Pred("inf", Arg(l, Arg(r, Arg(i, Arg(j, End)))))

define cluster() : D.List[M.Logic.Formula] !{} =
    let a = M.Logic.Term.var(3)
    let b = M.Logic.Term.var(2)
    let c = M.Logic.Term.var(1)
    let d = M.Logic.Term.var(0)
    let six <- constant("6")
    let seven <- constant("7")
    let eight <- constant("8")
    let nine <- constant("9")
    let n1 <- span("np", a, b)
    let n2 <- span("np", b, c)
    let i1 <- inf(c, six, seven, d)
    let final <- span("s", a, d)
    let zag = All(All(All(All(Implies(Tensor(n1, Tensor(n2, i1)), final)))))
    let i2 <- inf(b, c, eight, d)
    let i3 <- inf(a, c, seven, d)
    let helpen = All(All(All(All(Implies(Tensor(n1, i2), i3)))))
    let obj <- span("np", c, d)
    let i4 <- inf(c, d, eight, nine)
    let voeren = All(All(Implies(obj, i4)))
    return D.Cons(zag, D.Cons(helpen, D.Cons(voeren, D.Nil)))

define words() : D.List[M.Logic.Formula] !{} =
    let one <- constant("1")
    let two <- constant("2")
    let three <- constant("3")
    let four <- constant("4")
    let five <- constant("5")
    let six <- constant("6")
    let x = M.Logic.Term.var(0)
    let jan <- span("np", one, two)
    let henk <- span("np", two, three)
    let cecilia <- span("np", three, four)
    let n <- span("n", five, x)
    let np <- span("np", four, x)
    let de = All(Implies(n, np))
    let hippos <- span("n", five, six)
    let verbs <- cluster()
    return D.Cons(jan, D.Cons(henk, D.Cons(cecilia, D.Cons(de, D.Cons(hippos, verbs)))))
```

Combining *voeren* with *de nijlpaarden* yields `inf(4,6,8,9)`, which in turn
combines with *helpen* and *Cecilia* to yield `inf(3,6,7,9)`. The highest verb,
*zag*, takes this result and the first two names as its arguments.

What if we change the end of the first segment in the instantiation for *helpen*
from 6 to 5? The proposed proof still uses each of the eight words once, but the
endpoints of the discontinuous argument now disagree.

```qvr
define four_arguments(i : Int, a : M.Logic.Term, b : M.Logic.Term, c : M.Logic.Term, d : M.Logic.Term) : Proof !{} =
    return Specialize(Specialize(Specialize(Specialize(Hyp(i), a), b), c), d)

define analysis(boundary : M.Logic.Term) : Proof !{} =
    let one <- constant("1")
    let two <- constant("2")
    let three <- constant("3")
    let four <- constant("4")
    let six <- constant("6")
    let nine <- constant("9")
    let object_np = Apply(Specialize(Hyp(3), six), Hyp(4))
    let voeren = Specialize(Specialize(Hyp(7), four), six)
    let lowest = Apply(voeren, object_np)
    let helpen <- four_arguments(6, three, four, boundary, nine)
    let middle = Apply(helpen, Pair(Hyp(2), lowest))
    let zag <- four_arguments(5, one, two, three, nine)
    return Apply(zag, Pair(Hyp(0), Pair(Hyp(1), middle)))

test "a discontinuous infinitive must match all four positions" =
    let s = span("s", constant("1"), constant("9"))
    let xs = words()
    expect check(xs=xs, p=analysis(constant("6")), goal=s, parameters=0)
    expect infer(xs=xs, p=analysis(constant("5")), parameters=0) == D.None
```

## From a lexical assignment to a sentence

In *Kim admires Sandy*, the verb occupies [1,2), so we can instantiate the two
universals in turn at the end of the object (3) and the start of the subject (0).
Interchanging the hypotheses for the names would preserve their unindexed
categories while violating the positional requirements of the verb.

```qvr
test "the position translation distinguishes two occurrences of np" =
    let np = C.Atom("np")
    let s = C.Atom("s")
    let v = C.Over(C.Under(s, np), np)
    let verb = Specialize(Hyp(1), boundary(3))
    let subject = Specialize(Apply(verb, Hyp(2)), boundary(0))
    let swapped = Specialize(Apply(verb, Hyp(0)), boundary(0))
    expect check_sentence(xs=D.Cons(np, D.Cons(v, D.Cons(np, D.Nil))), p=Apply(subject, Hyp(0)), goal=s)
    expect not check_sentence(xs=D.Cons(np, D.Cons(v, D.Cons(np, D.Nil))), p=Apply(swapped, Hyp(2)), goal=s)
    expect not check_sentence(xs=D.Cons(v, D.Cons(np, D.Cons(np, D.Nil))), p=Apply(subject, Hyp(0)), goal=s)
```

By discharging the sole hypothetical A, we obtain a closed proof of A/A from an
empty lexical assignment. This possibility distinguishes the position translation
from L with the restriction to nonempty antecedents.

```qvr
test "MILL1 admits the empty proof context" =
    let a = C.Atom("a")
    let body = span("a", boundary(0), M.Logic.Term.var(0))
    let id = Generalize(Abstract(body, Hyp(0)))
    expect check_sentence(xs=D.Nil, p=id, goal=C.Over(a, a))
```

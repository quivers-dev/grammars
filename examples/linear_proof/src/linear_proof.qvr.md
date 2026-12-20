# A shared first-order proof

A grammar analysis and the linear-logic checker use the same proof type. The analysis below has one category occurrence over the only word. Its proof uses that occurrence once.

```qvr
import categorial as C
import tlg.first_order as T
import linear_logic as L
import linear_logic.first_order as M
import std.data as D

define identity() : M.Proof !{} =
    return T.Hyp(0)

define noun() : L.Logic.Formula !{} =
    return T.Pred("n", T.End)

test "the shared proof checks a one-word grammar analysis" =
    let evidence = identity()
    let left = T.boundary(0)
    let right = T.boundary(1)
    let lexical = L.span("n", left, right)
    expect T.check_sentence(D.Cons(C.Atom("n"), D.Nil), evidence, C.Atom("n"))
    expect M.MILL1.check(D.Cons(lexical, D.Nil), evidence, lexical)
    expect not T.check_sentence(D.Cons(C.Atom("n"), D.Nil), evidence, C.Atom("s"))

test "the kernel refuses a duplicate lexical hypothesis" =
    let lexical = noun()
    expect not M.check(D.Cons(lexical, D.Cons(lexical, D.Nil)), T.Pair(T.Hyp(0), T.Hyp(0)), T.Tensor(lexical, lexical), 0)
```

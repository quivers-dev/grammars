# A shared first-order proof

A proof that `tlg` accepts as the analysis of a sentence may be the same object that a linear logic checker accepts, or only a translation of it. The module
`tlg.first_order` translates a category that occupies the positions from $i$ to
$j$ of a string into a formula of first-order multiplicative intuitionistic
linear logic whose terms are those two positions, and it checks proofs with the
kernel of the `linear_logic` package. The proof type of the grammar is thus the
proof type of the logic, and one term can be passed to both checkers.

The example takes a one-word sentence whose only word has the category `n`.
Under the translation, that occurrence becomes the hypothesis `n` between the
boundaries 0 and 1, and the goal is the same formula. The proof `Hyp(0)` uses
the hypothesis exactly once.

The first test below checks three things about this proof: (i) `check_sentence`
accepts it as an analysis with the goal category `n`; (ii) the kernel's
`MILL1.check` accepts it against the translated hypothesis and goal, which are
built here with `boundary` and `span`; and (iii) `check_sentence` rejects it
when the goal category is `s`. The second test gives the kernel two copies of
an unpositioned hypothesis `n` and a proof of their tensor that uses the first
copy twice and the second not at all, which a linear kernel must refuse.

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

test "the kernel refuses to use one hypothesis twice" =
    let lexical = noun()
    expect not M.check(D.Cons(lexical, D.Cons(lexical, D.Nil)), T.Pair(T.Hyp(0), T.Hyp(0)), T.Tensor(lexical, lexical), 0)
```

The type checker establishes that `identity()`, declared with the kernel's
type `M.Proof`, is an argument of the type that `T.check_sentence` expects.
The tests concern one word and two proof terms, so they support the agreement
of the two checkers on these terms only. The correctness of the translation
for other categories is the subject of `tlg.first_order`.

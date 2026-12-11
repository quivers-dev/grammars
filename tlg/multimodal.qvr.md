# Weighted structural control

A relative pronoun might select a clause missing an argument of type
`Dia(Box(B))`. The counit of the adjunction licenses the use of this argument in
a position requiring `B`. What further assumptions would allow us to change its
position relative to the verb?

```qvr
import categorial as C
```

## A marked gap

The three learnable rules retain the vocabulary of the original chart. Only the
first follows from the counit alone, allowing a functor to take a marked argument
on its right. Deriving the other two cases—a missing subject and a gap preceding
a modifier—requires that the marked constituent be able to move rightward past
its sister.

A grammar can specify which constituents may move in [the sequent
chart](chart.qvr.md) by extending `Brackets` and declaring a `rewrite` rule for a
mode of its own.

```qvr
export deduction signature Control
    extends C.Modalities
    rule counit_arg : span(I, J, Fwd(A, B)) |- span(I, J, Fwd(A, Dia(Box(B)))) #[learnable]
    rule perm_arg : span(I, J, Bwd(A, B)) |- span(I, J, Fwd(A, Dia(Box(B)))) #[learnable]
    rule x_comp : span(I, K, Fwd(A, B)), span(K, J, Bwd(C, A)) |- span(I, J, Fwd(C, Dia(Box(B)))) #[learnable]
```

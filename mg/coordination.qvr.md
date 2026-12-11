# Coordination and across-the-board movement

In across-the-board (ATB) movement, a single overt phrase corresponds to a gap
in each conjunct. Following [Torr and Stabler (2016), §4.1 and appendix
B](https://aclanthology.org/W16-3301/), coordination requires the two mover
stores to match in full, though a subset suffices for an ordinary specifier. The
[chart](chart.qvr.md) requires the gaps to share an interval. Here the chains
must agree in their remaining features and have compatible case valuations.

```qvr
import mg.chains as M
import std.data as D
open M

export family Coordination : Type
    constructor Phrasal : Coordination
    constructor Excorporating : Coordination
```

## Phrasal and head movement

Coordination requires that each conjunct have checked its own licensees and that
the two mover stores agree up to permutation. Thus a chain whose pronunciation
is already fixed in the left conjunct cannot be discarded. With excorporation,
the head of the right conjunct remains available for subsequent head movement,
while its counterpart in the left conjunct drops out, as in figure 13.

```qvr
#! A coordinator can select two phrases of one type and project another. The
#! conjuncts themselves cannot move, and their movers must correspond one to
#! one, matching the entire unconsumed suffix of each chain.
export define coordinate(rules : Rules, kind : Coordination, word : String, category : String, result : String, left : D.Option[Expression], right : D.Option[Expression]) : D.Option[Expression] !{} =
    case (left, right)
        (D.Some(Expr(l_simple, l, Cat(x, End), xs)), D.Some(Expr(r_simple, r, Cat(y, End), ys))) if x == category && y == category =>
            let ok <- shared(ys, xs, true)
            if ok then
                case kind
                    Phrasal =>
                        let a <- surface(l)
                        let b <- surface(r)
                        derived(rules, Parts(a, word, b), Cat(result, End), ys)
                    Excorporating if rules.heads && not (l_simple || r_simple) =>
                        let Parts(ll, _, lr) = l
                        let Parts(rl, head, rr) = r
                        derived(rules, Parts(ll + lr, head, word + rl + rr), Cat(result, End), ys)
                    _ =>
                        return D.None
            else
                return D.None
        _ =>
            return D.None
```

## Unsaturated lexical heads

In figure 14 of appendix C, the two heads contribute a single list of
requirements. Checking their full stacks before coordination rules out, for
instance, a transitive and an intransitive verb acquiring each other’s valency.
Since the coordinated verb is derived, structural selection would place its next
argument on the left. To allow an object on the right, choose `Flexible` and
make the direction of selection explicit.

```qvr
#! Saturating the types of both lexical heads while checking the coordinator’s
#! requirements gives the result a single shared valency.
export define lexical_heads(rules : Rules, word : String, left : D.Option[Expression], right : D.Option[Expression]) : D.Option[Expression] !{} =
    case (left, right)
        (D.Some(Expr(true, l, x, D.Nil)), D.Some(Expr(true, r, y, D.Nil))) =>
            let same <- Stack.eq(x, y)
            let categorial <- has_category(x)
            if same && categorial then
                let first <- surface(l)
                let second <- surface(r)
                derived(rules, Parts(first, word, second), x, D.Nil)
            else
                return D.None
        _ =>
            return D.None
where
    define has_category(features : Stack) : Bool !{} =
        case features
            Cat(_, _) =>
                return true
            Sel(_, _, _, tail) =>
                has_category(tail)
            Lic(_, _, tail) =>
                has_category(tail)
            Valued(_, _, tail) =>
                has_category(tail)
            Temporary(_, _, tail) =>
                has_category(tail)
            Cycle(_, tail) =>
                has_category(tail)
            _ =>
                return false
```

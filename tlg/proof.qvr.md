# Finding and checking a proof

Removing association from a grammar can invalidate a particular proof of harmonic
composition. To determine whether the proof survives this change, we pass its
certificate to `check` under the new calculus. To ask whether *some* proof of the
same sequent exists under that calculus, we call `prove`.

## Certificates

A proof can close at an initial sequent or by the unit axiom. At any other point,
the inference recorded by `Apply` or `Split` must agree both in the choice of
rule and in the premises it licenses with a step available at the current
sequent. A subproof valid at one occurrence may thus fail at another.

```qvr
import std.data as D
import categorial as C
import tlg.structure as T
import tlg.rules as R
open T
open R

#! Passing the root sequent separately from the rule instances in the certificate
#! lets us vary either the goal or the structural permissions when checking a
#! proof.
export family Proof : Type deriving (Eq, Show)
    constructor Close : Proof
    constructor Apply : Step * Proof -> Proof
    constructor Split : Step * Proof * Proof -> Proof

#! Exhausting the contraction budget leaves derivability open.
export family Result : Type deriving (Eq, Show)
    constructor Proved : Proof -> Result
    constructor Refuted : Result
    constructor Incomplete : Result
    constructor Invalid : Result

define replay(calc : Calculus, s : Sequent, proof : Proof) : Bool !{} =
    let choices <- steps(calc, s)
    case proof
        Close =>
            let id_ok <- D.member[Step](Step.eq, Identity, choices)
            let unit_ok <- D.member[Step](Step.eq, UnitR, choices)
            return id_ok || unit_ok
        Apply(step, child) =>
            let ok <- D.member[Step](Step.eq, step, choices)
            case step
                Premise(_, x) if ok =>
                    let valid <- replay(calc, x, child)
                    return valid
                _ =>
                    return false
        Split(step, first, second) =>
            let ok <- D.member[Step](Step.eq, step, choices)
            case step
                Premises(_, x, y) if ok =>
                    let l <- replay(calc, x, first)
                    let r <- replay(calc, y, second)
                    return l && r
                _ =>
                    return false

#! A finite derivation can be checked independently of proof search and its
#! contraction budget.
export define check(calc : Calculus, s : Sequent, proof : Proof) : Bool !{} =
    let start <- canonical(calc, s)
    case start
        D.None =>
            return false
        D.Some(goal) =>
            let ok <- replay(calc, goal, proof)
            return ok
```

## Search

Suppose the same sequent occurs twice along a branch of a finite proof. The
subproof rooted at the second occurrence is itself a shorter proof of the sequent
at the first occurrence, and thus we can abandon a branch on which a sequent
recurs.

Why keep a separate record of the sequents visited on each branch? In proving an
additive conjunction, for instance, we may have to use the same subproof to
establish both conjuncts. A shared record would preclude this second use.

When search succeeds, `Proved` gives us the first certificate found. When it
fails, we need to distinguish having exhausted the alternatives in the cut-free
system (`Refuted`) from having exhausted the contraction budget (`Incomplete`).
An ill-formed goal, an invalid postulate, or a negative budget yields `Invalid`.

```qvr
# Prune a repeated sequent only along the branch on which it has occurred, since
# a different premise may require the same subproof.
define visit(calc : Calculus, s : Sequent, ancestors : D.List[Sequent], budget : Int) : Result !{} =
    let seen <- D.member[Sequent](Sequent.eq, s, ancestors)
    if seen then
        return Refuted
    else
        let choices <- steps(calc, s)
        let found <- explore(calc, choices, D.Cons(s, ancestors), budget, Refuted)
        return found
where
    define explore(system : Calculus, choices : D.List[Step], path : D.List[Sequent], remaining : Int, otherwise : Result) : Result !{} =
        case choices
            D.Nil =>
                return otherwise
            D.Cons(step, rest) =>
                let result <- attempt(system, step, path, remaining)
                case result
                    Refuted =>
                        let next <- explore(system, rest, path, remaining, otherwise)
                        return next
                    Incomplete =>
                        let next <- explore(system, rest, path, remaining, Incomplete)
                        return next
                    _ =>
                        return result
    define attempt(system : Calculus, step : Step, path : D.List[Sequent], remaining : Int) : Result !{} =
        case step
            Premise(inference, smaller) =>
                let cost <- contraction(inference)
                if remaining < cost then
                    return Incomplete
                else
                    let found <- visit(system, smaller, path, remaining - cost)
                    case found
                        Proved(p) =>
                            return Proved(Apply(step, p))
                        _ =>
                            return found
            Premises(_, x, y) =>
                let left <- visit(system, x, path, remaining)
                case left
                    Proved(p) =>
                        let right <- visit(system, y, path, remaining)
                        case right
                            Proved(q) =>
                                return Proved(Split(step, p, q))
                            _ =>
                                return right
                    _ =>
                        return left
            _ =>
                return Proved(Close)
    define contraction(inference : Inference) : Int !{} =
        case inference
            Structural(Contract(_), _, _) =>
                return 1
            _ =>
                return 0
```

## Contraction

Only backward steps that duplicate a resource count against the limit, which
applies independently to each branch and defaults to zero in `prove`. This limit
leaves the checker free to verify any finite legal certificate.

QVR also bounds the number of steps the evaluator can take. If that bound
interrupts the computation, we cannot draw an inference about the derivability of
the sequent.

```qvr
#! The bound applies to contractions on each branch, independently of the number
#! of logical steps in the proof.
export define search(calc : Calculus, s : Sequent, contractions : Int) : Result !{} =
    let start <- canonical(calc, s)
    case start
        D.Some(goal) if contractions >= 0 =>
            let found <- visit(calc, goal, D.Nil, contractions)
            return found
        _ =>
            return Invalid

export define prove(calc : Calculus, s : Sequent) : Result !{} =
    let found <- search(calc, s, 0)
    return found
```

## Replay at a different goal

```qvr example
expect check(calc=With(WithUnit, NL), s=Entails(Empty, C.One), proof=Close)
expect not check(calc=NL, s=Entails(Empty, C.One), proof=Close)
```

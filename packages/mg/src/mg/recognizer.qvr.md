---
title: "Recognizing a string and recovering a proof"
description: "Runs the chart rules on a runtime lexicon, checks the certificate of a goal, and folds it into a replayable proof."
---

A recognizer decides whether a list of tokens forms an expression of a given category and, if it does, by which derivation. The [derivation interpreter](derivations.qvr.md) checks a
proof that has already been found, and this module searches for one. Given a
`Rules` record, a finite lexicon, a start category, and a list of tokens,
`recognize` decides the first question within its limits and, on success,
returns one `Tree` that can be replayed against the original lexicon.

The search is a deduction in the sense of
[Shieber, Schabes, & Pereira (1995)](https://doi.org/10.1016/0743-1066(95)00035-I),
as [Harkema (2000, §§3–5)](https://aclanthology.org/2000.iwpt-1.13/) applies
it to minimalist grammars. It extends the
[chart signatures](chart.qvr.md) of Merge, Move, and the pronunciation options,
whose items contain a [store of movers](chart.qvr.md#items-and-stores) of any
length, and it receives the lexicon and the rules as input facts at run time.
The deduction is evaluated under the Boolean semiring, and its
[finite witness](https://quivers.dev/guides/deduction/#finding-and-replaying-a-finite-proof)
returns a checked certificate for the goal. A structural recursion over the
certificate then gives the explicit proof that the chain operations replay.

The result distinguishes five outcomes. `Parsed(t)` contains a proof `t`.
`Rejected` reports that the closure of the deduction is complete and contains
no goal. `Unsupported` reports that the request falls outside the domain of the
rules. `Incomplete(reason)` reports that a limit on items or work stopped the
search before the closure was complete, which establishes neither outcome.
`Invalid(reason)` reports a certificate that failed its check or has no proof
tree, or a query that the witness search did not accept. Any of these would
indicate a defect in the rules or in the projection, and no test of the
package produces one.

The fence below imports the chain values, the proof trees, and the
[facts of the search](recognizer/facts.qvr.md), and defines the result type
`Recognition`.

```qvr
import mg.chains as M
import mg.derivations as T
import mg.recognizer.facts as F
import std.data as D
open M

export family Recognition : Type
    constructor Parsed : T.Tree -> Recognition
    constructor Rejected : Recognition
    constructor Unsupported : Recognition
    constructor Incomplete : String -> Recognition
    constructor Invalid : String -> Recognition
```

## From a certificate to a proof

A certificate records one derivation of the goal, rule by rule, with the
premises of each step as its children. Most of the rules of the chart manage
stores and features without corresponding to a step of an explicit proof, and
`project` passes through them to the premise that contains a derivation. Four
kinds of rule correspond to proof steps:

- `entry` gives `Leaf(e)` for the entry whose index $e$ the `word` fact
  records;
- `merge_right`, `merge_left`, and `merge_moving` give `Join(Pending, s, a)`
  for the proofs $s$ and $a$ of the selector and the argument, and
  `fixed_right` and `fixed_left` give `Join(Fixed, s, a)`;
- `move_final`, `move_again`, `covert_final`, `covert_again`, `land_right`,
  and `raise` give `Attract(k, Pending, s)`, and `pronounce_high` gives
  `Attract(k, Fixed, s)`;
- `vacated`, the rule by which a successive-cyclic licensor deletes itself,
  gives `Attract(0, Pending, s)`.

The index $k$ of an `Attract` step counts the matching movers that the walk
passed before it took one, which the certificate records as `pass` steps. The
[chain operations](operations.qvr.md#move) count matching movers from the
front of the store in the same way, since the store of the chart orders its
entries as the chain operations do.

`project(p)` returns `D.Some(t)` for the proof `t` of a certificate `p`, and
it has no effects. It has a case for every rule of `Search` that concludes a
`span`, a `state`, a `pool`, or one of the items between a pool and its
state, and the walks of a licensor have their cases in the two helpers. It
thus returns `D.None` only for a certificate of another item, such as an
input fact, which `recognize` reports as invalid. The type checker
establishes that each case matches the arity of its rule. That the projected
tree replays to the recognized string is checked by the
[recognition examples](examples/recognition.qvr.md) for their sentences.

Two private helpers precede `project` in the fence below. `chosen` follows
the walk of a licensor back to the state that started it and counts the
`pass` steps, and `unattended` follows the walk of `vacated` in the same way.

```qvr
define entry_index(e : F.Search.Item) : Int !{} =
    case e
        F.Search.succ(rest) =>
            let n <- entry_index(rest)
            return n + 1
        _ =>
            return 0

define chosen(p : F.Search.Certificate, passed : Int) : D.Option[Int * F.Search.Certificate] !{} =
    case p
        F.Search.Certificate.rule.restored(_, _, _, _, _, _, _, _, _, _, _, c) =>
            chosen(c, passed)
        F.Search.Certificate.rule.put_back(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c) =>
            chosen(c, passed)
        F.Search.Certificate.rule.take(_, _, _, _, _, _, _, _, _, _, _, _, c) =>
            chosen(c, passed)
        F.Search.Certificate.rule.bypass(_, _, _, _, _, _, _, _, _, _, _, _, _, c) =>
            chosen(c, passed)
        F.Search.Certificate.rule.pass(_, _, _, _, _, _, _, _, _, _, _, _, c) =>
            chosen(c, passed + 1)
        F.Search.Certificate.rule.attract(_, _, _, _, _, _, c) =>
            return D.Some((passed, c))
        F.Search.Certificate.rule.weak_attract(_, _, _, _, _, _, c) =>
            return D.Some((passed, c))
        F.Search.Certificate.rule.visit(_, _, _, _, _, _, c) =>
            return D.Some((passed, c))
        F.Search.Certificate.rule.target(_, _, _, _, _, _, c, _) =>
            return D.Some((passed, c))
        _ =>
            return D.None

define attracted(spell : Pronunciation, found : F.Search.Certificate) : D.Option[T.Tree] !{} =
    let picked <- chosen(found, 0)
    case picked
        D.Some((which, head)) =>
            let tree <- project(head)
            case tree
                D.Some(t) =>
                    return D.Some(T.Attract(which, spell, t))
                _ =>
                    return D.None
        _ =>
            return D.None

define joined(spell : Pronunciation, selector : F.Search.Certificate, selected : F.Search.Certificate) : D.Option[T.Tree] !{} =
    let head <- project(selector)
    let argument <- project(selected)
    case (head, argument)
        (D.Some(h), D.Some(a)) =>
            return D.Some(T.Join(spell, h, a))
        _ =>
            return D.None

define unattended(p : F.Search.Certificate) : D.Option[T.Tree] !{} =
    case p
        F.Search.Certificate.rule.vacant_step(_, _, _, _, _, _, _, _, _, _, _, _, c) =>
            unattended(c)
        F.Search.Certificate.rule.unattended(_, _, _, _, _, _, c) =>
            let tree <- project(c)
            case tree
                D.Some(t) =>
                    return D.Some(T.Attract(0, Pending, t))
                _ =>
                    return D.None
        _ =>
            return D.None

#! Project a checked certificate to the explicit proof that the chain
#! operations replay. Rules that manage stores pass through their first premise.
export define project(p : F.Search.Certificate) : D.Option[T.Tree] !{} =
    case p
        F.Search.Certificate.rule.entry(_, _, _, e, _, _) =>
            let index <- entry_index(e)
            return D.Some(T.Leaf(index))
        F.Search.Certificate.rule.merge_right(_, _, _, _, _, _, _, _, _, s, a) =>
            joined(Pending, s, a)
        F.Search.Certificate.rule.merge_left(_, _, _, _, _, _, _, _, _, s, a) =>
            joined(Pending, s, a)
        F.Search.Certificate.rule.merge_moving(_, _, _, _, _, _, _, _, _, _, _, _, _, s, a) =>
            joined(Pending, s, a)
        F.Search.Certificate.rule.fixed_right(_, _, _, _, _, _, _, _, _, _, _, s, a) =>
            joined(Fixed, s, a)
        F.Search.Certificate.rule.fixed_left(_, _, _, _, _, _, _, _, _, _, _, s, a) =>
            joined(Fixed, s, a)
        F.Search.Certificate.rule.move_final(_, _, _, _, _, _, _, f) =>
            attracted(Pending, f)
        F.Search.Certificate.rule.move_again(_, _, _, _, _, _, _, _, _, _, f) =>
            attracted(Pending, f)
        F.Search.Certificate.rule.pronounce_high(_, _, _, _, _, _, _, _, _, f, _) =>
            attracted(Fixed, f)
        F.Search.Certificate.rule.covert_final(_, _, _, _, _, _, _, _, f) =>
            attracted(Pending, f)
        F.Search.Certificate.rule.covert_again(_, _, _, _, _, _, _, _, _, _, f) =>
            attracted(Pending, f)
        F.Search.Certificate.rule.land_right(_, _, _, _, _, _, _, f) =>
            attracted(Pending, f)
        F.Search.Certificate.rule.raise(_, _, _, _, _, _, _, _, _, f) =>
            attracted(Pending, f)
        F.Search.Certificate.rule.vacated(_, _, _, _, _, _, v) =>
            unattended(v)
        F.Search.Certificate.rule.seed(_, _, _, _, _, c) =>
            project(c)
        F.Search.Certificate.rule.accept(_, _, _, _, _, c, _) =>
            project(c)
        F.Search.Certificate.rule.direct(_, _, _, _, _, _, c) =>
            project(c)
        F.Search.Certificate.rule.gather(_, _, _, _, _, _, _, _, _, _, _, _, c) =>
            project(c)
        F.Search.Certificate.rule.reverse(_, _, _, _, _, _, _, _, _, _, _, _, _, c) =>
            project(c)
        F.Search.Certificate.rule.reversed(_, _, _, _, _, _, _, c) =>
            project(c)
        F.Search.Certificate.rule.settle(_, _, _, _, _, _, c) =>
            project(c)
        F.Search.Certificate.rule.check(_, _, _, _, _, _, _, _, _, _, _, _, _, c, _) =>
            project(c)
        F.Search.Certificate.rule.distinct(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c) =>
            project(c)
        F.Search.Certificate.rule.compete(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c) =>
            project(c)
        F.Search.Certificate.rule.admit(_, _, _, _, _, _, _, _, _, _, _, _, _, c) =>
            project(c)
        F.Search.Certificate.rule.select_by_status(_, _, _, _, _, _, _, _, c, _) =>
            project(c)
        F.Search.Certificate.rule.select_on_left(_, _, _, _, _, _, _, _, c, _) =>
            project(c)
        F.Search.Certificate.rule.select_on_right(_, _, _, _, _, _, _, _, c, _) =>
            project(c)
        F.Search.Certificate.rule.complement(_, _, _, _, _, _, _, c) =>
            project(c)
        F.Search.Certificate.rule.specifier(_, _, _, _, _, _, _, c, _) =>
            project(c)
        F.Search.Certificate.rule.island_specifier(_, _, _, _, _, _, c, _) =>
            project(c)
        F.Search.Certificate.rule.store_argument(_, _, _, _, _, _, _, _, c) =>
            project(c)
        F.Search.Certificate.rule.pronounce(_, _, _, _, _, _, _, _, c, _) =>
            project(c)
        _ =>
            return D.None
```

## The domain of the search

A request is unsupported when its rules admit no bound on the store or its
lexicon contains features that the chart cannot represent. Under
`Capacity(k)`, a store holds at most $k$ movers for each licensee, and the
number of items is polynomial in the length of the input, as for
[the chart](chart.qvr.md). Under `UniqueAtMove`, two chains that compete for
the same licensor can coexist, but neither can ever move, and no rule of the
search can remove one of them. A state that contains such a pair cannot
converge, and so the search treats `UniqueAtMove` as `Capacity(1)`. By this
argument the substitution changes no result, and it bounds the chart even
when the lexicon has recursive silent entries. The
[repeated-licensee tests](examples/recognition.qvr.md#a-bound-on-repeated-licensees)
and the [silent cycles](examples/recognition.qvr.md#silent-cycles) check both
points on particular lexicons.

Five settings fall outside the search:

1. `Unrestricted`, under which the number of movers per licensee can grow
   without limit, or a capacity below one;
2. `Shared` extraction, under which a chain can be discarded together with its
   pronunciation;
3. head movement, when the `heads` field is true and the lexicon has an
   incorporating selector, since the chart's
   [incorporation rules](chart/attachment.qvr.md#the-domain-of-head-movement)
   cover only a bare head or a head with one complement;
4. an empty token, which no lexical entry can spell;
5. a lexicon with a [subcategory or a hypothesis](recognizer/facts.qvr.md#features).

The search ranges over Merge, Move, and the options of the `Rules` record.
[Ordered adjunction](adjunction.qvr.md), [coordination](coordination.qvr.md),
[Third Merge](third.qvr.md), and [persistent features](dependencies.qvr.md)
have their own procedures and are not inferences of the recognizer.

The witness search stops when it has derived every item of the closure or when
it exceeds a bound on items or on work, and in the second case the result is
`Incomplete`. `recognize_within(rules, lexicon, start, tokens, items, work)`
takes both bounds, and `recognize(rules, lexicon, start, tokens)` calls it
with 2,000,000 items and 200,000,000 units of work, which no example of this
package reaches. Neither function has effects. The goal is
the `span` of the start category from position 0 to the number of tokens, and
so a prefix or a substring of the input does not count as a parse.

The private function `incorporating` tests a lexicon for an incorporating
selector, and the two exported functions follow it.

```qvr
define incorporates(stack : Stack) : Bool !{} =
    case stack
        Sel(_, Separate, _, rest) =>
            incorporates(rest)
        Sel(_, _, _, _) =>
            return true
        Lic(_, _, rest) =>
            incorporates(rest)
        Valued(_, _, rest) =>
            incorporates(rest)
        Temporary(_, _, rest) =>
            incorporates(rest)
        Cycle(_, rest) =>
            incorporates(rest)
        _ =>
            return false

define incorporating(lexicon : D.List[T.Entry]) : Bool !{} =
    D.any[T.Entry](entry_incorporates, lexicon)
where
    define entry_incorporates(entry : T.Entry) : Bool !{} =
        case entry
            T.Item(_, stack) =>
                incorporates(stack)

export define recognize_within(rules : Rules, lexicon : D.List[T.Entry], start : String, tokens : D.List[String], items : Int, work : Int) : Recognition !{} =
    let capacity <- F.bound(rules.locality)
    let empty <- D.member[String](D.eq_string, "", tokens)
    let heads <- incorporating(lexicon)
    case rules.specifiers
        Shared =>
            return Unsupported
        _ =>
            if capacity <= 0 || empty || (rules.heads && heads) then
                return Unsupported
            else
                let names <- F.names_of(lexicon, start)
                let n <- D.length[String](tokens)
                let lexical <- F.words(names, lexicon, tokens, F.Search.weighted_nil)
                let goal_name <- F.code(names, start)
                case lexical
                    D.Some(facts) =>
                        let all <- F.options(rules, capacity, goal_name, facts)
                        let goal = F.Search.span(0, n, goal_name)
                        let found <- F.Search.Certificate.search(all, goal, items, work)
                        case found
                            F.Search.WitnessResult.Proved(p) =>
                                let checked <- F.Search.Certificate.check(all, goal, p)
                                case checked
                                    F.Search.WitnessResult.Valid =>
                                        let tree <- project(p)
                                        case tree
                                            D.Some(t) =>
                                                return Parsed(t)
                                            _ =>
                                                return Invalid("certificate has no proof tree")
                                    _ =>
                                        return Invalid("certificate failed its check")
                            F.Search.WitnessResult.Refuted =>
                                return Rejected
                            F.Search.WitnessResult.Incomplete(reason) =>
                                return Incomplete(reason)
                            _ =>
                                return Invalid("malformed query")
                    D.None =>
                        return Unsupported


export define recognize(rules : Rules, lexicon : D.List[T.Entry], start : String, tokens : D.List[String]) : Recognition !{} =
    recognize_within(rules, lexicon, start, tokens, 2000000, 200000000)
```

The [recognition examples](examples/recognition.qvr.md) recover a proof with
two remnant chains, one with three simultaneous movers, and one through an
intermediate position. To inspect the choices in a returned proof, or to
locate its leaves in the input, use
[`project`](derivations.qvr.md#inspecting-a-proof) and
[`mg.memory`](memory.qvr.md).

## References

- Harkema, H. (2000). A recognizer for minimalist grammars. *Proceedings of the Sixth International Workshop on Parsing Technologies*, 111–122. [aclanthology.org/2000.iwpt-1.13](https://aclanthology.org/2000.iwpt-1.13/)
- Shieber, S. M., Schabes, Y., & Pereira, F. C. N. (1995). Principles and implementation of deductive parsing. *The Journal of Logic Programming*, 24(1–2), 3–36. [doi:10.1016/0743-1066(95)00035-I](https://doi.org/10.1016/0743-1066(95)00035-I)

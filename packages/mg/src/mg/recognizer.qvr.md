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
returns a checked certificate for the goal. An interpretation of the certificate,
one clause per rule, then gives the explicit proof that the chain operations
replay.

The result distinguishes five outcomes. `Parsed(t)` contains a proof `t`.
`Rejected` reports that the closure of the deduction is complete and contains
no goal. `Unsupported` reports that the request falls outside the domain of the
rules. `Incomplete(reason)` reports that a limit on items or work stopped the
search before the closure was complete, which establishes neither outcome.
`Invalid(reason)` reports a certificate that failed its check or has no proof
tree, or a query that the witness search did not accept. Any of these would
indicate a defect in the rules or in the projection, and no test of the
package produces one.

`Recognition` has one constructor for each of these outcomes. The search
that returns it runs over the [facts](recognizer/facts.qvr.md) into which a
lexicon, a token list, and a `Rules` record are translated.

```qvr
import mg.chains as M
import mg.derivations as T
import mg.recognizer.facts as F
import mg.selection as P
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
the interpretation `projection` below passes the value of their first premise
through unchanged. Four kinds of rule correspond to proof steps:

- `entry` gives `Leaf(e)` for the entry whose index $e$ the `word` fact
  records;
- `merge_right`, `merge_left`, and `merge_moving` give `Join(Pending, s, a)`
  for the proofs $s$ and $a$ of the selector and the argument, as do their
  counterparts for marked features, `marked_merge_right`, `marked_merge_left`,
  and `marked_merge_moving`, and `fixed_right` and `fixed_left` give
  `Join(Fixed, s, a)`;
- `move_final`, `move_again`, `covert_final`, `covert_again`, `land_right`,
  `raise`, `marked_move_final`, and `marked_move_again` give
  `Attract(k, Pending, s)`, and `pronounce_high` gives `Attract(k, Fixed, s)`;
- `vacated`, the rule by which a successive-cyclic licensor deletes itself,
  gives `Attract(0, Pending, s)`.

The rules for a head kept apart from the rest of its phrase are steps of
Merge and Move too, and each `keep` rule gives the step of its counterpart
above. `open_beside`, `open_moving`, `prefix`, and `suffix`, with their
marked forms, give `Join(Pending, s, a)`, and `open_fixed` gives
`Join(Fixed, s, a)`. The chart chooses how the phrase that an incorporated
head leaves behind is pronounced before the two heads join, and the proof
records that choice at the step that joins them. `Projection` thus has the
constructor `Placed(t)`, for the proof $t$ of a phrase whose head has left and
whose other material is pronounced in place while its chain goes on.
`strand_fixed` and `strand_silent_fixed` make it, the rules between pass it
on, and only `prefix` and `suffix` read it, as `Join(Fixed, s, t)` in place of
`Join(Pending, s, t)`. Any other rule that received it would give
`Unprojected`.

The index $k$ of an `Attract` step counts the matching movers that the walk
passed before it took one, which the certificate records as `pass` steps. The
[chain operations](operations.qvr.md#move) count matching movers from the
front of the store in the same way, since the store of the chart orders its
entries as the chain operations do.

The carrier of the interpretation is `Projection`. `Proof(t)` is the proof of
a state, a pool, or one of the items between them; `Walk(k, t)` is a walk of
a licensor over the store, with the proof $t$ of the head that started it and
the number $k$ of matching movers passed so far; and `Inert` is the value of an
input fact other than a `word`, which only rules that pass their first
premise through consume. The interpretation has one clause for each rule of
`Search`, and the checker refuses it when a rule lacks one, so a rule added to
a signature that `Search` extends must be given its reading here.

A step that receives a value of the wrong kind, for instance a `pass` over a
value that is not a walk, cannot occur in a certificate of `Search`, since
each rule's premises are the conclusions of rules of known kind. The
operations still state it, as `Unprojected(r)` for the rule $r$ at which it
occurs, and [`recognize`](#the-domain-of-the-search) reports such a value as
`Invalid`.

`through` passes its first premise on, `opened` starts a walk, `passed`
counts a matching mover, and the remaining operations build the proof steps
listed above.

```qvr
export family Projection : Type
    constructor Inert : Projection
    constructor Proof : T.Tree -> Projection
    constructor Walk : Int, T.Tree -> Projection
    constructor Placed : T.Tree -> Projection
    constructor Unprojected : String -> Projection

#! Read a certificate of the search as the explicit proof that the chain
#! operations replay. Rules that manage stores pass their first premise on.
export interpret projection : F.Search -> Projection
    rule entry = leaf
    rule seed = through
    rule accept = through_first
    rule direct = through
    rule gather = through
    rule reverse = through
    rule reversed = through
    rule settle = through
    rule check = through_first
    rule distinct = through
    rule compete = through
    rule admit = through
    rule place_first = through
    rule place_left = through
    rule place_right = through
    rule placed_join = through
    rule placed_land = through
    rule select_by_status = through_first
    rule select_on_left = through_first
    rule select_on_right = through_first
    rule complement = through
    rule specifier = through_first
    rule island_specifier = through_first
    rule store_argument = through
    rule merge_right = joined
    rule merge_left = joined
    rule merge_moving = joined
    rule keep_by_status = through_first
    rule keep_on_left = through_first
    rule keep_on_right = through_first
    rule keep_merge = joined
    rule keep_moving = joined
    rule attract = opened
    rule bypass = through
    rule pass = passed
    rule take = through
    rule put_back = through
    rule restored = through
    rule move_final = attracted
    rule move_again = attracted
    rule silent_final = attracted
    rule silent_again = attracted
    rule keep_attract = opened
    rule keep_final = attracted
    rule keep_again = attracted
    rule keep_silent_final = attracted
    rule keep_silent_again = attracted
    rule pronounce = through_first
    rule fixed_right = fixed
    rule fixed_left = fixed
    rule keep_fixed = fixed
    rule pronounce_high = attracted_fixed
    rule silent_high = attracted_fixed
    rule keep_high = attracted_fixed
    rule keep_silent_high = attracted_fixed
    rule weak_attract = opened
    rule keep_weak = opened
    rule covert_final = attracted
    rule covert_again = attracted
    rule target = opened_first
    rule land_right = attracted
    rule silent_right = attracted
    rule keep_target = opened_first
    rule keep_right = attracted
    rule keep_silent_right = attracted
    rule visit = opened
    rule raise = attracted
    rule raise_silent = attracted
    rule unattended = through
    rule vacant_step = through
    rule vacated = vacated
    rule keep_visit = opened
    rule keep_unattended = through
    rule marked_accept = through_first
    rule marked_select_by_status = through_first
    rule marked_select_on_left = through_first
    rule marked_select_on_right = through_first
    rule marked_complement = through
    rule marked_specifier = through_first
    rule marked_island_specifier = through_first
    rule marked_merge_right = joined
    rule marked_merge_left = joined
    rule marked_merge_moving = joined
    rule marked_keep_by_status = through_first
    rule marked_keep_on_left = through_first
    rule marked_keep_on_right = through_first
    rule marked_keep_merge = joined
    rule marked_keep_moving = joined
    rule marked_placed = through
    rule marked_attract = opened
    rule marked_move_final = attracted
    rule marked_move_again = attracted
    rule marked_silent_final = attracted
    rule marked_silent_again = attracted
    rule marked_keep_attract = opened
    rule marked_keep_final = attracted
    rule marked_keep_again = attracted
    rule marked_keep_silent_final = attracted
    rule marked_keep_silent_again = attracted
    rule test_property = through
    rule test_variable = through
    rule test_require = through
    rule eval_either = through
    rule eval_present = through
    rule eval_absent = through
    rule look_other_property = through
    rule look_requirement = through
    rule look_variable = through
    rule present_found = through
    rule absent_found = through
    rule present_missing = through
    rule absent_missing = through
    rule satisfied = through
    rule first_holds = through
    rule first_fails = through
    rule tested = through
    rule tested_kept = through
    rule walk_position = through
    rule walked = through
    rule share_property = through
    rule share_requirement = through
    rule share_variable = through
    rule unshared = through
    rule scan_found = through
    rule scan_other_variable = through
    rule scan_property = through
    rule scan_requirement = through
    rule scan_end = through
    rule copy_start = through
    rule flip_step = through
    rule flipped = through
    rule unite_variable = through
    rule unite_property = through
    rule unite_requirement = through
    rule among_found = through
    rule among_other = through
    rule among_end = through
    rule united = through
    rule rebuild_step = through
    rule rebuilt = through
    rule rebuilt_kept = through
    rule open_bare = through_first
    rule open_beside = opened_with
    rule open_moving = opened_with
    rule offer = through
    rule strand = through
    rule strand_silent = through
    rule stranded = through
    rule prefix = incorporated
    rule suffix = incorporated
    rule amalgam_alone = through
    rule amalgam_first = through
    rule amalgam_last = through
    rule amalgam_kept = through
    rule open_fixed = opened_fixed
    rule strand_fixed = left_in_place
    rule strand_silent_fixed = left_in_place
    rule marked_open_bare = through_first
    rule marked_open_beside = opened_with
    rule marked_open_moving = opened_with
    rule marked_offer = through
    rule marked_strand = through
    rule marked_strand_silent = through
    rule marked_stranded = through
    rule marked_prefix = joined
    rule marked_suffix = joined
    rule tested_amalgam = through
    rule rebuilt_amalgam = through
    axiom fact = inert

define inert(item : F.Search.Item) : Projection !{} =
    return Inert

define leaf(i : Int, j : Int, e : Int, features : F.Search.Item, fact : Projection) : Projection !{} =
    return Proof(T.Leaf(e))

define through(premise : Projection) : Projection !{} =
    return premise

define through_first(premise : Projection, condition : Projection) : Projection !{} =
    return premise

define joined_as(rule : String, spell : Pronunciation, selector : Projection, selected : Projection) : Projection !{} =
    case selector
        Proof(head) =>
            case selected
                Proof(argument) =>
                    return Proof(T.Join(spell, head, argument))
                Walk(_, _) =>
                    return Unprojected(rule)
                Placed(_) =>
                    return Unprojected(rule)
                Inert =>
                    return Unprojected(rule)
                Unprojected(at) =>
                    return Unprojected(at)
        Walk(_, _) =>
            return Unprojected(rule)
        Placed(_) =>
            return Unprojected(rule)
        Inert =>
            return Unprojected(rule)
        Unprojected(at) =>
            return Unprojected(at)

define joined(selector : Projection, selected : Projection) : Projection !{} =
    joined_as("merge", Pending, selector, selected)

define fixed(selector : Projection, selected : Projection) : Projection !{} =
    joined_as("fixed merge", Fixed, selector, selected)

define opened_with(selector : Projection, selected : Projection, condition : Projection) : Projection !{} =
    joined(selector, selected)

define opened_fixed(selector : Projection, selected : Projection, condition : Projection) : Projection !{} =
    fixed(selector, selected)

define left_in_place(phrase : Projection, condition : Projection) : Projection !{} =
    case phrase
        Proof(t) =>
            return Placed(t)
        Placed(_) =>
            return Unprojected("strand")
        Walk(_, _) =>
            return Unprojected("strand")
        Inert =>
            return Unprojected("strand")
        Unprojected(at) =>
            return Unprojected(at)

# The pronunciation of what an incorporated head leaves behind is chosen before
# the two heads join, and the proof records it at that step of Merge.
define incorporated(selector : Projection, phrase : Projection) : Projection !{} =
    case phrase
        Placed(t) =>
            fixed(selector, Proof(t))
        _ =>
            joined(selector, phrase)

define opened(head : Projection) : Projection !{} =
    case head
        Proof(t) =>
            return Walk(0, t)
        Walk(_, _) =>
            return Unprojected("attract")
        Placed(_) =>
            return Unprojected("attract")
        Inert =>
            return Unprojected("attract")
        Unprojected(at) =>
            return Unprojected(at)

define opened_first(head : Projection, condition : Projection) : Projection !{} =
    opened(head)

define passed(walk : Projection) : Projection !{} =
    case walk
        Walk(k, t) =>
            return Walk(k + 1, t)
        Proof(_) =>
            return Unprojected("pass")
        Placed(_) =>
            return Unprojected("pass")
        Inert =>
            return Unprojected("pass")
        Unprojected(at) =>
            return Unprojected(at)

define attracted_as(spell : Pronunciation, found : Projection) : Projection !{} =
    case found
        Walk(k, t) =>
            return Proof(T.Attract(k, spell, t))
        Proof(_) =>
            return Unprojected("move")
        Placed(_) =>
            return Unprojected("move")
        Inert =>
            return Unprojected("move")
        Unprojected(at) =>
            return Unprojected(at)

define attracted(found : Projection) : Projection !{} =
    attracted_as(Pending, found)

define attracted_fixed(found : Projection, condition : Projection) : Projection !{} =
    attracted_as(Fixed, found)

define vacated(walk : Projection) : Projection !{} =
    case walk
        Proof(t) =>
            return Proof(T.Attract(0, Pending, t))
        Walk(_, _) =>
            return Unprojected("vacated")
        Placed(_) =>
            return Unprojected("vacated")
        Inert =>
            return Unprojected("vacated")
        Unprojected(at) =>
            return Unprojected(at)

define projects(value : Projection) : String !{} =
    case value
        Proof(_) =>
            return "proof"
        Walk(_, _) =>
            return "walk"
        Placed(_) =>
            return "placed"
        Inert =>
            return "inert"
        Unprojected(at) =>
            return "unprojected at " + at

define read_placed(incorporating : Bool) : String !{} =
    let placed = Placed(T.Leaf(1))
    if incorporating then
        let read <- incorporated(Proof(T.Leaf(0)), placed)
        projects(read)
    else
        let read <- joined(Proof(T.Leaf(0)), placed)
        projects(read)

test "only a rule that joins two heads reads the place of the phrase left behind" =
    expect read_placed(incorporating=true) == "proof"
    expect read_placed(incorporating=false) == "unprojected at merge"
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
3. an empty token, which no lexical entry can spell;
4. covert movement, when the `covert` field is true and the lexicon bears
   [marks](recognizer/facts.qvr.md#features), since the chart's rules for
   marked features include no pronunciation at an intermediate landing site;
5. a lexicon with a [hypothesis](recognizer/facts.qvr.md#features).

The search ranges over Merge, Move, the [subcategories](selection.qvr.md) that
restrict them, and the options of the `Rules` record.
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
selector. A stack incorporates when a selector that requests head movement
occurs before its category, after only selectors, licensors, and the
licensors of case valuation and cycles, and the test looks past a list of
marks. `recognize` turns the
[incorporation rules](chart/attachment.qvr.md#the-domain-of-head-movement) on
only when the `heads` field is true and the lexicon has such a selector,
since without one the rules add items and no results. The two exported
functions follow.

```qvr
define incorporates(stack : Stack) : Bool !{} =
    Stack.fold[Bool](selector, passed_licensor, passed_record, passed_record, passed_named, stopped_named, stopped_category, stopped_adjunct, stopped_deferred, stopped_named, stopped_category, passed_annotated, stack)
where
    define selector(fields : Side * Incorporation * String * Bool) : Bool !{} =
        case fields[1]
            Separate =>
                return fields[3]
            Prefix =>
                return true
            Suffix =>
                return true
    define passed_licensor(fields : Strength * String * Bool) : Bool !{} =
        return fields[2]
    define passed_record(fields : String * String * Bool) : Bool !{} =
        return fields[2]
    define passed_named(fields : String * Bool) : Bool !{} =
        return fields[1]
    define stopped_named(fields : String * Bool) : Bool !{} =
        return false
    define stopped_category(fields : String * Tail) : Bool !{} =
        return false
    define stopped_adjunct(fields : Side * String * Tail) : Bool !{} =
        return false
    define stopped_deferred(rest : Bool) : Bool !{} =
        return false
    define passed_annotated(fields : P.Marks * Bool) : Bool !{} =
        return fields[1]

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
    let marked <- F.marked(lexicon)
    if capacity <= 0 || empty || (rules.covert && marked) then
        return Unsupported
    else
        let n <- D.length[String](tokens)
        let lexical <- F.words(lexicon, tokens, F.Search.weighted_nil)
        let goal_name = F.Search.name(start)
        case lexical
            D.Some(facts) =>
                let active = {order = rules.order, locality = rules.locality, specifiers = rules.specifiers, heads = rules.heads && heads, covert = rules.covert, rightward = rules.rightward}
                let optioned <- F.options(active, capacity, goal_name, facts)
                case optioned
                    D.Some(all) =>
                        let goal = F.Search.span(0, n, goal_name)
                        let found <- F.Search.Certificate.search(all, goal, items, work, F.Search.SearchOrder.Earliest)
                        case found
                            F.Search.WitnessResult.Proved(p) =>
                                let checked <- F.Search.Certificate.check(all, goal, p)
                                case checked
                                    F.Search.WitnessResult.Valid =>
                                        let tree <- projection(p)
                                        case tree
                                            Proof(t) =>
                                                return Parsed(t)
                                            Walk(_, _) =>
                                                return Invalid("certificate projects a walk of the store, not a proof")
                                            Placed(_) =>
                                                return Invalid("certificate projects a phrase without its selecting head")
                                            Inert =>
                                                return Invalid("certificate projects an input fact, not a proof")
                                            Unprojected(rule) =>
                                                return Invalid("certificate has no proof tree at " + rule)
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

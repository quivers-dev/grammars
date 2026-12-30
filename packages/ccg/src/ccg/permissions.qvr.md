---
title: "Testing a pair of slash modes"
description: "Derives the test on a single pair of slash modes from the rule instances of the modal composition chart, and checks that permissions meet by intersection."
---

The modes of two slashes determine whether they may take part in harmonic composition, in crossed composition, in both or in neither. The [modal signatures](modal.qvr.md) state this rule by rule, through the instances they license in a chart. The [category operations](rules.qvr.md) need the same information outside a chart, as a test on one pair of modes. Writing that test out a second time would leave two statements of the licensing condition that could come to disagree.

This module thus generates the test from the chart. It reflects the proof constructors of a grammar that extends `ModalComposition`, checks that each has the shape of a composition or an application, and builds the test from the permissions in the composition instances, so that a change to the licensed instances changes the test. It then checks, on all sixteen pairs, that the permissions so derived combine by intersection, which follows from the rules of [Baldridge and Kruijff (2003, §4)](https://doi.org/10.3115/1067807.1067836).

## Reading the rule instances

A grammar's proof family has one constructor per rule instance, whose fields are the premises and whose indices give the conclusion. For `ModalComposition`, each field is a span proof whose last index is the category of the premise. The generator classifies each constructor by the shapes of these categories and ignores its name.

- An application has a slash premise $X\mid_p Y$, a premise $Y$ on the side the slash points to, and the conclusion $X$. It contributes no row, since every mode admits application.
- A composition has two slash premises $X\mid_p Y$ and $Y\mid_q Z$ and the conclusion $X\mid_r Z$. The slash of the conclusion has the direction of the secondary slash, and the composition is crossed just in case the two directions differ. Its mode $r$ must be `Crossed` or `Harmonic` accordingly. It contributes the row $(p, q, \text{crossed})$.
- A lexical axiom contributes no row.

The generator refuses any other constructor with the name of its rule. A signature with a rule of a shape it does not recognize is thus rejected when the test is generated, and cannot yield a wrong test.

`Licensing` extends `ModalComposition` with one atom and a lexicon of two words. Its test checks that the chart finds one proof of a free forward slash followed by its argument and none of the reverse order, both by the weight of the goal and by the number of proofs that `parse_proofs` lists. `listed` counts the entries of a listing with the fold derived for `Licensing.Proofs`, which gives zero for the empty listing and adds one for each entry.

```qvr
import categorial as C
import ccg.modal as M
import std.data as D
import std.semiring

object Pair : FinSet 2
object Mass : Real 1

#! The modal composition chart, with one atom and a lexicon of two words
#! so that its proofs can be parsed and reflected.
deduction Licensing[W = std.semiring.LogProb] : Pair -> Pair [start=S]
    extends M.ModalComposition
    atoms A
    lexicon
        "free" : ModeFwd(Free, S, A) #[entry=free]
        "a" : A #[entry=a]

define mass(w : Real) : Real !{} =
    return exp(w)

#! The probability mass of the proofs of a two-word sentence.
program licensed : Pair -> Mass
    let chart = parse(Licensing, sentence)
    score w = chart.goal_weight()
    let m <- mass(w)
    return m

deriving (Fold) for Licensing.Proofs

define listed(rows : Licensing.Proofs) : Real !{} =
    Licensing.Proofs.fold[Real](empty, step, rows)
where
    define empty(u : Unit) : Real !{} =
        return 0.0
    define step(row : Licensing.proof_entry.Fields[Real]) : Real !{} =
        let Licensing.proof_entry.fields[i, j, t](_, _, rest) = row
        return rest + 1.0

#! The number of proofs of a two-word sentence that the proof listing gives.
program proofs : Pair -> Mass
    let rows = parse_proofs(Licensing, sentence, 4)
    let n <- listed(rows)
    return n

test "the chart applies a free slash" [numbers=float64] =
    expect licensed(sentence=["free", "a"]) == 1.0 within 1e-9
    expect licensed(sentence=["a", "free"]) == 0.0 within 1e-9
    expect proofs(sentence=["free", "a"]) == 1.0 within 1e-9
    expect proofs(sentence=["a", "free"]) == 0.0 within 1e-9

meta define head_of(i : SynIndex) : String !{} =
    case i
        IndexName(n) =>
            return n
        IndexApply(h, _) =>
            return h
        _ =>
            return ""

meta define arguments_of(i : SynIndex) : Seq[SynIndex] !{} =
    case i
        IndexApply(_, xs) =>
            return xs
        _ =>
            return SeqNil

meta define nth_index(xs : Seq[SynIndex], k : Int) : SynIndex !{refusal} =
    case xs
        SeqCons(x, rest) =>
            if k == 0 then
                return x
            else
                nth_index(rest, k - 1)
        SeqNil =>
            refuse[SynIndex]("an index has too few arguments")

#! The category of a span-proof premise is its last index.
meta define category_of(label : String, t : SynType) : SynIndex !{refusal} =
    case t
        TypeApply(_, _, indices) =>
            nth_index(indices, 2)
        _ =>
            refuse[SynIndex]("rule " + label + " has a premise that is not a span proof")

meta define same(a : SynIndex, b : SynIndex) : Bool !{} =
    let x <- head_of(a)
    let y <- head_of(b)
    let xs <- seq_length[SynIndex](arguments_of(a))
    let ys <- seq_length[SynIndex](arguments_of(b))
    return x == y && xs == 0 && ys == 0

#! The direction of a slash Mode?(p, X, Y), or "" for any other category.
meta define direction_of(c : SynIndex) : String !{} =
    let h <- head_of(c)
    let n <- seq_length[SynIndex](arguments_of(c))
    if (h == "ModeFwd" || h == "ModeBwd") && n == 3 then
        return h
    else
        return ""
```

## Generating the test

The reflected index of a slash identifies its mode by the sort of the mode and the atom of that sort, each qualified by the deduction that owns it. For instance, `Licensing.Mode::Licensing.Harmonic` is one of the four modes of this chart. `find_mode` compares such a name with the qualified name of each label of [`mode_labels`](modal.qvr.md#the-four-modes), and it refuses a name that matches none. It reads the owner's name off an index built on `Licensing`, which recovers the name of the deduction in the module that defines the chart, so that an importer recognizes the same four modes.

`classify` returns the condition contributed by one constructor, and `rows` collects the conditions in order. The generated `admits(primary, secondary, crossed)` is a disjunction over the rows, each of which compares the two permission names and the crossing flag with its own. `admits` is private to this module, and the exported operations of the next section are the interface to it.

```qvr
#! An application with the functor on the given side: the argument equals
#! the slash's argument and the conclusion its result.
meta define application(functor : SynIndex, argument : SynIndex, result : SynIndex) : Bool !{refusal} =
    let x <- nth_index(arguments_of(functor), 1)
    let y <- nth_index(arguments_of(functor), 2)
    let a <- same(y, argument)
    let b <- same(x, result)
    return a && b

#! Whether the argument of the primary slash is the result of the secondary.
meta define linked(primary : SynIndex, secondary : SynIndex) : Bool !{refusal} =
    let y <- nth_index(arguments_of(primary), 2)
    let y2 <- nth_index(arguments_of(secondary), 1)
    same(y, y2)

#! Keep the scope of each mode when matching a reflected index to its label.
meta define find_mode(name : String, labels : Seq[String]) : String !{refusal} =
    case labels
        SeqNil =>
            refuse[String]("unknown mode " + name + " in Licensing")
        SeqCons(label, rest) =>
            let owner <- head_of(IndexApply("Licensing", SeqNil))
            let expected = owner + ".Mode::" + owner + "." + label
            if name == expected then
                return label
            else
                find_mode(name, rest)

meta define mode_label(i : SynIndex) : String !{refusal} =
    let name <- head_of(i)
    let labels <- M.mode_labels()
    find_mode(name, labels)

#! The row of a composition X|p Y, Y|q Z => X|r Z, as a condition on the
#! parameters of the generated test.
meta define composition(label : String, primary : SynIndex, secondary : SynIndex, result : SynIndex) : SynValue !{refusal} =
    let p <- nth_index(arguments_of(primary), 0)
    let x <- nth_index(arguments_of(primary), 1)
    let q <- nth_index(arguments_of(secondary), 0)
    let z <- nth_index(arguments_of(secondary), 2)
    let r <- nth_index(arguments_of(result), 0)
    let x2 <- nth_index(arguments_of(result), 1)
    let z2 <- nth_index(arguments_of(result), 2)
    let d1 <- direction_of(primary)
    let d2 <- direction_of(secondary)
    let dr <- direction_of(result)
    let crossed = not (d1 == d2)
    let mode <- mode_label(r)
    let harmonic_row = (not crossed) && mode == "Harmonic"
    let crossed_row = crossed && mode == "Crossed"
    let kept <- same(x, x2)
    let passed <- same(z, z2)
    if kept && passed && dr == d2 && (harmonic_row || crossed_row) then
        let pn <- mode_label(p)
        let qn <- mode_label(q)
        let first = ValueBinary("==", ValueVar("primary"), ValueString(pn))
        let second = ValueBinary("==", ValueVar("secondary"), ValueString(qn))
        let kind = ValueBinary("==", ValueVar("crossed"), ValueBool(crossed))
        return ValueBinary("&&", first, ValueBinary("&&", second, kind))
    else
        refuse[SynValue]("rule " + label + " combines two slashes but is not a modal composition")

#! The condition contributed by a binary rule, false for an application.
meta define binary(label : String, left : SynIndex, right : SynIndex, out : SynIndex) : SynValue !{refusal} =
    let dl <- direction_of(left)
    let dr <- direction_of(right)
    if dl == "ModeFwd" && dr == "" then
        let ok <- application(left, right, out)
        if ok then
            return ValueBool(false)
        else
            refuse[SynValue]("rule " + label + " is not a forward application")
    else
        if dr == "ModeBwd" && dl == "" then
            let ok <- application(right, left, out)
            if ok then
                return ValueBool(false)
            else
                refuse[SynValue]("rule " + label + " is not a backward application")
        else
            if dl == "" || dr == "" then
                refuse[SynValue]("rule " + label + " combines its premises in an unsupported shape")
            else
                let forward <- linked(left, right)
                let backward <- linked(right, left)
                if dl == "ModeFwd" && forward && not backward then
                    composition(label, left, right, out)
                else
                    if dr == "ModeBwd" && backward && not forward then
                        composition(label, right, left, out)
                    else
                        refuse[SynValue]("rule " + label + " has no unique primary premise")

#! Whether a constructor is the lexical axiom: one string field and the
#! three span indices.
meta define lexical(fields : Seq[FieldDesc], result : Seq[SynIndex]) : Bool !{} =
    let width <- seq_length[SynIndex](result)
    case fields
        SeqCons(FieldDesc(_, TypeName(n), _), SeqNil) =>
            return n == "String" && width == 3
        _ =>
            return false

#! The condition contributed by one constructor, false when it contributes
#! no row.
meta define classify(c : CtorDesc) : SynValue !{refusal} =
    let CtorDesc(label, _, fields, result, _) = c
    let axiom <- lexical(fields, result)
    if axiom then
        return ValueBool(false)
    else
        case fields
            SeqCons(FieldDesc(_, left_type, _), SeqCons(FieldDesc(_, right_type, _), SeqNil)) =>
                let left <- category_of(label, left_type)
                let right <- category_of(label, right_type)
                let out <- nth_index(result, 2)
                binary(label, left, right, out)
            _ =>
                refuse[SynValue]("rule " + label + " is neither a lexical axiom nor a binary rule")

meta define rows(cs : Seq[CtorDesc]) : SynValue !{refusal} =
    case cs
        SeqNil =>
            return ValueBool(false)
        SeqCons(c, rest) =>
            let here <- classify(c)
            let more <- rows(rest)
            return ValueBinary("||", here, more)

#! Generate admits(primary, secondary, crossed) from the rule instances.
meta define Admits(d : Desc, instances : Seq[String]) : Seq[SynDecl] !{refusal} =
    let Desc(_, _, _, ctors) = d
    let body <- rows(ctors)
    let first = Param("primary", TypeName("String"))
    let second = Param("secondary", TypeName("String"))
    let kind = Param("crossed", TypeName("Bool"))
    let params = SeqCons(first, SeqCons(second, SeqCons(kind, SeqNil)))
    let test = DeclComputation("admits", SeqNil, params, TypeName("Bool"), RowClosed(SeqNil), CompReturn(body))
    return SeqCons(test, SeqNil)

deriving (Admits) for Licensing.SpanProof
```

## The test on one pair

In a reified category, the mode names `"*"`, `"diamond"`, `"cross"` and `"."` represent `Star`, `Harmonic`, `Crossed` and `Free`, respectively. The unmarked calculus uses plain slashes throughout. `Modality` gives the four permissions as values, and `entry` returns the name of each as the signatures spell it.

`result_mode` implements the condition $k \in \mathcal{L}(p) \cap \mathcal{L}(q)$ of the [modal module](modal.qvr.md#the-four-modes) for a single pair, where $k$ is crossed if its third argument is true and harmonic otherwise. It returns the mode of the rule when the generated test admits the step, and `None` when it does not. Two plain slashes always yield a plain slash. A pair with one plain and one marked slash, or with a mode name outside the four, yields `None`. `licenses` asks whether a mode admits the step when paired with itself, and `known` recognizes the four mode names and the plain slash. These operations inspect only the two slashes they are given, so a grammar with restrictions on other slashes must enforce those restrictions separately.

The example below checks one blocked and one licensed pair: a star on the secondary slash blocks harmonic composition with a free primary, and two free slashes composed with crossing yield a crossed slash.

```qvr example
let free = C.Restricted(".")
expect result_mode(free, C.Restricted("*"), false) == D.None
expect result_mode(free, free, true) == D.Some(C.Restricted("cross"))
```

The test covers the plain slash, pairs that mix a plain with a marked slash, an unrecognized mode name and two marked modes.

```qvr
#! The four permissions as values.
export family Modality : Type deriving (Eq)
    constructor Neither : Modality
    constructor Parallel : Modality
    constructor Opposite : Modality
    constructor Either : Modality

#! The name of a permission in the signatures.
export define entry(p : Modality) : String !{} =
    case p
        Neither =>
            return "Star"
        Parallel =>
            return "Harmonic"
        Opposite =>
            return "Crossed"
        Either =>
            return "Free"

define read_mode(name : String) : D.Option[Modality] !{} =
    let names = D.Cons(("*", Neither), D.Cons(("diamond", Parallel), D.Cons(("cross", Opposite), D.Cons((".", Either), D.Nil))))
    D.lookup[String, Modality](D.eq_string, name, names)

#! Recognize the four mode names and C.Plain, which belongs to the unmarked
#! calculus. An unrecognized name fails this check.
export define known(mode : C.Mode) : Bool !{} =
    case mode
        C.Plain =>
            return true
        C.Restricted(name) =>
            let parsed <- read_mode(name)
            D.is_some[Modality](parsed)

#! The structural rule determines the mode of the result. Its two input
#! slashes must either both be plain or both bear modes compatible with the
#! rule.
export define result_mode(primary : C.Mode, secondary : C.Mode, crossed : Bool) : D.Option[C.Mode] !{} =
    case (primary, secondary)
        (C.Plain, C.Plain) =>
            return D.Some(C.Plain)
        (C.Restricted(x), C.Restricted(y)) =>
            let p <- read_mode(x)
            let q <- read_mode(y)
            case (p, q)
                (D.Some(left), D.Some(right)) =>
                    let first <- entry(left)
                    let second <- entry(right)
                    let allowed <- admits(first, second, crossed)
                    if allowed then
                        if crossed then
                            return D.Some(C.Restricted("cross"))
                        else
                            return D.Some(C.Restricted("diamond"))
                    else
                        return D.None
                _ =>
                    return D.None
        _ =>
            return D.None

#! A single mode licenses a step if pairing it with itself admits the step.
export define licenses(mode : C.Mode, crossed : Bool) : Bool !{} =
    let result <- result_mode(mode, mode, crossed)
    D.is_some[C.Mode](result)

test "plain, mixed, malformed and marked inputs" =
    expect known(C.Plain) == true
    expect known(C.Restricted("*")) == true
    expect known(C.Restricted("?")) == false
    expect licenses(C.Plain, true) == true
    expect licenses(C.Restricted("?"), true) == false
    expect licenses(C.Restricted("diamond"), false) == true
    expect licenses(C.Restricted("cross"), false) == false
    expect result_mode(C.Plain, C.Plain, false) == D.Some(C.Plain)
    expect result_mode(C.Restricted("."), C.Plain, true) == D.None
    expect result_mode(C.Plain, C.Restricted("."), false) == D.None
    expect result_mode(C.Restricted("?"), C.Restricted("."), false) == D.None
```

## Permissions meet by intersection

Each permission is a subset of $\lbrace\text{harmonic}, \text{crossed}\rbrace$, and the test on a pair admits a rule type just in case both subsets contain it. Reading off which rule types a pair admits thus defines a binary operation on permissions, and that operation should be intersection.

The theory `BoundedMeet` below states the laws of a meet with a top and a bottom element. The model `ModeIntersection` interprets the operation by asking the generated test about both rule types, with the free mode as the top and the application-only mode as the bottom, and the compiler checks the laws of the model over the four permissions. `UnboundedMeet` is its reduct to the laws of a meet alone. The property compares the operation with intersection, writing each permission as the pair of truth values that say which rule types it admits. Since its four variables are Boolean, the checker enumerates all sixteen pairs.

```qvr
define classify_pair(harmonic : Bool, crossed : Bool) : Modality !{} =
    if harmonic then
        if crossed then
            return Either
        else
            return Parallel
    else
        if crossed then
            return Opposite
        else
            return Neither

#! The permission that the generated test grants to a pair.
export define intersection(p : Modality, q : Modality) : Modality !{} =
    let first <- entry(p)
    let second <- entry(q)
    let h <- admits(first, second, false)
    let c <- admits(first, second, true)
    classify_pair(h, c)

define any_mode() : Modality !{} =
    return Either

define no_mode() : Modality !{} =
    return Neither

theory Meet
    sorts Element
    operations
        meet : Element, Element -> Element
    equations
        commutes : meet(x, y) = meet(y, x)
        associates : meet(x, meet(y, z)) = meet(meet(x, y), z)
        idempotent : meet(x, x) = x

theory BoundedMeet
    include Meet
    operations
        top : Element
        bottom : Element
    equations
        identity : meet(x, top) = x
        annihilation : meet(x, bottom) = bottom

view forget_bounds : Meet -> BoundedMeet
    meet => meet

model ModeIntersection of BoundedMeet
    Element = Modality
    meet = intersection
    top = any_mode
    bottom = no_mode

model UnboundedMeet = reduct ModeIntersection along forget_bounds

property "permission intersection is componentwise" forall (a : Bool, b : Bool, c : Bool, d : Bool) =
    let p = classify_pair(a, b)
    let q = classify_pair(c, d)
    expect intersection(p, q) == classify_pair(a && c, b && d)
```

For derivations in which a slash also prefers a direction or can become inert, see the [O-CCG signatures](openccg.qvr.md). The [conformance tests](examples/conformance.qvr.md#the-modes-of-a-raised-category) check the category operations against the rules stated here, and the [host checks](../../checks/test_ccg_formalisms.py) compare all 32 choices of two modes and a rule type with an independent transcription.

## References

- Baldridge, J., & Kruijff, G.-J. M. (2003). Multi-modal combinatory categorial grammar. *Proceedings of the 10th Conference of the European Chapter of the Association for Computational Linguistics*, 211–218. [doi:10.3115/1067807.1067836](https://doi.org/10.3115/1067807.1067836)

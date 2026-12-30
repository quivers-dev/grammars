---
title: "Interpreting grammatical evidence"
description: "Types an interpreter as a function from grammatical evidence to a meaning or a diagnostic, and composes interpreters in stages."
---

A package that reads meanings off derivations has to fix three things: the
evidence it takes, the meaning it returns, and the reasons for which it can
fail to return one. The grammar determines the evidence and
the reasons, and the consumer determines the meaning representation it needs.
This module gives that arrangement a type and two operations that build one
interpreter from another.

## Interpreters and their failures

An `Interpreter[Evidence, Problem, Meaning]` is a function without effects
from evidence to either a meaning or a diagnostic of type `Problem`, that is,
a partial function on evidence that says why it is undefined where it is. The
interpreters of `mg.derivations` and `tlg.semantics` have this type. Evidence can include a derivation and a lexical assignment, a derivation
together with the derived tree, or several structures and the correspondences
between them. To inspect the shape of a derivation tree without interpreting
it, use [derivations](derivation.qvr.md).

`map_meaning` composes an interpreter with a total operation on the resulting
meaning and returns the diagnostic of a failed interpretation unchanged.
`compose` composes an interpreter with a second interpreter, which takes the
first one's meaning as its evidence and may itself fail. The diagnostic of the
composite has the type `Failure[First, Second]`: `EvidenceRejected` contains
the diagnostic of the first stage, and `MeaningRejected` that of the second.
The second stage runs only when the first succeeds. Both operations are
parametric in the evidence and meaning types, and a meaning can itself be a
function, for instance from contexts to truth values.

The block below defines the two types and the two operations.

```qvr
import std.data as D

#! An interpretation of native evidence with a typed diagnostic.
export family Interpreter[Evidence : Type, Problem : Type, Meaning : Type] : Type = Evidence -> D.Result[Problem, Meaning] !{}

#! Distinguishes rejection of the evidence from rejection of its meaning.
export family Failure[First : Type, Second : Type] : Type deriving (Eq, Show)
    constructor EvidenceRejected : First -> Failure[First, Second]
    constructor MeaningRejected : Second -> Failure[First, Second]

#! Transform a successful meaning while preserving the evidence diagnostic.
export define map_meaning[Evidence : Type, Problem : Type, A : Type, B : Type](
    read : Interpreter[Evidence, Problem, A],
    transform : A -> B !{},
) : Interpreter[Evidence, Problem, B] !{} =
    return evidence -> apply(evidence)
where
    define apply(evidence : Evidence) : D.Result[Problem, B] !{} =
        let result <- read(evidence)
        case result
            D.Ok(value) =>
                let mapped <- transform(value)
                return D.Ok(mapped)
            D.Err(problem) =>
                return D.Err(problem)

#! Apply a second interpretation to a successful meaning.
export define compose[Evidence : Type, First : Type, Second : Type, A : Type, B : Type](
    read : Interpreter[Evidence, First, A],
    next : Interpreter[A, Second, B],
) : Interpreter[Evidence, Failure[First, Second], B] !{} =
    return evidence -> apply(evidence)
where
    define apply(evidence : Evidence) : D.Result[Failure[First, Second], B] !{} =
        let result <- read(evidence)
        case result
            D.Err(problem) =>
                return D.Err(EvidenceRejected(problem))
            D.Ok(value) =>
                let interpreted <- next(value)
                case interpreted
                    D.Ok(meaning) =>
                        return D.Ok(meaning)
                    D.Err(problem) =>
                        return D.Err(MeaningRejected(problem))
```

## A two-stage lookup

In the example below, the evidence pairs a requested occurrence with a record
that assigns a value to one occurrence. The first stage, `lookup`, returns the
value or fails with the requested occurrence, and the second,
`assert_nonempty`, rejects an empty value. `run_linked` applies their
composite.

```qvr
family Assignment : Type = {occurrence : Int, value : String}

define lookup(evidence : Int * Assignment) : D.Result[Int, String] !{} =
    let (requested, assignment) = evidence
    if requested == assignment.occurrence then
        return D.Ok(assignment.value)
    else
        return D.Err(requested)

define assert_nonempty(value : String) : D.Result[String, Bool] !{} =
    if value == "" then
        return D.Err("missing predicate")
    else
        return D.Ok(true)

define run_linked(requested : Int, occurrence : Int, value : String) : D.Result[Failure[Int, String], Bool] !{} =
    let assignment : Assignment = {occurrence = occurrence, value = value}
    let read <- compose[Int * Assignment, Int, String, String, Bool](lookup, assert_nonempty)
    read((requested, assignment))
```

The three expectations cover the three outcomes of `compose`: success at both
stages, failure at the first stage with the requested occurrence 2, and
failure at the second with its message. They check `compose` on these inputs only.

```qvr example
expect run_linked(1, 1, "sleep") == D.Ok(true)
expect run_linked(2, 1, "sleep") == D.Err(EvidenceRejected(2))
expect run_linked(1, 1, "") == D.Err(MeaningRejected("missing predicate"))
```

The final example checks `map_meaning` on the same lookup. `nonempty` is a test for a nonempty value and `unchanged` is the identity function, and `run_mapped` and `run_unchanged` map each of them over `lookup`.

```qvr
define nonempty(value : String) : Bool !{} =
    return value != ""

define unchanged(value : String) : String !{} =
    return value

define run_mapped(requested : Int, occurrence : Int, value : String) : D.Result[Int, Bool] !{} =
    let assignment : Assignment = {occurrence = occurrence, value = value}
    let read <- map_meaning[Int * Assignment, Int, String, Bool](lookup, nonempty)
    read((requested, assignment))

define run_unchanged(requested : Int, occurrence : Int, value : String) : D.Result[Int, String] !{} =
    let assignment : Assignment = {occurrence = occurrence, value = value}
    let read <- map_meaning[Int * Assignment, Int, String, String](lookup, unchanged)
    read((requested, assignment))

define run_lookup(requested : Int, occurrence : Int, value : String) : D.Result[Int, String] !{} =
    let assignment : Assignment = {occurrence = occurrence, value = value}
    lookup((requested, assignment))
```

Mapping a test for a nonempty value over a successful lookup gives the result of the test, a failed lookup is passed through with its diagnostic, and mapping the identity function gives the result of the lookup itself on each of three inputs.

```qvr example
expect run_mapped(1, 1, "sleep") == D.Ok(true)
expect run_mapped(1, 1, "") == D.Ok(false)
expect run_mapped(2, 1, "sleep") == D.Err(2)
expect run_unchanged(1, 1, "sleep") == run_lookup(1, 1, "sleep")
expect run_unchanged(2, 1, "sleep") == run_lookup(2, 1, "sleep")
expect run_unchanged(1, 1, "") == run_lookup(1, 1, "")
```

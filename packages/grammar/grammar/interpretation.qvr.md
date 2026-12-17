---
title: "Interpreting grammatical evidence"
description: "Types an interpreter as a function from grammatical evidence to a meaning or a diagnostic, and composes interpreters in stages."
---

A package that reads meanings off derivations has to fix three things: the
evidence it takes, the meaning it returns, and the reasons it can fail to
return one. The grammar determines the evidence and the reasons, and the
consumer determines the meaning representation it needs. This module gives
that arrangement a type, `Interpreter[Evidence, Problem, Meaning]`, a function
from evidence to either a meaning or a diagnostic of type `Problem`. The
interpreters of `ccg.proof`, `mg.derivations`, and `tlg.semantics` have this
type.

Evidence can include a derivation and a lexical assignment, a derivation
together with the derived tree, or several structures and the
correspondences between them. To inspect the shape of a derivation tree
without interpreting it, use [derivations](derivation.qvr.md).

`map_meaning` composes an interpretation with a total operation on the
resulting meaning. `compose` composes it with a second, potentially partial
interpretation. If either step fails, `compose` reports the stage and
retains its diagnostic. The two operations work with any evidence and
meaning types, and a meaning can itself be a function, for instance from
contexts to truth values.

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

In the example below, the evidence pairs a requested occurrence with a record
that assigns a value to one occurrence. The first stage returns the value or
fails with the requested occurrence, and the second rejects an empty value.
The result of `compose` says which stage failed and carries its diagnostic.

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

```qvr example
expect run_linked(1, 1, "sleep") == D.Ok(true)
expect run_linked(2, 1, "sleep") == D.Err(EvidenceRejected(2))
expect run_linked(1, 1, "") == D.Err(MeaningRejected("missing predicate"))
```

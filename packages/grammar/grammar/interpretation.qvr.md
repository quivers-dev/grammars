# Interpreting grammatical evidence

An interpretation assigns a meaning to evidence from a grammar. The grammar
determines what counts as evidence and why an interpretation can fail. A
consumer determines what meaning representation it needs. Both choices
appear in the type of the interpreter.

Evidence can include a derivation and a lexical assignment, a derivation
together with the derived tree, or several structures and the
correspondences between them. A grammar can use a feature graph or a
derivation with open hypotheses directly. To inspect the shape of an
ordinary derivation tree, use [derivations](derivation.qvr.md).

`map_meaning` composes an interpretation with a total operation on the
resulting meaning. `compose` composes it with a second, potentially partial
interpretation. If either step fails, `compose` reports the stage and
retains its diagnostic. The two operations work with any evidence and
meaning types. A meaning can itself be a function from contexts or a law
over responses.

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

The evidence pairs a requested argument occurrence with a record that
associates an occurrence with a value. Both diagnostics travel through
the same composition.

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

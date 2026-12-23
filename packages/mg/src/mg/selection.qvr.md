---
title: "Lexical selection and agreement"
description: "Encodes case, agreement, and selectional restrictions as marks on features, with requirement tests and percolation that preserve locality."
---

A grammar should be able to state case, agreement, and lexical selection without multiplying its movers. A verb that selects a nominal object does not accept
every nominal, and a tense head that attracts a subject requires that subject
to be nominative and, in English, to agree with the verb. Encoding each such
distinction as a separate base feature would split one mover slot into
several: if nominative and accusative were different licensees, a subject and
an object would not compete for the same licensor, and the Shortest Move
Constraint would not constrain them.

We follow [Torr (2018, §§3.1–3.3)](https://doi.org/10.18653/v1/P18-1055) in
treating case, agreement, and lexical selection as *subcategories* of a
structure-building feature. A subcategory constrains whether two features can
check each other while leaving the base feature, and thus
[locality](locality.qvr.md#locality), unchanged. This module defines the marks
that a feature can bear and the two operations on them that
[`merge`](operations.qvr.md#merge) and [`move_at`](operations.qvr.md#move) call:
`allows`, which tests a requirement, and `percolate`, which passes checked
information up the feature sequence of a head.

## Marks

A feature bears a finite list of marks of three kinds. A *property* such as
`Property("nom")` states something that the item has. A *requirement* such as
`Require(Present("nom"))` states something that the feature demands of the
feature it checks. A *variable* such as `Variable("x")` links two positions in
the feature sequence of one lexical item. A feature can bear several
properties at once, which is how a syncretic form such as English *you*, with
both nominative and accusative uses, is represented.

The three families below define requirements, single marks, and lists of
marks, where `Bare` is the empty list. A feature sequence attaches a list to a
feature with the constructors `Annotated` and `Specified` of
[`mg.chains`](chains.qvr.md#structure-building-features-and-subcategories).

```qvr
export family Requirement : Type deriving (Eq, Fold)
    constructor Present : String -> Requirement
    constructor Absent : String -> Requirement
    constructor Either : Requirement * Requirement -> Requirement

export family Information : Type deriving (Eq)
    constructor Property : String -> Information
    constructor Require : Requirement -> Information
    constructor Variable : String -> Information

export family Marks : Type deriving (Eq, Fold)
    constructor Bare : Marks
    constructor Mark : Information * Marks -> Marks
```

## Testing a selectional requirement

Let $P$ be the set of properties on the negative feature, that is, on the
category or licensee being checked. Satisfaction of a requirement is defined
by

$$
P \models \mathrm{Present}(p) \iff p \in P,
\qquad
P \models \mathrm{Absent}(p) \iff p \notin P,
\qquad
P \models \mathrm{Either}(\rho_1, \rho_2) \iff P \models \rho_1 \text{ or } P \models \rho_2,
$$

and a positive feature with requirements $\rho_1, \ldots, \rho_n$ can check
the negative feature just in case

$$
\mathrm{allows} \iff P \models \rho_i \text{ for every } i.
$$

The requirements on the checking feature are thus interpreted conjunctively,
and `Either` expresses inclusive disjunction. The test is asymmetric:
properties on the positive feature and requirements on the negative feature do
not enter into it. A selector with no requirements checks any category of the
right name, since `allows(Bare, negative)` is true, and so `merge` and
`move_at` treat a grammar without marks as they would if this module were
absent.

In the definitions below, `contains` tests membership in a list of marks,
`holds` is the relation $P \models \rho$, and the exported
`allows(positive, negative)` takes the marks of the checking feature first. All three are total,
have no effect, and are folds that `Marks` and `Requirement` derive.

```qvr
define contains(item : Information, marks : Marks) : Bool !{} =
    Marks.fold[Bool](absent, present, marks)
where
    define absent(nothing : Unit) : Bool !{} =
        return false
    define present(fields : Information * Bool) : Bool !{} =
        let same <- Information.eq(fields[0], item)
        return same || fields[1]

define holds(requirement : Requirement, marks : Marks) : Bool !{} =
    Requirement.fold[Bool](present, absent, either, requirement)
where
    define present(name : String) : Bool !{} =
        contains(Property(name), marks)
    define absent(name : String) : Bool !{} =
        let found <- contains(Property(name), marks)
        return not found
    define either(fields : Bool * Bool) : Bool !{} =
        return fields[0] || fields[1]

#! Check requirements on the positive feature against the set of properties on
#! its counterpart. Present fails if the relevant property is missing.
export define allows(positive : Marks, negative : Marks) : Bool !{} =
    Marks.fold[Bool](none, check, positive)
where
    define none(nothing : Unit) : Bool !{} =
        return true
    define check(fields : Information * Bool) : Bool !{} =
        case fields[0]
            Require(criterion) =>
                let ok <- holds(criterion, negative)
                return ok && fields[1]
            _ =>
                return fields[1]
```

## Percolation

Agreement between a subject and a verb is not checked where either is merged.
The verb's requirement has to reach the tense head whose licensor attracts the
subject, and the complementizer's finiteness has to come from the clause it
selects. A variable expresses such a link: when a positive feature bearing the
variable $x$ checks a negative feature with marks $N$, every later position of
the same head that also bears $x$ inherits the properties and requirements in
$N$. For one such position, the result is

$$
\mathrm{percolate}(M^{+}, N, M) =
\begin{cases}
M \cup (N \setminus \mathrm{Var}) & \text{if } M^{+} \text{ and } M \text{ share a variable,}\\
M & \text{otherwise,}
\end{cases}
$$

where $M^{+}$ is the list of marks on the checking feature, $M$ is the list on
the later position, and $\mathrm{Var}$ is the set of variables. Two details of
the union need comment. First, variables are not copied, since a variable is
scoped to the lexical entry that states it and has no meaning on another item.
Second, the union suppresses duplicates, so percolating the same information
through several steps leaves one copy of each property and requirement. In the
resulting list, the marks copied from $N$ precede those of $M$.

The traversal of a feature sequence that applies `percolate` at each annotated
position is `carry` in
[`mg.chains`](chains.qvr.md#structure-building-features-and-subcategories).
The definitions below are `coindexed`, which tests whether two lists share a
variable, `union`, both folds over `Marks`, and the exported
`percolate(positive, negative, target)`, whose arguments are $M^{+}$, $N$, and
$M$ in that order.

```qvr
define coindexed(positive : Marks, target : Marks) : Bool !{} =
    Marks.fold[Bool](none, shared, positive)
where
    define none(nothing : Unit) : Bool !{} =
        return false
    define shared(fields : Information * Bool) : Bool !{} =
        case fields[0]
            Variable(name) =>
                let found <- contains(Variable(name), target)
                return found || fields[1]
            _ =>
                return fields[1]

# Variables remain local to their lexical entry. Taking the union at each step
# prevents repeated percolation from duplicating a property or requirement.
define union(source : Marks, target : Marks) : Marks !{} =
    Marks.fold[Marks](start, add, source)
where
    define start(nothing : Unit) : Marks !{} =
        return target
    define add(fields : Information * Marks) : Marks !{} =
        case fields[0]
            Variable(_) =>
                return fields[1]
            x =>
                let exists <- contains(x, fields[1])
                if exists then
                    return fields[1]
                else
                    return Mark(x, fields[1])

#! Pass the checked information to each remaining coindexed position on this
#! head.
export define percolate(positive : Marks, negative : Marks, target : Marks) : Marks !{} =
    let related <- coindexed(positive, target)
    if related then
        union(negative, target)
    else
        return target
```

The two expectations below check `allows` on a syncretic form, whose
properties `acc` and `nom` satisfy a requirement for `nom`, and on a negative
requirement that an accusative form fails.

```qvr example
expect allows(positive=Mark(Require(Present("nom")), Bare), negative=Mark(Property("acc"), Mark(Property("nom"), Bare)))
expect not allows(positive=Mark(Require(Absent("acc")), Bare), negative=Mark(Property("acc"), Bare))
```

The [agreement examples](examples/agreement.qvr.md) build a clause in which the
object's case, the subject's case, and subject agreement are checked at three
different steps, and they check that a subject and an object with different
case values still compete under
[shortest move](examples/agreement.qvr.md#agreement-and-locality). For the way
in which a checked case value restricts across-the-board movement, see
[case valuation](operations.qvr.md#case-valuation).

## References

- Torr, J. (2018). Constraining MGbank: Agreement, l-selection and supertagging in Minimalist Grammars. *Proceedings of the 56th Annual Meeting of the Association for Computational Linguistics (Volume 1: Long Papers)*, 590–600. [doi:10.18653/v1/P18-1055](https://doi.org/10.18653/v1/P18-1055)

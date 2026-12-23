---
title: "Searching the same grammar"
description: "Runs the recognizer on remnant movement, silent cycles, token boundaries, and stores holding more than two movers, and replays hand-written proofs of a copying grammar."
---

A search over strings should find the derivations that the chart counts, and it must stop somewhere. The [recognizer](../recognizer.qvr.md) runs the
rules of the [chart](../chart.qvr.md) on a lexicon supplied at run time, and
the two should agree wherever both apply. This example runs the recognizer on
the remnant-movement grammar that the
[chart example](charts.qvr.md#remnant-movement) counts, and then on grammars
that test the domain of the search, the treatment of tokens, and stores with
more than two movers. One section, on a grammar with head movement, lies
outside that domain and checks hand-written proofs.

In every test of the search, a proof that the recognizer returns is replayed
with [`realize`](../derivations.qvr.md#one-grammar-for-the-entire-tree)
against the original lexicon and rules. An expected string thus requires both
that the search found a proof and that the interpreter accepts it. The helper
`replay` reports a rejected string as `D.None`, a request outside the domain
of the search as the string `unsupported`, and a search stopped by its bounds
or a certificate that fails its check by a string that begins with
`incomplete` or `invalid`.

## Remnant movement again

The lexicon is the one of
[Harkema (2000, Examples 1–2)](https://aclanthology.org/2000.iwpt-1.13/). The
recognizer derives *1 4 2 3*, with two chains waiting at once, and rejects the
order *1 2 4 3*. The fence below imports the modules, defines `replay` and
the lexicon, and tests both orders.

```qvr
import mg.chains as M
import mg.examples.rule_profiles as Profiles
import mg.derivations as T
import mg.recognizer as R
import mg.recognizer.facts as F
import mg.selection as P
import std.data as D
open M
open T

define replay(rules : Rules, lexicon : D.List[Entry], start : String, tokens : D.List[String]) : D.Option[String] !{} =
    let answer <- R.recognize(rules, lexicon, start, tokens)
    case answer
        R.Parsed(proof) =>
            realize(rules, lexicon, start, proof)
        R.Rejected =>
            return D.None
        R.Unsupported =>
            return D.Some("unsupported")
        R.Incomplete(reason) =>
            return D.Some("incomplete " + reason)
        R.Invalid(reason) =>
            return D.Some("invalid " + reason)

export define remnant(tokens : D.List[String]) : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let one = Item("1", Sel(ByStatus, Separate, "b", Cat("a", Lce("p", End))))
    let two = Item("2", Cat("b", Lce("q", End)))
    let three = Item("3", Sel(ByStatus, Separate, "a", Lic(Overt, "q", Cat("d", End))))
    let four = Item("4", Sel(ByStatus, Separate, "d", Lic(Overt, "p", Cat("c", End))))
    let lexicon = D.Cons(one, D.Cons(two, D.Cons(three, D.Cons(four, D.Nil))))
    replay(rules, lexicon, "c", tokens)

test "recover and replay a proof with two remnant chains" =
    expect remnant(tokens=D.Cons("1", D.Cons("4", D.Cons("2", D.Cons("3", D.Nil))))) == D.Some("1423")
    expect remnant(tokens=D.Cons("1", D.Cons("2", D.Cons("4", D.Cons("3", D.Nil))))) == D.None
```

## Silent cycles

A silent lexical entry of the start category derives the empty string, and so
recognition of an empty token list can succeed. The lexicon here also has a
silent head ${=}c\ c$ that selects a clause and projects a clause. That head
can apply any number of times, and every application yields an item with
the same interval and the same features as before. Since the closure of the
deduction contains each item once, the search adds no item after the first
application and stops, whether or not a goal is reachable.

The test makes three requests on an empty token list. The first has a
silent clause and is parsed. The other two, a start category that the lexicon
cannot project and a lexicon whose only clause is overt, are rejected, and
neither search runs into its bounds.

```qvr
define nullable(start : String, token : String) : String !{} =
    let rules <- Profiles.standard()
    let root = Item(token, Cat("c", End))
    let identity = Item("", Sel(ByStatus, Separate, "c", Cat("c", End)))
    let items = D.Cons(identity, D.Cons(root, D.Nil))
    let parsed <- R.recognize(rules, items, start, D.Nil)
    case parsed
        R.Parsed(_) =>
            return "parsed"
        R.Rejected =>
            return "rejected"
        R.Unsupported =>
            return "unsupported"
        R.Incomplete(reason) =>
            return "incomplete " + reason
        R.Invalid(reason) =>
            return "invalid " + reason

test "a lexical goal is possible and an unproductive silent cycle saturates" =
    expect nullable(start="c", token="") == "parsed"
    expect nullable(start="d", token="") == "rejected"
    expect nullable(start="c", token="word") == "rejected"
```

## Token boundaries

The head is spelled *ab* and its argument *c*. The token lists
*ab*, *c* and *a*, *bc* concatenate to the same characters, and only the first
consists of words of the lexicon. The search accepts the first and rejects the
second because it
[compares whole tokens](../recognizer/facts.qvr.md#words-and-options) with
the pronunciations of entries and never the characters within them. The fence
below tests the two token lists.

```qvr
define ambiguous_spelling(first : String, second : String) : Bool !{} =
    let rules <- Profiles.standard()
    let h = Item("ab", Sel(ByStatus, Separate, "d", Cat("c", End)))
    let d = Item("c", Cat("d", End))
    let items = D.Cons(h, D.Cons(d, D.Nil))
    let tokens = D.Cons(first, D.Cons(second, D.Nil))
    let parsed <- R.recognize(rules, items, "c", tokens)
    case parsed
        R.Parsed(_) =>
            return true
        _ =>
            return false

test "tokens with identical concatenations are not interchangeable" =
    expect ambiguous_spelling(first="ab", second="c")
    expect not ambiguous_spelling(first="a", second="bc")
```

## A bound on repeated licensees

In the lexicon of this section, two arguments that both have the licensee
${-}k$ are in the store at once. Under `UniqueAtMove`, neither can be
attracted, and the string is rejected. Under `Capacity(2)`, either can move
first, and the search finds whichever choice derives the requested order.
Under `Unrestricted`, which places no bound on the number of movers per
licensee, the search does not attempt the string and reports it as
unsupported, since it lies outside the
[domain of the search](../recognizer.qvr.md#the-domain-of-the-search). The
fence below tests the four cases.

```qvr
define duplicate(limit : Locality, first : String, second : String) : D.Option[String] !{} =
    let rules = {order = Structural, locality = limit, specifiers = Transparent, heads = false, covert = false, rightward = false}
    let stack = Lic(Overt, "k", Lic(Overt, "k", Cat("c", End)))
    let v = Item("v", Sel(ByStatus, Separate, "o", Sel(ByStatus, Separate, "s", stack)))
    let obj = Item("o", Cat("o", Lce("k", End)))
    let subj = Item("s", Cat("s", Lce("k", End)))
    let lexicon = D.Cons(v, D.Cons(obj, D.Cons(subj, D.Nil)))
    let tokens = D.Cons(first, D.Cons(second, D.Cons("v", D.Nil)))
    replay(rules, lexicon, "c", tokens)

test "search considers both choices of a repeated feature only under a larger bound" [fuel=4000000] =
    expect duplicate(limit=UniqueAtMove, first="s", second="o") == D.None
    expect duplicate(limit=Capacity(2), first="s", second="o") == D.Some("sov")
    expect duplicate(limit=Capacity(2), first="o", second="s") == D.Some("osv")
    expect duplicate(limit=Unrestricted, first="s", second="o") == D.Some("unsupported")
```

## More than two movers

The head selects three arguments with three different licensees before it
checks any of them:

$$
v :: {=}x\ {=}y\ {=}z\ {+}p\ {+}q\ {+}r\ s
$$

After the third application of Merge, three chains are in the store at once.
Each Move places a phrase to the left of everything pronounced so far, and so
the surface order of the arguments is the reverse of the order in which their
licensors are checked: *c b a v*. The test expects that order and rejects a
control in which *c* and *b* are interchanged.

```qvr
define three_movers(first : String, second : String) : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let checks = Lic(Overt, "p", Lic(Overt, "q", Lic(Overt, "r", Cat("s", End))))
    let head = Item("v", Sel(ByStatus, Separate, "x", Sel(ByStatus, Separate, "y", Sel(ByStatus, Separate, "z", checks))))
    let x = Item("a", Cat("x", Lce("p", End)))
    let y = Item("b", Cat("y", Lce("q", End)))
    let z = Item("c", Cat("z", Lce("r", End)))
    let lexicon = D.Cons(head, D.Cons(x, D.Cons(y, D.Cons(z, D.Nil))))
    let tokens = D.Cons(first, D.Cons(second, D.Cons("a", D.Cons("v", D.Nil))))
    replay(rules, lexicon, "s", tokens)

test "three distinct chains can be live in the same expression" [fuel=6000000] =
    expect three_movers(first="c", second="b") == D.Some("cbav")
    expect three_movers(first="b", second="c") == D.None
```

## A grammar for copying

The copy language $\{ww : w \in \{1, 2\}^{*}\}$ is not context-free, and
[Stabler (1997, §2.4, Lex 4)](https://doi.org/10.1007/BFb0052152) gives a
minimalist grammar for it that uses head movement. Each verb selects a nominal
of its own class, 1 or 2, and a recursive verb incorporates the head of its
clausal complement before it selects that nominal. The verbs thus accumulate
in one complex head while the nominals accumulate to its right, and the
sequence of verbs precedes a matching sequence of nominals.

A lexicon with an incorporating selector lies outside the
[domain of the search](../recognizer.qvr.md#the-domain-of-the-search) when
head movement is enabled, and so the proofs in the test are written out as
trees and checked with `realize`. Their leaves index the lexicon: entry 0 is
the empty clause, 1 and 2 are silent complementizers, 3 to 6 are verbs, and 7
and 8 are nominals. Pairing a class-1 verb with a class-2 nominal fails at
selection.

The test covers the empty string, the string *1 1*, and one mismatched
pairing. A separate check in `checks/test_mg_formalisms.py` builds every
pairing of a verbal and a nominal sequence of the same length up to two and
expects exactly the matching pairs to converge. Neither check covers longer
strings.

```qvr
export define realize_copy(proof : Tree) : D.Option[String] !{} =
    let rules = {order = Structural, locality = UniqueAtMove, specifiers = Transparent, heads = true, covert = false, rightward = false}
    let c = Cat("c", End)
    let empty = Item("", c)
    let c1 = Item("", Sel(ByStatus, Suffix, "v1", c))
    let c2 = Item("", Sel(ByStatus, Suffix, "v2", c))
    let v1 = Sel(ByStatus, Separate, "d1", Cat("v1", End))
    let v2 = Sel(ByStatus, Separate, "d2", Cat("v2", End))
    let r1 = Item("1", Sel(ByStatus, Suffix, "c", v1))
    let r2 = Item("2", Sel(ByStatus, Suffix, "c", v2))
    let d1 = Item("1", Cat("d1", End))
    let d2 = Item("2", Cat("d2", End))
    let nominals = D.Cons(d1, D.Cons(d2, D.Nil))
    let verbs = D.Cons(Item("1", v1), D.Cons(Item("2", v2), D.Cons(r1, D.Cons(r2, nominals))))
    let lexicon = D.Cons(empty, D.Cons(c1, D.Cons(c2, verbs)))
    realize(rules, lexicon, "c", proof)

test "the nominal must match the verbal class" =
    expect realize_copy(proof=Leaf(0)) == D.Some("")
    expect realize_copy(proof=Join(Pending, Leaf(1), Join(Pending, Leaf(3), Leaf(7)))) == D.Some("11")
    expect realize_copy(proof=Join(Pending, Leaf(1), Join(Pending, Leaf(3), Leaf(8)))) == D.None
```

## Movement through an intermediate position

The nondeleting licensor ${+}\mathit{wh}?$ of
[Torr & Stabler (2016, footnote 33)](https://aclanthology.org/W16-3301/)
attracts a wh phrase without checking its licensee and deletes itself when
there is no wh phrase to attract. The first pair of expectations in the fence
below distinguishes it from an ordinary licensor, which requires a match. The
second pair checks that reaching the intermediate position does not resolve
the wh dependency: the phrase still has its licensee, and without a final
licensor the derivation does not converge. The last expectation combines the
intermediate position with a
[temporary case value](../operations.qvr.md#case-valuation).

```qvr
define through_cycle(tail : Tail, requirements : Stack, first : String, last : String) : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let v = Item("v", Sel(ByStatus, Separate, "d", requirements))
    let d = Item("d", Cat("d", tail))
    let items = D.Cons(v, D.Cons(d, D.Nil))
    let tokens = D.Cons(first, D.Cons(last, D.Nil))
    replay(rules, items, "c", tokens)

test "a cyclic licensor can lack a target, but cannot finish a chain" =
    expect through_cycle(tail=End, requirements=Cycle("wh", Cat("c", End)), first="v", last="d") == D.Some("vd")
    expect through_cycle(tail=End, requirements=Lic(Overt, "wh", Cat("c", End)), first="v", last="d") == D.None
    expect through_cycle(tail=Lce("wh", End), requirements=Cycle("wh", Cat("c", End)), first="d", last="v") == D.None
    expect through_cycle(tail=Lce("wh", End), requirements=Cycle("wh", Lic(Overt, "wh", Cat("c", End))), first="d", last="v") == D.Some("dv")
    expect through_cycle(tail=Lce("case", Lce("wh", End)), requirements=Temporary("case", "nom", Cycle("wh", Lic(Overt, "wh", Cat("c", End)))), first="d", last="v") == D.Some("dv")
```

To inspect a returned proof, project it with
[`project`](../derivations.qvr.md#inspecting-a-proof); to locate its leaves in
the input and measure the memory that building it requires, see the
[topicalization example](memory.qvr.md).

## Feature names behind a record of checking

The recognizer codes each feature name as a numeral, and two names that
receive the same numeral are the same item to the rules. A name that occurs
only after a `Checked` or `Dotted` record must thus still be
[listed](../recognizer/facts.qvr.md#feature-names). The lexicon of the first
test puts the licensees `p` and `q` behind one record of each kind. The test
checks that both are listed, and that the list has six names: the start
category, the two categories, the recorded name `k`, and the two licensees.
The second test parses with such a lexicon: *a* bears `p` behind a `Checked`
record and *b* bears `q` behind a `Dotted` one, and the head *h* attracts `p`,
so *a h* is accepted and *b h* is not.

```qvr
define recorded(name : String) : Bool !{} =
    let lexicon = D.Cons(Item("a", Cat("x", Checked("k", D.None, Lce("p", End)))), D.Cons(Item("b", Cat("y", Dotted("k", "nom", Lce("q", End)))), D.Nil))
    let names <- F.names_of(lexicon, "c")
    D.member[String](D.eq_string, name, names)

define recorded_count() : Int !{} =
    let lexicon = D.Cons(Item("a", Cat("x", Checked("k", D.None, Lce("p", End)))), D.Cons(Item("b", Cat("y", Dotted("k", "nom", Lce("q", End)))), D.Nil))
    let names <- F.names_of(lexicon, "c")
    D.length[String](names)

test "names that follow a Checked or Dotted record receive their own codes" =
    expect recorded(name="p")
    expect recorded(name="q")
    expect recorded_count() == 6

define behind_record(word : String) : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let h = Item("h", Sel(ByStatus, Separate, "x", Lic(Overt, "p", Cat("c", End))))
    let a = Item("a", Cat("x", Checked("k", D.None, Lce("p", End))))
    let b = Item("b", Cat("x", Dotted("k", "nom", Lce("q", End))))
    let lexicon = D.Cons(h, D.Cons(a, D.Cons(b, D.Nil)))
    replay(rules, lexicon, "c", D.Cons(word, D.Cons("h", D.Nil)))

test "a licensee behind a record of checking keeps its own name in the search" =
    expect behind_record(word="a") == D.Some("ah")
    expect behind_record(word="b") == D.None
```

## Case and agreement

A lexicon whose features bear [marks](../selection.qvr.md) is searched with the
rules of the chart's [subcategory signatures](../chart/subcategories.qvr.md).
The lexicon below is the one that the
[subcategory example](subcategories.qvr.md) states as a chart grammar, Torr's
*he helps him*, written with the constructors of `mg.chains`. The recognizer
should accept and reject the strings that the chart counts once and not at all,
and the test checks the four strings of that page. A covert option with this
lexicon lies outside the search, as does a lexicon with a hypothesis.

```qvr
define pronoun(text : String, marks : P.Marks) : D.List[Entry] !{} =
    return D.Cons(Item(text, Cat("d", Specified(marks, Lce("case", End)))), D.Cons(Item(text, Annotated(marks, Cat("d", End))), D.Nil))

define agreement_lexicon() : D.List[Entry] !{} =
    let x = P.Mark(P.Variable("x"), P.Bare)
    let he <- pronoun("he", P.Mark(P.Property("nom"), P.Mark(P.Property("sg3"), P.Bare)))
    let him <- pronoun("him", P.Mark(P.Property("acc"), P.Mark(P.Property("sg3"), P.Bare)))
    let they <- pronoun("they", P.Mark(P.Property("nom"), P.Mark(P.Property("pl3"), P.Bare)))
    let helps = Item("helps", Annotated(P.Mark(P.Require(P.Present("acc")), P.Bare), Sel(ByStatus, Separate, "d", Annotated(P.Mark(P.Require(P.Present("sg3")), P.Mark(P.Property("pres"), P.Bare)), Cat("v", End)))))
    let help = Item("help", Annotated(P.Mark(P.Require(P.Present("acc")), P.Bare), Sel(ByStatus, Separate, "d", Annotated(P.Mark(P.Require(P.Absent("sg3")), P.Mark(P.Property("pres"), P.Bare)), Cat("v", End)))))
    let trans = Item("trans", Annotated(x, Sel(ByStatus, Separate, "v", Sel(ByStatus, Separate, "d", Annotated(x, Cat("lv", End))))))
    let pres = Item("pres", Annotated(P.Mark(P.Require(P.Present("pres")), x), Sel(ByStatus, Separate, "lv", Annotated(P.Mark(P.Require(P.Present("nom")), x), Lic(Overt, "case", Annotated(P.Mark(P.Property("fin"), x), Cat("t", End)))))))
    let decl = Item("decl", Annotated(x, Sel(ByStatus, Separate, "t", Annotated(P.Mark(P.Property("decl"), x), Cat("s", End)))))
    let heads = D.Cons(helps, D.Cons(help, D.Cons(trans, D.Cons(pres, D.Cons(decl, D.Nil)))))
    let objects <- D.append[Entry](him, they)
    let pronouns <- D.append[Entry](he, objects)
    D.append[Entry](pronouns, heads)

define agreement(subject : String, verb : String, object : String, covert : Bool) : D.Option[String] !{} =
    let rules = {order = Structural, locality = Capacity(1), specifiers = Transparent, heads = false, covert = covert, rightward = false}
    let lexicon <- agreement_lexicon()
    let tokens = D.Cons("decl", D.Cons(subject, D.Cons("pres", D.Cons("trans", D.Cons(verb, D.Cons(object, D.Nil))))))
    replay(rules, lexicon, "s", tokens)

define assumed() : D.Option[String] !{} =
    let rules <- Profiles.standard()
    let gap = Item("", Cat("d", Hypothesis("d", Lce("wh", End), Lce("wh", End))))
    let v = Item("v", Sel(ByStatus, Separate, "d", Cat("c", End)))
    let tokens = D.Cons("v", D.Nil)
    replay(rules, D.Cons(gap, D.Cons(v, D.Nil)), "c", tokens)

test "the search checks case at selection and agreement at tense as the chart does" [fuel=60000000] =
    expect agreement(subject="he", verb="helps", object="him", covert=false) == D.Some("declheprestranshelpshim")
    expect agreement(subject="him", verb="helps", object="he", covert=false) == D.None
    expect agreement(subject="they", verb="helps", object="him", covert=false) == D.None
    expect agreement(subject="they", verb="help", object="him", covert=false) == D.Some("decltheyprestranshelphim")

test "covert movement with marks and a lexical hypothesis lie outside the search" =
    expect agreement(subject="he", verb="helps", object="him", covert=true) == D.Some("unsupported")
    expect assumed() == D.Some("unsupported")
```

## References

- Harkema, H. (2000). A recognizer for minimalist grammars. *Proceedings of the Sixth International Workshop on Parsing Technologies*, 111–122. [aclanthology.org/2000.iwpt-1.13](https://aclanthology.org/2000.iwpt-1.13/)
- Stabler, E. (1997). Derivational minimalism. In C. Retoré (Ed.), *Logical aspects of computational linguistics* (Lecture Notes in Computer Science, Vol. 1328, pp. 68–95). Springer. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

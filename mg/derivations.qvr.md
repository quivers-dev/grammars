# Checking a derivation

A pronunciation need not uniquely identify a lexical entry. For instance, two
silent entries may bear different sequences of features. A leaf thus identifies
an entry by its zero-based index in the finite lexicon. At a `Join`, the
selector precedes the selected expression independently of their eventual order
in the string, while an `Attract` identifies the matching chain that moves.

```qvr
import mg.chains as M
import std.data as D
open M

export family Entry : Type
    constructor Item : String * Stack -> Entry

#! Leaves index the lexicon, and internal nodes record whatever the rule
#! requires beyond the information recoverable from its daughters. Tree.fold
#! allows independent interpretations of a single proof.
export family Tree : Type deriving (Eq, Fold)
    constructor Leaf : Int -> Tree
    constructor Join : Pronunciation * Tree * Tree -> Tree
    constructor Attract : Int * Pronunciation * Tree -> Tree
```

## One grammar for the entire tree

Each node applies [the chain operations](chains.qvr.md) to the results of
interpreting its daughters under the same grammar. This prevents a derivation
from switching, for instance, from structural to directional selection partway
through. To inspect an expression that still has features to check, use
`derive`. The corresponding call to `realize` succeeds only once every feature
except the designated category has been checked. Other interpretations of the
same tree can be defined with `Tree.fold`.

```qvr
export define derive(rules : Rules, lexicon : D.List[Entry], proof : Tree) : D.Option[Expression] !{} =
    case proof
        Leaf(index) =>
            let found <- D.nth[Entry](lexicon, index)
            case found
                D.Some(Item(text, features)) =>
                    lexical(text, features)
                _ =>
                    return D.None
        Join(spell, selector, selected) =>
            let head <- derive(rules, lexicon, selector)
            let arg <- derive(rules, lexicon, selected)
            merge(rules, spell, head, arg)
        Attract(which, spell, subtree) =>
            let phrase <- derive(rules, lexicon, subtree)
            move_at(rules, phrase, which, spell)

export define realize(rules : Rules, lexicon : D.List[Entry], start : String, proof : Tree) : D.Option[String] !{} =
    let result <- derive(rules, lexicon, proof)
    complete(start, result)
```

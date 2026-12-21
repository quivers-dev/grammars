---
title: "Predicate-argument dependencies"
description: "Reads word-to-word dependencies off the normalized skeleton of a CCG proof."
---

A derivation determines which word fills which argument position of which other word. In a grammar restricted to application, this relation can be read directly off the tree, since each functor combines with the constituent that fills its outermost argument position. Composition and type raising break this correspondence. In *Jo likes and Mo hates beans*, for instance, *beans* never combines with either verb, though it fills the object position of both. The [proof inspector](inspection.qvr.md#inspecting-a-proof) reports the sign derived at each step of such a derivation, but it leaves the relation between the words implicit in the interpretation.

This module makes that relation explicit. It follows the practice of reading word-word dependencies off the predicate-argument structure that a CCG derivation builds ([Clark, Hockenmaier, & Steedman, 2002](https://doi.org/10.3115/1073083.1073138); [Hockenmaier & Steedman, 2007](https://doi.org/10.1162/coli.2007.33.3.355)), in three steps: (i) interpret a proof with a distinct variable standing for the meaning of each word; (ii) normalize the resulting term; and (iii) list every triple of a functor, one of its argument positions, and the word heading the argument that fills it.

The interpretation itself can come from either of two places. A [skeleton interpretation](skeletons.qvr.md#skeletons) assigns it to every proof that a chart finds, and the [proof analysis](analysis.qvr.md) assigns it to one proof that is supplied with its lexical assignment. This module defines the pointwise interpretation of a coordinator, which both of them use, and step (iii), which is common to both.

## The skeleton of a derivation

Let $w_0 \ldots w_{n-1}$ be the lexical signs that a proof $\delta$ consumes. Under the [Curry-Howard reading](https://en.wikipedia.org/wiki/Curry%E2%80%93Howard_correspondence) of the combinatory rules, the interpretation that the [proof checker](proof.qvr.md) assigns to $\delta$ is a lambda term built from the lexical meanings by the [terms for the rules](semantics.qvr.md#the-combinators-as-lambda-terms). We refer to the term $\sigma(\delta)$ obtained by substituting the free variable $x_i$ for the meaning of $w_i$ as the *skeleton* of $\delta$. Since the checker consults only the categories when it decides whether a rule applies, $\delta$ is accepted with the variables exactly when it is accepted with the original meanings.

The skeleton abstracts from what the words mean and retains how the derivation relates them. Its [β-normal form](https://en.wikipedia.org/wiki/Beta_normal_form) has the shape

$$\lambda y_1 \ldots y_m.\ h\ t_0 \cdots t_{k-1},$$

where the head $h$ is either one of the $x_i$, one of the bound variables $y_j$, or a constant, and each $t_j$ has the same shape in turn.

A dependency is a triple $\langle i, k, d \rangle$, which states that the word at position $d$ heads the argument filling position $k$ of the word at position $i$. Word positions count from zero in the assignment, as they do in the inspector's tree. Argument positions count from zero beginning with the outermost slash of the functor's category, which corresponds to the first argument that the functor's meaning receives. The fence below declares the type. Its derived order compares the functor, then the argument position, then the dependent.

```qvr
import std.data as D
import std.syntax.lambda as L

#! Depends(i, k, d) states that the word at position d heads the argument
#! filling position k of the word at position i. Both kinds of position
#! count from zero, and position zero of a functor corresponds to its
#! outermost slash.
export family Dependency : Type deriving (Eq, Ord, Show)
    constructor Depends : Int * Int * Int -> Dependency
```

## Coordination

A proof interprets a coordination of two constituents with meanings $f$ and $g$ as the coordinator applied to $f$ and then to $g$. If the coordinator were a bare variable $x_c$, the skeleton of *Jo likes and Mo hates beans* would apply $x_c\ f\ g$ to $x_{\textit{beans}}$, and the object would be recorded as a third argument of *and* without being related to either verb.

The coordinator thus receives the pointwise interpretation of [Partee and Rooth (1983)](https://doi.org/10.1515/9783110852820.361). For conjuncts whose category takes $n$ arguments, the coordinator at position $c$ contributes

$$\Phi_n(x_c) = \lambda f  g  z_1 \ldots z_n.\ x_c\ (f\ z_1 \cdots z_n)\ (g\ z_1 \cdots z_n),$$

so that each argument of the coordinate structure is passed to both conjuncts. At $n = 0$ this is $x_c$ itself up to [η-conversion](https://en.wikipedia.org/wiki/Lambda_calculus#%CE%B7-reduction). The number $n$ is the [arity](rules.qvr.md#targets-and-arities) of the category that the two conjuncts share. The [proof analysis](analysis.qvr.md#analyzing-a-proof) reads it from the inspector's tree, and a [skeleton interpretation](skeletons.qvr.md#skeletons) reads it from the semantic type of the conjuncts.

The example below checks $\Phi_1$ and $\Phi_0$ of a coordinator at position zero, written with de Bruijn indices, and the rejection of a negative arity. In $\Phi_1$ the coordinator has index three beneath the three binders, and in $\Phi_0$ it has index two beneath the two binders that stand for the conjuncts. The last line checks that `conjunction` builds the same $\Phi_1$ from a list with one element.

```qvr example
let c = L.Lambda.Term.var(0)
let f = L.Lambda.Term.var(2)
let g = L.Lambda.Term.var(1)
let z = L.Lambda.Term.var(0)
expect pointwise(1, c) == D.Some(L.Lam(L.Lam(L.Lam(L.App(L.App(L.Lambda.Term.var(3), L.App(f, z)), L.App(g, z))))))
expect pointwise(0, c) == D.Some(L.Lam(L.Lam(L.App(L.App(L.Lambda.Term.var(2), L.Lambda.Term.var(1)), L.Lambda.Term.var(0)))))
expect pointwise(-1, c) == D.None
expect pointwise(-3, c) == D.None
expect conjunction[Int](D.range(0, 1), c) == L.Lam(L.Lam(L.Lam(L.App(L.App(L.Lambda.Term.var(3), L.App(f, z)), L.App(g, z)))))
```

`conjunction(arguments, c)` builds $\Phi_n(c)$ for $n$ the length of the list `arguments`, which has one element for each argument that the conjuncts take, and it shifts the free variables of `c` past the $n + 2$ binders it introduces. Since $n$ is the length of a list, it cannot be negative. `pointwise` takes the arity as an integer: it returns `None` for a negative `n` and otherwise the term that `conjunction` builds for a list of that length.

```qvr
#! The term applied to the bound variables with indices n - 1 down to zero,
#! outermost first.
define saturate(n : Int, term : L.Lambda.Term) : L.Lambda.Term !{} =
    let indices <- D.range(0, n)
    let outermost <- D.reverse[Int](indices)
    D.fold_left[Int, L.Lambda.Term](apply_to, term, outermost)
where
    define apply_to(t : L.Lambda.Term, i : Int) : L.Lambda.Term !{} =
        return L.App(t, L.Lambda.Term.var(i))

#! The term beneath k binders.
define abstract(k : Int, term : L.Lambda.Term) : L.Lambda.Term !{} =
    let binders <- D.range(0, k)
    D.fold_left[Int, L.Lambda.Term](bind, term, binders)
where
    define bind(t : L.Lambda.Term, i : Int) : L.Lambda.Term !{} =
        return L.Lam(t)

#! Build Φ_n(c) for n the length of the list of arguments that the conjuncts
#! take. Shifting c keeps its free variables free beneath the n + 2 binders.
export define conjunction[A : Type](arguments : D.List[A], c : L.Lambda.Term) : L.Lambda.Term !{} =
    let n <- D.length[A](arguments)
    let operator <- L.Lambda.Term.shift(c, 0, n + 2)
    let left <- saturate(n, L.Lambda.Term.var(n + 1))
    let right <- saturate(n, L.Lambda.Term.var(n))
    abstract(n + 2, L.App(L.App(operator, left), right))

#! Interpret a coordinator c pointwise over conjuncts that take n arguments,
#! giving λf g z1 … zn. c (f z1 … zn) (g z1 … zn). A negative n yields None.
export define pointwise(n : Int, c : L.Lambda.Term) : D.Option[L.Lambda.Term] !{} =
    if n < 0 then
        return D.None
    else
        let slots <- D.range(0, n)
        let term <- conjunction[Int](slots, c)
        return D.Some(term)
```

## Reading the dependencies off a normal form

Consider a subterm $h\ t_0 \cdots t_{k-1}$ of the normal skeleton that is not itself the function part of a larger application. If $h$ is the variable $x_i$, the word at position $i$ has received $k$ arguments, and each $t_j$ contributes the dependencies $\langle i, j, d \rangle$ for $d$ among the *lexical heads* of $t_j$. The lexical heads of a term are defined by recursion on its shape:

$$\mathrm{hd}(\lambda y.\ t) = \mathrm{hd}(t), \qquad \mathrm{hd}(x_i\ t_0 \cdots t_{k-1}) = \lbrace i \rbrace, \qquad \mathrm{hd}(y\ t_0 \cdots t_{k-1}) = \emptyset,$$

$$\mathrm{hd}(c\ t_0 \cdots t_{k-1}) = \mathrm{hd}(t_0) \cup \cdots \cup \mathrm{hd}(t_{k-1}),$$

where $y$ is a bound variable and $c$ is a constant. By the first clause, an argument that still lacks arguments of its own is headed by the same word as its body. By the third, an argument headed by a bound variable has no lexical head, because the position it would fill is still open in the derived category or it has been passed to a functor that does not relate it to a word.

The last clause concerns the constants that a [type change](proof.qvr.md#consuming-the-lexical-assignment) introduces. Since such a constant is not a word, it is transparent, and the term it applies to keeps its heads. The pairs, projections, and monadic operators of the [lambda calculus](https://quivers.dev/reference/qvr/object-languages/) that a type change may also introduce are transparent in the same way.

The set of dependencies of the skeleton collects the contributions of all such subterms, including those inside the arguments $t_j$ and beneath binders. A word that fills two positions, as the shared argument of [substitution](semantics.qvr.md#sharing-and-embedding) does, thus contributes one dependency for each. And an argument that β-reduction copies contributes its internal dependencies once, because the result is a set.

In the example below, the term `open` is $\lambda z.\ x_0\ z\ x_1$, that is, the skeleton of *Jo likes* with *likes* at position zero and *Jo* at position one. Beneath the binder, the indices of both free variables are one greater than the positions they stand for. Only the subject position, which is position one of *likes*, is filled. Applying the term to $x_2$ fills the object position as well.

```qvr example
let likes = L.Lambda.Term.var(1)
let jo = L.Lambda.Term.var(2)
let open = L.Lam(L.App(L.App(likes, L.Lambda.Term.var(0)), jo))
expect dependencies(open) == D.Cons(Depends(0, 1, 1), D.Nil)
expect dependencies(L.App(open, L.Lambda.Term.var(2))) == D.Cons(Depends(0, 0, 2), D.Cons(Depends(0, 1, 1), D.Nil))
```

`dependencies` normalizes its argument, so it accepts a skeleton that is not yet in normal form. It returns the triples in increasing order without repetition. Every free variable is read as a word, whatever its index, so the caller is responsible for supplying a term whose free variable $i$ stands for the word at position $i$. The operations before it in the fence below are private: `heads` computes $\mathrm{hd}$, and `collect` gathers the contributions of every subterm at its binding depth.

```qvr
# Peel the arguments off an application, recording the binding depth at
# which each occurs.
define unwind(t : L.Lambda.Term, arguments : D.List[L.Lambda.Term * Int], depth : Int) : L.Lambda.Term * D.List[L.Lambda.Term * Int] !{} =
    case t motive => L.Lambda.Term * D.List[L.Lambda.Term * Int]
        L.App(f, a) =>
            unwind(f, D.Cons((a, depth), arguments), depth)
        _ =>
            return (t, arguments)

# The immediate subterms of a head that is neither a variable nor a constant,
# each with the depth at which it occurs.
define parts(h : L.Lambda.Term, depth : Int) : D.List[L.Lambda.Term * Int] !{} =
    case h motive => D.List[L.Lambda.Term * Int]
        L.Lam(body) =>
            return D.Cons((body, depth + 1), D.Nil)
        L.Pair(a, b) =>
            return D.Cons((a, depth), D.Cons((b, depth), D.Nil))
        L.Fst(a) =>
            return D.Cons((a, depth), D.Nil)
        L.Snd(a) =>
            return D.Cons((a, depth), D.Nil)
        L.Return(a) =>
            return D.Cons((a, depth), D.Nil)
        L.Bind(m, body) =>
            return D.Cons((m, depth), D.Cons((body, depth + 1), D.Nil))
        _ =>
            return D.Nil

# A variable whose index reaches past the enclosing binders is free, and its
# index less the depth is a word position.
define word_of(h : L.Lambda.Term, depth : Int) : D.Option[Int] !{} =
    case h motive => D.Option[Int]
        L.Lambda.Term.var(i) =>
            if i >= depth then
                return D.Some(i - depth)
            else
                return D.None
        _ =>
            return D.None

define variable(h : L.Lambda.Term) : Bool !{} =
    case h motive => Bool
        L.Lambda.Term.var(_) =>
            return true
        _ =>
            return false

define heads(t : L.Lambda.Term, depth : Int) : D.List[Int] !{} =
    let spine <- unwind(t, D.Nil, depth)
    let atomic <- variable(spine[0])
    if atomic then
        let word <- word_of(spine[0], depth)
        D.option_to_list[Int](word)
    else
        let inner <- parts(spine[0], depth)
        let operands <- D.append[L.Lambda.Term * Int](inner, spine[1])
        heads_among(operands)

define heads_among(operands : D.List[L.Lambda.Term * Int]) : D.List[Int] !{} =
    case operands
        D.Nil =>
            return D.Nil
        D.Cons(operand, rest) =>
            let first <- heads(operand[0], operand[1])
            let others <- heads_among(rest)
            D.append[Int](first, others)

define fill(head : Int, slot : Int, fillers : D.List[Int], tail : D.List[Dependency]) : D.List[Dependency] !{} =
    case fillers
        D.Nil =>
            return tail
        D.Cons(d, rest) =>
            let others <- fill(head, slot, rest, tail)
            return D.Cons(Depends(head, slot, d), others)

define slots(head : Int, slot : Int, arguments : D.List[L.Lambda.Term * Int]) : D.List[Dependency] !{} =
    case arguments
        D.Nil =>
            return D.Nil
        D.Cons(argument, rest) =>
            let fillers <- heads(argument[0], argument[1])
            let others <- slots(head, slot + 1, rest)
            fill(head, slot, fillers, others)

define collect(t : L.Lambda.Term, depth : Int) : D.List[Dependency] !{} =
    let spine <- unwind(t, D.Nil, depth)
    let word <- word_of(spine[0], depth)
    let inner <- parts(spine[0], depth)
    let operands <- D.append[L.Lambda.Term * Int](inner, spine[1])
    let nested <- collect_among(operands)
    case word
        D.Some(h) =>
            let own <- slots(h, 0, spine[1])
            D.append[Dependency](own, nested)
        D.None =>
            return nested

define collect_among(operands : D.List[L.Lambda.Term * Int]) : D.List[Dependency] !{} =
    case operands
        D.Nil =>
            return D.Nil
        D.Cons(operand, rest) =>
            let first <- collect(operand[0], operand[1])
            let others <- collect_among(rest)
            D.append[Dependency](first, others)

define distinct(sorted : D.List[Dependency]) : D.List[Dependency] !{} =
    case sorted
        D.Cons(a, D.Cons(b, rest)) =>
            let same <- Dependency.eq(a, b)
            let tail <- distinct(D.Cons(b, rest))
            if same then
                return tail
            else
                return D.Cons(a, tail)
        _ =>
            return sorted

#! Normalize a term whose free variable i stands for the word at position i
#! and list its dependencies in increasing order of functor, argument
#! position, and dependent, without repetition.
export define dependencies(skeleton : L.Lambda.Term) : D.List[Dependency] !{} =
    let normal <- L.Lambda.Term.normalize(skeleton)
    let found <- collect(normal, 0)
    let sorted <- D.sort[Dependency](Dependency.ord, found)
    distinct(sorted)
```

The two examples above are the only checks in this module, and they cover only the terms shown. The [dependency examples](examples/dependencies.qvr.md) compare the relation with expected triples for the proofs they supply, and the [reading examples](examples/readings.qvr.md#dependencies-of-every-proof) do so for every proof that a chart finds for a sentence.

## What the dependencies do not record

A potential worry about this definition is that it identifies the head of an argument with the functor of its outermost application, so that a modified noun is headed by its modifier and a clause containing an adverb by the adverb. A head-driven convention would instead pass the head of a modifier's argument through the modifier, as the lexical annotations of [CCGbank](https://doi.org/10.1162/coli.2007.33.3.355) do. But such a convention requires information about each lexical entry that its category does not contain, while the functor convention needs only the derivation. The dependent in a triple should thus be read as the functor of the argument, which need not be its head in the sense of [X-bar theory](https://en.wikipedia.org/wiki/X-bar_theory).

There are two further limits to note. First, the skeleton reflects the categories as the lexicon assigns them. A quantifier with the lexical category $S/(S\backslash NP)$ takes the verb phrase as its argument, and so the dependency runs from the quantifier to the verb, while a noun phrase that the grammar raises to the same category is recorded as an argument of the verb.

Second, a dependency that a word mediates through its own meaning is not recovered. A relative pronoun of category $(N\backslash N)/(S/NP)$ applies to a clause whose object position is bound by an abstraction, and nothing in the derivation identifies that position with the noun the relative clause modifies. Recovering such a dependency would require a skeleton that expands selected lexical meanings and replaces only the others with variables, which this module does not provide.

## References

- Clark, S., Hockenmaier, J., & Steedman, M. (2002). Building deep dependency structures with a wide-coverage CCG parser. *Proceedings of the 40th Annual Meeting of the Association for Computational Linguistics*, 327–334. [doi:10.3115/1073083.1073138](https://doi.org/10.3115/1073083.1073138)
- Hockenmaier, J., & Steedman, M. (2007). CCGbank: A corpus of CCG derivations and dependency structures extracted from the Penn Treebank. *Computational Linguistics*, 33(3), 355–396. [doi:10.1162/coli.2007.33.3.355](https://doi.org/10.1162/coli.2007.33.3.355)
- Partee, B., & Rooth, M. (1983). Generalized conjunction and type ambiguity. In R. Bäuerle, C. Schwarze, & A. von Stechow (Eds.), *Meaning, use, and interpretation of language* (pp. 361–383). De Gruyter. [doi:10.1515/9783110852820.361](https://doi.org/10.1515/9783110852820.361)


---
title: "Composing over a variable number of slashes"
description: "Decomposes composition into unary and binary chart steps, so that a grammar can compose at any degree, modal or plain."
---

A grammar may need to compose at a degree that it does not fix in advance. In a composition of degree $n$, each of the $n$ transferred slashes can point in either direction ([Eisner, 1996, §2, (4)](https://doi.org/10.3115/981863.981874)). A chart rule with a fixed number of premises and a fixed pattern for each can state only one degree and one assignment of directions at a time, so the [finite schemata](../ccg.qvr.md#mixed-directions) instantiate the $2^n$ combinations for each $n$ up to three in advance. A grammar whose analyses need a higher degree, as analyses of cross-serial dependencies with several verbs may, would have to add a schema for each degree it uses.

The signatures in this module determine the degree as the chart combines two constituents. They decompose a composition into unary steps that remove the arguments of the secondary functor one at a time, a single binary step that matches what remains against the category the primary seeks, and unary steps that restore the arguments around the primary's result. The same decomposition gives the [modal](modal.qvr.md) rule at any degree and an iterated form of the D combinator. The final section relates the degree bound that these rules lift to what is known about the generative capacity and parsing complexity of CCG.

The module defines seven signatures and no tests. The [deeper examples](examples/deeper.qvr.md) check each recursive signature on a few strings at a degree beyond the finite schemata, and a [host check](../../checks/test_ccg_formalisms.py) compares the plain charts with direct substitution on all sixteen assignments of directions at degree four.

## Separating intermediate items from constituents

As the chart removes arguments from a category, it puts each argument and its slash on a stack $\alpha$, with the innermost removed slash on top. Restoring an argument removes one entry from that stack. The restoration uses two rules over items of the form `Rebuild(I, J, X, α)`:

$$\frac{\mathrm{Rebuild}(i, j, X, |_e W :: \alpha)}{\mathrm{Rebuild}(i, j, X|_e W, \alpha)}\ \text{pop} \qquad\qquad \frac{\mathrm{Rebuild}(i, j, X, \langle\rangle)}{[i, j, X]}\ \text{finish}$$

Since the result becomes a `span` only once the stack is empty, a coordinator or a grammar-specific rule over `span` cannot take a partially reconstructed category as a constituent.

A signature writes the stack as a nested term. `Stop` is the empty stack, and `e(A, W)` is the stack `A` with the argument `W` and a slash of direction `e` on top. `Stack` declares the item `Rebuild`, the two stack ends `Stop` and `Emit`, and the rule `finish`. `PlainStack` adds `pop` for the plain slashes together with the application rules of `categorial`, and `MarkedStack` adds the corresponding rule for the slashes of the four-mode calculus together with `ModalApplication`, restoring each slash with the mode `P` it had on the stack.

```qvr
import categorial as C
import ccg.modal as M

export deduction signature Stack
    extends C.Categorial
    atoms Rebuild, Stop, Emit
    rule finish : Rebuild(I, J, X, Stop) |- span(I, J, X)

export deduction signature PlainStack
    extends Stack, C.Application
    rule pop[e : C.Dir] : Rebuild(I, J, X, e(A, W)) |- Rebuild(I, J, e(X, W), A)
    rules pop[e in {Fwd, Bwd}]

export deduction signature MarkedStack
    extends Stack, M.ModalApplication
    rule pop_marked[e : M.ModalDir] : Rebuild(I, J, X, e(P, A, W)) |- Rebuild(I, J, e(P, X, W), A)
    rules pop_marked[e in {ModeFwd, ModeBwd}]
```

## B in either direction

`RecursiveComposition` removes arguments from the secondary functor, beginning with the outermost slash, until the remaining category matches the one the primary functor seeks:

$$\frac{[i, j, Y|_e W]}{\mathrm{Scan}(i, j, Y, \langle |_e W \rangle)}\ \text{start} \qquad\qquad \frac{\mathrm{Scan}(i, j, Y|_e W, \alpha)}{\mathrm{Scan}(i, j, Y, |_e W :: \alpha)}\ \text{peel}$$

$$\frac{[i, k, X/Y] \qquad \mathrm{Scan}(k, j, Y, \alpha)}{\mathrm{Rebuild}(i, j, X, \alpha)}\ \text{forward} \qquad\qquad \frac{\mathrm{Scan}(i, k, Y, \alpha) \qquad [k, j, X\backslash Y]}{\mathrm{Rebuild}(i, j, X, \alpha)}\ \text{backward}$$

The rules of `PlainStack` then restore the arguments around the result of the primary, which preserves each argument's position and the direction of its slash. A composition of degree $n$ thus takes $2n + 2$ inferences: one `start`, $n - 1$ applications of `peel`, the binary step, $n$ applications of `pop`, and `finish`.

Since `start` removes at least one argument, a match at degree zero can arise only by application, which the chart inherits from `PlainStack`. And since the categories are ground, the category that the primary seeks matches the secondary at no more than one depth. Each composition should thus have a single derivation in the chart, which the [counting grammars](examples/deeper.qvr.md) check at degrees one and four.

A potential worry is that a chart with unary rules over growing stacks need not terminate. While the termination check does treat these rules as potential cycles, each application consumes either a slash of the secondary functor or a stack entry, and only the binary step extends a span. The intermediate items over a span are thus bounded by the arity of the categories over it, and the counting grammars can set `tolerance=0.0`. This argument does not extend to a grammar whose other rules derive categories of unbounded arity.

```qvr
export deduction signature RecursiveComposition
    extends PlainStack
    atoms Scan
    rule start[e : C.Dir] : span(I, J, e(Y, W)) |- Scan(I, J, Y, e(Stop, W))
    rule peel[e : C.Dir] : Scan(I, J, e(Y, W), A) |- Scan(I, J, Y, e(A, W))
    rule forward : span(I, K, Fwd(X, Y)), Scan(K, J, Y, A) |- Rebuild(I, J, X, A)
    rule backward : Scan(I, K, Y, A), span(K, J, Bwd(X, Y)) |- Rebuild(I, J, X, A)
    rules start[e in {Fwd, Bwd}], peel[e in {Fwd, Bwd}]
```

## Modal B

The last slash removed from the secondary category is the innermost of those transferred to the result. In the [four-mode calculus](modal.qvr.md#generalized-composition), the primary slash and this innermost slash determine which rule applies, so the binary step of `RecursiveModalComposition` inspects the top of the stack. For a forward primary, the step is

$$\frac{[i, k, X/_{p} Y] \qquad \mathrm{Scan}(k, j, Y, |^{q}_e Z :: \alpha)}{\mathrm{Rebuild}(i, j, X|^{r}_e Z, \alpha)}$$

where $r$ is `Harmonic` if $e$ is forward and $p$ and $q$ are each `Harmonic` or `Free`, and $r$ is `Crossed` if $e$ is backward and $p$ and $q$ are each `Crossed` or `Free`. The step has no instance for any other combination. The backward step is the mirror image, with a backward $e$ as the harmonic case.

The binary step restores the top of the stack itself, with the mode $r$, and `pop_marked` restores the slashes beneath it with their modes unchanged. A `Star` on an outer slash, for instance, survives composition, because that slash is transferred without entering into the mode check ([Kuhlmann, Koller, & Satta, 2010, §4.1, Figure 4](https://aclanthology.org/P10-1055/)).

```qvr
export deduction signature RecursiveModalComposition
    extends MarkedStack
    atoms MarkedScan
    rule start_marked[e : M.ModalDir] : span(I, J, e(P, Y, W)) |- MarkedScan(I, J, Y, e(P, Stop, W))
    rule peel_marked[e : M.ModalDir] : MarkedScan(I, J, e(P, Y, W), A) |- MarkedScan(I, J, Y, e(P, A, W))
    rules start_marked[e in {ModeFwd, ModeBwd}], peel_marked[e in {ModeFwd, ModeBwd}]
    rule forward_marked[e : M.ModalDir, p : M.Permission, q : M.Permission, r : M.Permission] : span(I, K, ModeFwd(p, X, Y)), MarkedScan(K, J, Y, e(q, A, Z)) |- Rebuild(I, J, e(r, X, Z), A)
    rule backward_marked[e : M.ModalDir, p : M.Permission, q : M.Permission, r : M.Permission] : MarkedScan(I, K, Y, e(q, A, Z)), span(K, J, ModeBwd(p, X, Y)) |- Rebuild(I, J, e(r, X, Z), A)
    rules forward_marked[e in {ModeFwd}, p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}], backward_marked[e in {ModeBwd}, p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}]
    rules forward_marked[e in {ModeBwd}, p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}], backward_marked[e in {ModeFwd}, p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}]
```

## Iterating the lift inside D

In [Hoyt and Baldridge (2008, §4.2, (41))](https://aclanthology.org/P08-1038/), lifting the secondary functor $Y/W$ gives $(Y/Z)/(W/Z)$. Applying the same operation to a further argument $V$ gives $((Y/Z)/V)/((W/Z)/V)$. In this iteration, the number of lifts counts the arguments transferred within the argument of the primary functor, and the secondary functor still contributes a single slash.

For instance, combining $X/((Y/Z)\backslash V)$ with $Y/W$ gives $X/((W/Z)\backslash V)$, with the [interpretation](semantics.qvr.md#sharing-and-embedding) $\lambda h.\ f\ (\lambda v\ z.\ g\ (h\ v\ z))$. `LiftedDistribution` descends through the argument of the primary, stacking its slashes, until it reaches the result $Y$ of the secondary. It then replaces $Y$ with $W$ and restores the stacked slashes. The outer slash of the result is held in `Emit` at the bottom of the stack until the embedded argument has been reconstructed, and its direction is that of the secondary slash. The two `seek` rules require the argument of the primary to be a functor, which rules out degree zero.

```qvr
export deduction signature LiftedDistribution
    extends PlainStack
    atoms Seek
    rule seek_right[e : C.Dir, i : C.Dir] : span(I, K, Fwd(X, i(U, Z))), span(K, J, e(Y, W)) |- Seek(I, J, U, Y, W, i(Emit(e(X, Stop)), Z))
    rule seek_left[e : C.Dir, i : C.Dir] : span(I, K, e(Y, W)), span(K, J, Bwd(X, i(U, Z))) |- Seek(I, J, U, Y, W, i(Emit(e(X, Stop)), Z))
    rule descend[i : C.Dir] : Seek(I, J, i(U, Z), Y, W, A) |- Seek(I, J, U, Y, W, i(A, Z))
    rule found : Seek(I, J, Y, Y, W, A) |- Rebuild(I, J, W, A)
    rule emit[e : C.Dir] : Rebuild(I, J, W, Emit(e(X, Stop))) |- span(I, J, e(X, W))
    rules seek_right[e in {Fwd, Bwd}], seek_left[e in {Fwd, Bwd}], descend[i in {Fwd, Bwd}], emit[e in {Fwd, Bwd}]
```

`LiftedModalDistribution` generalizes the single-argument schemata in (26)–(27) of Hoyt and Baldridge (2008) to any number of embedded slashes by requiring the secondary slash to license each lift. A `seek` rule compares the direction of the secondary slash with that of the outer primary slash, and `descend_marked` compares it with that of each embedded slash in turn. Agreement requires both modes to be `Harmonic` or `Free` and leaves the slash `Harmonic` in the result, and disagreement requires both to be `Crossed` or `Free` and leaves it `Crossed`. A sequence containing both harmonic and crossed steps thus requires a free secondary slash, as it does in the [fixed-degree rule](modal.qvr.md#d-and-type-raising). This generalization is our own, since Hoyt and Baldridge state the modal conditions for one embedded slash only.

```qvr
export deduction signature LiftedModalDistribution
    extends MarkedStack
    atoms MarkedSeek
    rule seek_forward[e : M.ModalDir, p : M.Permission, q : M.Permission, r : M.Permission] : span(I, K, ModeFwd(p, X, U)), span(K, J, e(q, Y, W)) |- MarkedSeek(I, J, U, e(q, Y, W), Emit(e(r, X, Stop)))
    rule seek_backward[e : M.ModalDir, p : M.Permission, q : M.Permission, r : M.Permission] : span(I, K, e(q, Y, W)), span(K, J, ModeBwd(p, X, U)) |- MarkedSeek(I, J, U, e(q, Y, W), Emit(e(r, X, Stop)))
    rules seek_forward[e in {ModeFwd}, p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}], seek_backward[e in {ModeBwd}, p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}]
    rules seek_forward[e in {ModeBwd}, p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}], seek_backward[e in {ModeFwd}, p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}]
    rule descend_marked[i : M.ModalDir, e : M.ModalDir, p : M.Permission, q : M.Permission, r : M.Permission] : MarkedSeek(I, J, i(p, U, Z), e(q, Y, W), A) |- MarkedSeek(I, J, U, e(q, Y, W), i(r, A, Z))
    rules descend_marked[p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}] where i == e, descend_marked[p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}] where i != e
    rule found_marked[i : M.ModalDir, e : M.ModalDir] : MarkedSeek(I, J, Y, e(P, Y, W), i(Q, A, Z)) |- Rebuild(I, J, W, i(Q, A, Z))
    rule emit_marked[e : M.ModalDir] : Rebuild(I, J, W, Emit(e(P, X, Stop))) |- span(I, J, e(P, X, W))
    rules found_marked[i in {ModeFwd, ModeBwd}], emit_marked[e in {ModeFwd, ModeBwd}]
```

The [deeper examples](examples/deeper.qvr.md) run each of the four recursive signatures at a degree beyond the finite schemata. For D on a single pair of categories, with the degree as an argument, see [`lifted`](rules.qvr.md#d).

## Generative capacity and parsing complexity

Which rules a grammar admits, and to what degree, bears on the class of string languages it can generate. With application alone, the languages are context-free, and so the grammar cannot generate the cross-serial dependencies of Swiss German ([Shieber, 1985](https://doi.org/10.1007/BF00630917)). [Vijay-Shanker and Weir (1994)](https://doi.org/10.1007/BF01191624) show that CCG with composition of bounded degree generates exactly the languages of [tree-adjoining grammar](https://en.wikipedia.org/wiki/Tree-adjoining_grammar), [linear indexed grammar](https://en.wikipedia.org/wiki/Indexed_grammar#Linear_indexed_grammars), and [head grammar](https://en.wikipedia.org/wiki/Head_grammar), which places it among the [mildly context-sensitive](https://en.wikipedia.org/wiki/Mildly_context-sensitive_grammar_formalism) formalisms in the sense of [Joshi (1985)](https://doi.org/10.1017/CBO9780511597855.007).

Importantly, the formalism for which this equivalence holds lets each grammar restrict the categories to which a rule applies. [Kuhlmann, Koller, and Satta (2010)](https://aclanthology.org/P10-1055/) show that a grammar which must use its rules without such restrictions generates strictly fewer languages, and [Kuhlmann, Koller, and Satta (2015)](https://doi.org/10.1162/COLI_a_00219) show that versions of the formalism which confine all variation to the lexicon remain strictly weaker in generative capacity than tree-adjoining grammar.

The signatures of this package thus leave three choices to the grammar: (i) the maximum degree, through a bound such as `Composition[n <= 2]` in the [root module](../ccg.qvr.md#composition) or, with `RecursiveComposition`, no bound; (ii) the directions of the transferred slashes; and (iii) restrictions on the premises, through the modes of the [modal rules](modal.qvr.md) or restrictions on the instances of a rule. The [derivation tests](examples/derivations.qvr.md#restricting-the-secondary-premise) give a derivation over $\lbrace a, b, c \rbrace$ that a restriction on the secondary premise excludes, though the restricted grammar still derives its string. These results are properties of the formalisms in the cited papers. The package proves none of them, and its tests check particular strings under particular grammars.

The same choices bear on the cost of parsing. For a fixed grammar of bounded degree, [Kuhlmann and Satta (2014)](https://doi.org/10.1162/tacl_a_00192) give a parsing algorithm that runs in time $O(n^6)$ in the length $n$ of the input, and [Kuhlmann, Satta, and Jonsson (2018)](https://doi.org/10.1162/coli_a_00324) show that the cost is exponential in the worst case once the size of the grammar is counted as part of the input.

The charts built from the signatures of this package do not attain the polynomial bound. An item stores a complete category, and composition can derive categories with more arguments than any lexical category has, so the number of items over a span is limited by the `depth` of the deduction and not by a polynomial in $n$. A grammar that bounds the degree and the arity of its categories limits that number, though the package establishes no bound for it in terms of $n$. The equivalence and the $O(n^6)$ algorithm are stated for composition of bounded degree, which `RecursiveComposition` does not impose.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *Proceedings of the 34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
- Joshi, A. K. (1985). Tree adjoining grammars: How much context-sensitivity is required to provide reasonable structural descriptions? In D. R. Dowty, L. Karttunen, & A. M. Zwicky (Eds.), *Natural language parsing* (pp. 206–250). Cambridge University Press. [doi:10.1017/CBO9780511597855.007](https://doi.org/10.1017/CBO9780511597855.007)
- Kuhlmann, M., Koller, A., & Satta, G. (2010). The importance of rule restrictions in CCG. *Proceedings of the 48th Annual Meeting of the Association for Computational Linguistics*, 534–543. [aclanthology.org/P10-1055](https://aclanthology.org/P10-1055/)
- Kuhlmann, M., Koller, A., & Satta, G. (2015). Lexicalization and generative power in CCG. *Computational Linguistics*, 41(2), 187–219. [doi:10.1162/COLI_a_00219](https://doi.org/10.1162/COLI_a_00219)
- Kuhlmann, M., & Satta, G. (2014). A new parsing algorithm for combinatory categorial grammar. *Transactions of the Association for Computational Linguistics*, 2, 405–418. [doi:10.1162/tacl_a_00192](https://doi.org/10.1162/tacl_a_00192)
- Kuhlmann, M., Satta, G., & Jonsson, P. (2018). On the complexity of CCG parsing. *Computational Linguistics*, 44(3), 447–482. [doi:10.1162/coli_a_00324](https://doi.org/10.1162/coli_a_00324)
- Shieber, S. M. (1985). Evidence against the context-freeness of natural language. *Linguistics and Philosophy*, 8(3), 333–343. [doi:10.1007/BF00630917](https://doi.org/10.1007/BF00630917)
- Vijay-Shanker, K., & Weir, D. J. (1994). The equivalence of four extensions of context-free grammars. *Mathematical Systems Theory*, 27(6), 511–546. [doi:10.1007/BF01191624](https://doi.org/10.1007/BF01191624)

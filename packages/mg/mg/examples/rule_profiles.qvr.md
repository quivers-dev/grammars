---
title: "Rule profiles for the worked grammars"
description: "Defines the standard, head-initial, and directional Rules records shared by the other examples, each following a published formulation."
---

Minimalist grammars in the literature differ in how a head orders its
arguments, when an attractor may choose among movers, and whether material can
be extracted from a specifier. A [`Rules`](../chains.qvr.md#choosing-the-rules)
record states one choice for each, and the examples use three combinations:

- `standard()` is the grammar of Stabler & Keenan as
  [Schneider (2023, Figure 1)](https://doi.org/10.7275/vdc6-2286) states it:
  the status of the selector determines argument order, and attraction requires
  a unique match;
- `head_initial()` places every argument to the right of its selector,
  following [Fowlie & Koller (2017, §2.1)](https://aclanthology.org/W17-6202/);
- `directional()` combines selectors that state their direction with specifier
  islands, following
  [Torr & Stabler (2016, Figures 2–3)](https://aclanthology.org/W16-3301/).

```qvr
import mg.chains as M
open M

export define standard() : Rules !{} =
    return {order = Structural, locality = UniqueAtMove, specifiers = Transparent, heads = false, covert = false, rightward = false}

export define head_initial() : Rules !{} =
    return {order = HeadInitial, locality = Capacity(1), specifiers = Transparent, heads = false, covert = false, rightward = false}

export define directional() : Rules !{} =
    return {order = Directional, locality = Capacity(1), specifiers = Island, heads = false, covert = false, rightward = false}
```

## References

- Fowlie, M., & Koller, A. (2017). Parsing minimalist languages with interpreted regular tree grammars. *Proceedings of the 13th International Workshop on Tree Adjoining Grammars and Related Formalisms*, 11–20. [aclanthology.org/W17-6202](https://aclanthology.org/W17-6202/)
- Schneider, J. (2023). A third structure building operation for Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2023*, 6–14. [doi:10.7275/vdc6-2286](https://doi.org/10.7275/vdc6-2286)
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

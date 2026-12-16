# Rule profiles for the worked grammars

The examples choose the order of selection, the locality condition on
movement, and the availability of extraction from specifiers through an
`mg.chains.Rules` record. These three definitions keep repeated
configurations together for the examples that use them.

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

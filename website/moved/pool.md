# Invariants of a pool

State which value each share must keep. Hence computes amounts that respect this rule, also after rounding.

**Most pools of several assets do not verify yet** if they promise the value of a share. [What verifies and what does not](../../docs/beta.md#how-general-the-engine-is)

* [Unknown values](../../docs/core-language.md#unknown-values), how `?`, `min ?` and `max ?` find an amount
* [Pool.hence](../../examples/pools/Pool.hence), a pool with a constant product
* [Balancer and PancakeBunny](../../docs/amm.md), two incidents with prices and fees

Do you still use alpha.3? [Its page](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/pool.md) stays with its source.

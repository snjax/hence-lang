# Shared branch operands in scalar contracts

> **A record of the compilers before [Core](../design/Core.md).** They are no longer in this repository. The programs and sources that this page names are those of [0.1.0-alpha.3](https://github.com/snjax/hence-lang/tree/v0.1.0-alpha.3). The present comparison is in the [gas guide](../docs/gas.md).

`Partial.hence` tests and subtracts from the same entry balance. When the
comparison succeeds there is already a proof that the debit fits. The
generated code reads the balance and argument once, preserves them below
the branch flag and subtracts directly. The failing side returns normally.

`Reservoir.hence` also exercises nested tests, an error, an event and two
complementary conditions. `stored` in the event expression is the entry
balance. `drain` uses that same entry balance for both conditions.

Run `python3 scripts/test_auto_branches.py --linked --gas` at the project root.
The test replays certificates for both examples, checks the rejection of a
changed comparison and measures receipts on local Anvil. With no flags it
checks the branch facts, remaining obligations and emitted instructions.

## Measurement

The baseline used revision `e4b556c` on the same inputs with the default
router for Partial and `--router grouped` for Reservoir. Each scenario uses
one fresh deployment and the calls below in order, each in a separate
transaction. Gas includes intrinsic charges. The observed return data,
receipts' logs and storage after each call matched across versions.

| Example | Runtime bytes before → after | Deploy gas before → after | Total gas before → after |
| --- | ---: | ---: | ---: |
| Partial | 55 → 43 | 87,282 → 84,688 | 182,286 → 179,326 |
| Reservoir | 243 → 215 | 127,882 → 121,826 | 322,191 → 315,781 |

| Call | Outcome | Gas before | Gas after |
| --- | --- | ---: | ---: |
| release(40) | balance 60 | 26,413 | 26,289 |
| release(61) | skipped | 23,377 | 23,383 |
| release(60) | balance 0 | 21,613 | 21,489 |
| release(0) | writes 0 | 23,601 | 23,477 |
| remaining() | 800 | 23,227 | 23,227 |
| draw(301) | reverts with Limit(301) | 23,493 | 23,496 |
| draw(815) | skipped | 23,435 | 23,441 |
| draw(120) | emits Drawn(120, 680) | 27,887 | 27,766 |
| deduct(220, false) | skipped | 21,529 | 21,529 |
| deduct(220, true) | balance 460 | 26,702 | 26,578 |
| drain(20) | balance 440 | 26,477 | 26,353 |
| drain(500) | balance 0 | 21,559 | 21,565 |

Duplicating a word costs 3 gas even when the path skips its later use.
The compiler limits preservation to words already needed to evaluate
the branch predicate. This keeps reads of other storage slots inside
the paths that actually use them.

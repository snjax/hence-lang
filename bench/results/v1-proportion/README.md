# V1 liquidity arithmetic

Run `python3 bench/exchange_proportion.py` after the normal bench toolchain setup.
The harness installs the isolated arithmetic fragment on Anvil 1.4.4+05794498
(Cancun) and compares both layouts with Python integer arithmetic. Each layout
executes the same 132 inputs and checks status, raw bytes and gas. The success
continuation checks that a sentinel below the six arguments survived.

| Layout | Bytes | Success, 65 inputs | Revert, 67 inputs |
| --- | ---: | ---: | ---: |
| Five separate conditional jumps | 49 | 182 | 82 × 2, 95 × 2, 114 × 2, 147 × 40, 174 × 21 |
| Shared conditional jump | 40 | 139 | 131 × 67 |

Both versions start at a JUMPDEST with `[x, y, n, d, bonus, ret, ...]` and
include the outgoing jump. Gas excludes transaction intrinsic cost and the
wrapper (35 gas for inputs and 42 for success or 5 for revert). Sharing the
branch costs 17–49 gas extra for the first three early exits and saves 43 gas
on success. This is a local comparison of two hand-assembled blocks with
identical products and quotients. It excludes deployment and the remaining
checks and effects of addLiquidity and removeLiquidity.

The Lean theorem `FormalEVM.Exchange.Proportion.run` checks the shared layout
for every input word and every continuation at a valid jump destination,
subject to the stated stack space. The products and the first quotient plus
the adjustment must fit in one word. The multiplier and divisor must be positive.
The harness uses a one-byte reject address, including its push in both gas
measurements. An address above 255 costs one extra byte in the shared block.
The other layout is a measurement control only.

```sh
lake build FormalEVM.Exchange.Proportion
lake env lean tests/ExchangeProportion.lean
lake env leanchecker -v FormalEVM.Exchange.ProportionMath FormalEVM.Exchange.ProportionBlocks FormalEVM.Exchange.Proportion
```

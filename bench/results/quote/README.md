# One External Call to ABI

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/quote.py) · [Summary](quote.tsv) · [All configurations and calls](quote.json) · [Solidity](../../Quote.sol) · [Lithe](../../Quote.lithe)

The `quote(uint256,uint256)` method takes two words and returns one. The client transmits the first 68 bytes of the request via `STATICCALL` to `0x2222222222222222222222222222222222222222`. If the call is successful and the response contains at least 32 bytes, the client returns the first word. In all other cases, with enough gas left over, it reverts a call with empty data. The client does not know the meaning of the answer.

## Results

| Indicator | Hence | solc | Solar | Lithe |
| --- | ---: | ---: | ---: | ---: |
| Byte of execution code | 72 | 100 | 82 | 125 |
| gas deployment | 68 879 | 75 073 | 71 041 | 80 410 |
| Cold call, 32 byte response | 24 091 | 24 153 | 24 125 | 24 238 |
| Same with the address on the access list. | 23 991 | 24 053 | 24 025 | 24 138 |
| Cold call, revert with 32 bytes | 24 090 | 24 154 | 24 125 | 24 117 |
| Reentering `quote` from an external contract | 24 503 | 24 627 | 24 571 | 24 797 |
| Tail response up to 128 KiB | 69 132 | 69 194 | 69 166 | 126 889 |

The comparison covers 139 call transactions for each bytecode pair. In 130 cases, the cost of Hence is below the minimum among 17 configurations. Two failures with a non-zero ETH cost 31 gas more than the best result, four failures with a request length of 0-3 bytes more expensive by 7. In three cases, the child call used up all the gas transferred. At the 100 000 limit, Hence spends 98 843 versus 98 832 on Lithe. This difference is affected by the EIP-150 rule. Taking into account the cost of the transaction and entry, the 75 967 gas remains. The child call gets 74 781, the failure leaves 1 186, of which the client spends 29. The adapter’s own costs, together with the cold access fee, are the 2 718 gas.

Transactions with 128 KiB of return or revert data used a gas limit of 300 000. In a separate 100 000-limited sample, the Lithe client ran out of gas when the memory was expanded. The others returned word 1. If an external contract rolled back with the same amount of data, all clients issued an empty revert. These extra samples are in `budget` in JSON and are excluded from the win count.

## What exactly is being checked

- Each client is created by a real transaction at the same address in a separate Anvil 1.4.4 Cancun image. Failure is also checked when creating with non-zero ETH. The Hence further checks the exact boundary of the creation cost. Only the external defendant is replaced via `anvil_setCode`. Its creation is not included in the cost of the client.
- The contract accepts `(7,3)`, `(0,0)`, a pair of maximum numbers and four tail requests. All 68 truncated request lengths, two non-zero values of ETH and 34 unknown selectors, including 32 single-bit changes, are checked. ABI failures do not have child calls.
- Return and revert are compared to 0, 31, 32, 33 and 64 bytes, each at a cold and warmed address. Separately, the zero word, the address without the code, `INVALID`, the attempt to write from a static context and the exhaustion of gas in the cycle are checked. In an embedded reading, the respondent to the `quote(7,3)` request calls the same client with `quote(0,3)`. The second entry to the defendant returns 3.
- `eth_call`, status, no logs, and the trail of each transaction, including the exact inputs, outputs, and all `STATICCALL` nested, are checked. The Hence compares the budget of the child call and the cost of processing the output. With enough gas, processing takes 89 before the call, then an address access fee, then 30 on success, or 29 on failure. An incorrect ABI costs 51.
- With 2 599 gas, all clients run out of gas before entering a cold external contract. For the Hence, child call input with 0, 27 and 28 gas is also checked. With the 28, it has time to return the word, but the adapter has no gas to pass it out. On the first call of each normal Hence group, the exact execution boundary and scarcity are checked when the limit per unit is reduced. For long answers, embedded calls and exceptions in an external contract, this check does not apply. Because of the EIP-150, the minimum limit can exceed the expense of the receipt.
- In the table, the usual rows contain the sum of `gasUsed` by group and the minimum such sum for each compiler family. `.frame` strings subtract the base transaction price, data, and access list. The `.adapter` strings additionally subtract the gas inside the external contract. This is the breakdown of the calls that have already been addressed. `max_delta` shows the biggest difference with the best alternative on the same query.

## Reproduction

The solc 0.9.0 and Solar 0.3.1 set 1, 200, 10 000 and 1 000 000 run optimizer, the first included legacy and viaIR, the second gas and size. Lithe 0.7.0 for the purpose Prague is executed on the same fork Cancun. Identical bytecode pairs are measured once. The [Versions and SHA-256 tools](../../toolchain.py) is tested before launch. The builder checks the proof of Lean. The stand checks the source material, bytecode and addresses in the certificate with the input file and artifacts. The selector, the mode without assumptions and prices are checked against the formulation of the theorem and the data of the package.

```sh
python3 bench/toolchain.py
python3 scripts/oracle.py examples/oracle/Quote.hence --at 0x2222222222222222222222222222222222222222 --output .work/Quote --controls
python3 bench/quote.py .work/Quote --check bench/results/quote
```

To record an independent report, replace `--check bench/results/quote` with `--write .work/quote-results`.

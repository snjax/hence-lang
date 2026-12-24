# Transition table for local token

[MarketPacked](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketPacked.json) includes `"optimization": "auto-packed"`. This profile extends the search for the [MarketMemory](../memory/README.md) layout. [MarketPackedTopic](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketPackedTopic.json) uses the compact client MemoryTopic and `providers.packedEntry`. In each pair, client bytes and call forecast are the same. Both histories were available during development. Forecast uses only the former, including nested calls. In the second, the same bytes are executed.

## Price for Cancun

| Image | Deploy's four-star roles | Calls 1 | Amount 1 | Calls 2 | Amount 2 |
|---|---:|---:|---:|---:|---:|
| MarketMemory | 911067 | 2831441 | 3742508 | 5380554 | 6291621 |
| MarketPacked | 907827 | 2831594 | 3739421 | 5383734 | 6291561 |
| MarketMemoryTopic | 895943 | 2832490 | 3728433 | 5387158 | 6283101 |
| MarketPackedTopic | 892703 | 2832644 | 3725347 | 5390317 | 6283020 |
| Solar m08-t13 | 955660 | 2841129 | 3796789 | 5395088 | 6350748 |
| solc m29-t53 | 1549830 | 2869059 | 4418889 | 5471677 | 7021507 |
| Lithe m01-t01 | 1144345 | 2867241 | 4011586 | 5486162 | 6630507 |

The runtime token has shrunk from 435 to 430 bytes, creating code from 479 to 474. For three deployments, 3240 gas was saved. The [Packed](gas.tsv)'s calls went up in price on the 153 gas in the first history and on the 3180 [second](../holdout/packed/gas.tsv). The resulting savings were 3087 and 60 gas. The [PackedTopic](../packed-topic/gas.tsv) and [second series](../holdout/packed-topic/gas.tsv) had deployment savings of 3086 and 81 gas. In both comparisons with Memory, 23 from 63 and 18 from 117 receipts became cheaper, 29 and 98 were more expensive. When repeating the second load on an already deployed project, Memory is more profitable.

In [methodologies](by_method.tsv), for each external compiler, one pair of images with the minimum sum of calls from [baseline](../entry/README.md) is taken. In the table below, a positive number means overrun per successful direct call.

| Method | Calls 1 and 2 | Packed minus Memory | Packed minus Solar m08-t13 |
|---|---:|---:|---:|
| approve | 10 and 8 | −45 | +13 |
| allowance | 2 and 2 | −67 | −40 |
| transfer | 4 and 3 | −12 | +1 |
| transferFrom | 1 and 1 | −12 | −124 |
| quoteX | 3 and 30 | +42 | +28 |
| quoteY | 3 and 30 | +42 | +17 |
| totalShares | 2 and 0 | 0 | +3 |

Packed has more than Solar 22 and 71 receipts vs. 18 and 13 in Memory. In this sample, Packed has all receipts cheaper than solc and Lithe. PackedTopic is more expensive than Solar 22 and 71, more expensive than solc 2 and 0, more expensive than Lithe 4 and 0.

## How the compiler selects a table

For direct input without external calls, the compiler sifts through the divisors to 32, where all selectors have different residues. The token has an `selector % 7`. One instruction PUSH7 stores biases relative to PC. After the transition, the full selector is compared to the constant in the overall check with CALLVALUE and the calldata length. Empty cell leads to revert. If the selector ends with a zero byte or the offsets are not placed in the byte, the usual dispatching remains. The optimizer also compares the cost with the previous forecast and considers both the order of placement of the common end of two transfers.

[Tracing](routing.tsv) gives 47 gas before the transition and another 7 for comparing the selector relative to the usual ABI test. A total of 54 for every known method. [Memory](../memory/routing.tsv) required 99 to approve, 121 to allowance. BalanceOf has gone from 33 to 54. This explains 42 of the additional gas per quote with two balance reads. In the second series, balanceOf accounted for 229 of 327 token calls, in the first 69 of 130. In transfer, the overall end is moved to transferFrom, so 23 saved on the search for gas 11 went to the transition.

Lean checks the transition code, all destination addresses and selector checks, values and widths on a specific bytecode. The same mechanism checks for failure at any unknown selector. Linked.lean’s terms of activation, locality of direct inputs, coverage and key sharing are saved. The exact gas of both finite histories is verified by Lean in native and Anvil modes. The first consists of 63 receipts and 112 nested calls, the second of 117 and 313.

## Reproduction

In the [baseline](../README.md) environment from the root of the project

```sh
for image in MarketPacked MarketPackedTopic
do
  python3 -B scripts/hence_alpha.py build "examples/fixed/$image.json" ".work/$image" --engine project --trust native
  python3 -B bench/project_auto.py "$image" ".work/$image" --check
done
python3 -B bench/project_methods.py --packed | diff bench/results/project_market/packed/by_method.tsv -
python3 -B bench/project_entry.py MarketPacked .work/MarketPacked | diff bench/results/project_market/packed/routing.tsv -
FIXED_LEAN=1 FIXED_ANVIL=1 python3 -B scripts/test_fixed_packed.py
```

The test also checks another DSL with send method and the usual debit of the allowance without exception for the maximum value. There is a table of 11 cells selected. Selector, length, CALLVALUE and transition addresses are rejected.

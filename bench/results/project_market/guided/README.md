# MarketGuided on the history from which the profile is selected

[MarketGuided](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketGuided.json) spends **3 749 019** on [63 transactions](../history.jsonl). Relative to [MarketShared](../shared/README.md), the savings amounted to 5 161 gas, of which 4 809 accounted for market calls and 352 for direct token calls. The cost of the deployment matched. Of the 59 calls, the 52 has fallen. Seven became more expensive - two `totalShares`s per 154 gas each, two `allowance`s on the 66 and three unsuccessful `seed`s on the 44.

| Assembly | Four deployments | 59 calls | Totally. |
|---|---:|---:|---:|
| [Market](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Market.json) | 1 002 603 | 2 847 803 | 3 850 406 |
| [MarketProfiled](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketProfiled.json) | 945 651 | 2 838 265 | 3 783 916 |
| [MarketCompact](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketCompact.json) | 919 515 | 2 838 568 | 3 758 083 |
| [MarketShared](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketShared.json) | 915 405 | 2 838 775 | 3 754 180 |
| [MarketGuided](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketGuided.json) | 915 405 | 2 833 614 | 3 749 019 |
| Solar m14-t07 | 923 658 | 2 845 726 | 3 769 384 |
| Lithe m01-t01 | 1 144 345 | 2 867 241 | 4 011 586 |
| solc m24-t41 | 1 205 113 | 2 876 498 | 4 081 611 |

For each external compiler, the table shows one assembly with a minimum sum. [Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/project_market.py) re-measurs eight pairs, [pre-selected](../README.md) on separate market and token tests. [Settings](settings.tsv) and [receipt](gas.tsv) include all eight. [Entering 1 653 pairs](../frontier/README.md) confirmed all three lows on the same history, and improved two results on calls.

| Compiler | Minimum 59 calls among selected pairs | Minimum full grid. | Couple from full grid |
|---|---:|---:|---|
| Solar | 2 843 333 | 2 841 129 | m08-t13 |
| Lithe | 2 867 241 | 2 867 241 | m01-t01 |
| solc | 2 874 688 | 2 869 059 | m29-t53 |

Relatively, the [top-of-the-line](../frontier/frontier.tsv) MarketGuided saved 20 365 gas (0.54%) on sum and 7 515 (0.265%) on calls. The sum is compared to the Solar `size/1/slots` and `gas/1/tag`, calls from the Solar `gas/10000/slots` and `gas/10000/tag`. In each pair, the first market is indicated. The same image of the token unfolds three times.

## Profile and limits of verification

MarketGuided and MarketShared have the same optimization options and executable code sizes – 976 bytes for the market and 443 for the token. MarketShared sets 50 calls per instance. For the MarketGuided, [compiler](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/fixed_project_history.py) counts the frequency of methods by history, including reverts. It turns out 41 call market and 130 call tokens, including 18 direct and 112 nested. The forecast for the token instance after rounding is 43. The [metadata](inputs.json) has frequencies, tool versions, and image hashes.

The same transactions are used for profile selection and for this measurement. The [On another load.](../holdout/README.md) unchanged MarketGuided saved 11 040 gas relative to MarketShared for 117 transactions. There are seven external pairs repeated. A complete search only applies to the first history.

Gas is taken from Anvil Cancun top-level receipts. The enclosed calls have already been paid. View calls are taken into account in transactions, 1 018 checks through `eth_call` are excluded. [Testing in Lean](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/PairObserved.lean) confirms that access to permissions from history fits into [key-field](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/LiquidityInterleave.scope.json). The transaction results and the gas cost are verified upon playback. They are not preconditions of proof. Another burden can change the cost ratio.

## Repeat

From the root of the repository on Linux x86-64

```sh
python3 -B bench/toolchain.py
for name in Market MarketProfiled MarketCompact MarketShared MarketGuided
do
    python3 -B scripts/hence_alpha.py build "examples/fixed/$name.json" ".work/$name" --engine project --trust native
done
python3 -B bench/project_market.py .work/Market .work/MarketProfiled .work/MarketCompact \
    --shared .work/MarketShared --guided .work/MarketGuided --check
```

With packages and tools, the last command is sufficient. It verifies metadata, recompiles external contracts, and bytes the history and three results files. To re-check the proof of Lean, replace `build` with `verify` in the loop. Commands for independent runs are given in descriptions [brute-force](../frontier/README.md#repeat) and [second-load](../holdout/README.md#repeat).

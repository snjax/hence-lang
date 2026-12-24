# The Market and Three Tokens on Cancun

In each build, [one-shot](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_liquidity_market_evm.py) runs from scratch on a separate Anvil chain. Three instances of Token are deployed, participants replenish balance sheets, transfer stock of LP tokens and allow debits to the future market. Then the LiquidityMarket is deployed. Between operations with liquidity, quotations and exchanges there are direct transfers of tokens, withdrawal of permission and debit by a third party.

[General inspection of Lean](replay.md) maps bytecode, receipts and gas amounts for two histories, including builds of solc, Solar and Lithe.

## The result

[extrameasure](shared/README.md) tested the variant with a common CALL portion for payments of different lengths on the same history.

At this **MarketCompact consumes 3 758 083 gas** load. This is 92 323 less than the base assembly and 11 301 (0.30%) less than the best of the selected Solar pairs. The Solar gains from 4 143 gas on deployment and 7 158 gas on call. Separately, the sum of calls MarketProfiled is cheaper than MarketCompact on 303 gas. The best call variant Solar in the full table consumes 2 843 333 gas on them.

| Assembly | Four deployments | 59 calls | Totally. |
|---|---:|---:|---:|
| Market | 1 002 603 | 2 847 803 | 3 850 406 |
| MarketProfiled | 945 651 | 2 838 265 | 3 783 916 |
| MarketCompact | 919 515 | 2 838 568 | 3 758 083 |
| solc-deploy | 1 205 113 | 2 876 498 | 4 081 611 |
| solar-deploy | 923 658 | 2 845 726 | 3 769 384 |
| lithe-deploy | 1 144 345 | 2 867 241 | 4 011 586 |

[Settings and all sums](settings.tsv) refers to entire builds. External compiler profile names reflect the **choice** criterion in previous measurements. For each compiler, the minimums for deployment, calls and full cost in [history](../liquidity_compilers/settings.tsv) and [token history](../token_compilers/strict/settings.tsv) are selected separately. The two settings of the same criterion have been applied together throughout history. Matching pairs are combined. Eight pairs were obtained, the rest of the combinations were not evaluated. In the table above, for each external compiler, there is one pair with the minimum full value in the new history.

* The [Market](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Market.json) uses the usual settings.
* [MarketProfiled](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketProfiled.json) changes only Token. The weights of the six methods are derived from a separate token history, the horizon is 100 calls, the expected share of zero transfers is 20%.
* [MarketCompact](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketCompact.json) uses an 50 call horizon for each image and zero translations of 0%. This option is selected after the first measurement with the current load in mind. There are no zero translations in history, feedback through `approve(0)` is.

## What counts

Gas is taken from the [63 receipts](gas.tsv) top tier, including transaction data cost and gas returns. These are four deployments, 41 call to the market, and 18 direct token calls. Of the 59 calls, the 23 has rolled back. View calls sent as transactions are paid. The 41 market transaction already includes 71 nested STATICCALL and 41 CALL. They are not separately accrued. Auxiliary state requests via eth_call are not included in the calculation.

Comparison requires the same ABI constructors, functions and events, state modifiers, and indexing features. For all options, [call sequence and results](history.jsonl) is checked, including addresses, arguments, returns, bounces, 44 published events, nested calls and responses. When creating, the arguments of the constructor and the address are compared. Each returned executable code is checked against its compiled image. The [Entry points](inputs.json) contains byte sizes and hashes, tool versions, and 1 018 hashes of additional state requests with expected responses verified on each run. The permission keys are compared to [field of inquiry](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/LiquidityInterleave.scope.json).

The `history_only=True, interleave=True` mode checks one final history. Extraneous data after the arguments of the constructor, arbitrary incorrect requests and substitution of external contracts are not included in it. Reference tokens use [strict variant of behavior in STATICCALL](../token_compilers/README.md#static-calls). Lithe compiles for Prague, all images are executed on Cancun.

## Reproduction

On Linux x86-64, packages can be assembled from the root of the repository with the project environment installed and the results can be verified by the following commands.

```sh
python3 -B bench/toolchain.py
for name in Market MarketProfiled MarketCompact
do
    python3 -B scripts/hence_alpha.py build "examples/fixed/$name.json" ".work/$name" --engine project --trust native
done
python3 -B bench/project_market.py .work/Market .work/MarketProfiled .work/MarketCompact --check
```

If there are packages, the last command and installed tools are sufficient. `--check` compares metadata, certificate source hash, and package images, recompiles benchmarks, and compares results with recorded files. For a separate proof check, Lean must run `hence.py verify` instead of `build` in the same cycle. Gas measurement does not reproduce proof and does not establish equivalence for all inputs.

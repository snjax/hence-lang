# Short checks before subtraction

[MarketLeanOps](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketLeanOps.json) and [PoolLeanOps](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/PoolLeanOps.json) define `"optimization": "auto-compact"`. The states and methods of DSL are the same as [auto](../auto/README.md). In the client, after the responses of external contracts, the compiler compares the operands before subtracting. The short path saves 9 gases on success and 12 on failure. Verification of the equality of zero immediately goes to the failure of the non-zero value. If `n ≤ amount` has been previously tested, where `n` is the ABI argument and `amount` is the value stored in the stack, re-checking the same operands before `amount - n` is not necessary. When re-reading from storage, optimization is prohibited. In the same image, local translations use an already available pre-subtraction check. When manually configured, these replacements include `compactSequences` from the client. Token images and method frequencies are saved.

| History. | Transactions | Embedded calls | Deployment | Calls | Totally. | Change in amount to auto |
|---|---:|---:|---:|---:|---:|---:|
| [Market](gas.tsv) | 63 | 112 | 899 189 | 2 832 719 | 3 731 908 | −3 247 |
| [Market, other sequence](../holdout/compact/gas.tsv) | 117 | 313 | 899 189 | 5 387 459 | 6 286 648 | −3 440 |
| [Pool](../../project_pool/compact/gas.tsv) | 66 | 67 | 768 754 | 2 693 007 | 3 461 761 | −5 798 |

Executable code Market decreased from 930 to 916 bytes, Pool from 1 337 to 1 312 bytes. Deployment has become cheaper on 3 030 and 5 408 gas. The calls saved the 217 and 410 gas in the two Market and 390 series of gas from the Pool. Not a single receipt for auto has gone up. Weights are selected according to the first history of each project. Both Market sequences were already known in the development of optimization.

In the [first-line](../settings.tsv), the cheapest Solar calls cost the 2 843 333, the Lithe 2 867 241. In [second](../holdout/settings.tsv), Solar had a minimum call of 5 395 088 (m08-t13), the sum of 6 340 487 (m14-t07). The Lithe m01-t01 has 5 486 162 and 6 630 507, respectively. In [linearly](../holdout/gas.tsv) with m08-t13 remain 73 more expensive transactions from 117, including 30 quotes of each direction. `quoteX` is more expensive by 72 gas, `quoteY` by 61. With the m14-t07 and m01-t01, only eight straight `approve`s are lost. For cheap quotes on the long series, there is a separate [minimax](../minimax/README.md) profile.

## Reproduction

```sh
for name in MarketLeanOps PoolLeanOps; do
  python3 -B scripts/hence_alpha.py build examples/fixed/$name.json .work/$name --engine project --trust native
  python3 -B bench/project_auto.py $name .work/$name --check
  python3 -B bench/project_router.py $name .work/$name
done
```

`project_router.py` repeats the compilation, checks byte recovery, and compares the two initial linear transition widths and all 34 index modes for the same bodies. When the frequencies are saved, only the expected number of calls changes. The criterion takes into account the variable part of the deployment and the average cost of selecting a method multiplied by the number of calls. At each verified point, the compiler selected the minimum of these options. This experiment does not prove global optimality.

Project certificates link bytecode to DSL. For arbitrary series, prerequisites from `Linked.lean` apply, including splitting the keys of paired tables and covering accesses to them. The exact values of the gas are verified for the given transactions with confidence in the native Lean computation. The solc, Solar, and Lithe benchmarks for both Market series can be reassembled and verified on each receipt with a script from commit `188aa104`.

```sh
python3 -B bench/project_market_replay.py --output .work/compact-proof \
  --candidate MarketLeanOps .work/MarketLeanOps \
  bench/results/project_market/compact bench/results/project_market/holdout/compact --jobs 2
```

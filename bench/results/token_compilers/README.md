# Fixed-issue token

[Token](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Token.lean) and 47 direct calls **base assembly Fixed spends more gas on 50 572 than Solar** and 40 105 more Lithe. Solc has the same scenario more expensive than Fixed on 34 984 gas. Seven zero translations explain the 41 534 gas difference from Solar. When compiling a forecast in 20% zero translations, the backlog of Fixed from Solar in this scenario is reduced to 14 054 gas.

## Measurements Anvil Cancun

Each column corresponds to one assembly with the best result among the verified settings of this compiler. The receipt price includes the base transaction cost, call data and gas returns. Reads are also sent by transactions.

| Indicator | Fixed v00 | solc v48 | Solar v50 | Lithe v37 |
| --- | ---: | ---: | ---: | ---: |
| Creation code without argument, byte | 526 | 948 | 535 | 580 |
| Executable code, byte | 482 | 808 | 470 | 509 |
| Deployment | 202 374 | 274 314 | 200 221 | 208 818 |
| 9 reads | 215 297 | 216 131 | 214 788 | 215 274 |
| 13 transfer | 388 710 | 377 603 | 374 005 | 374 066 |
| 7 approve | 282 049 | 281 524 | 280 663 | 281 048 |
| 18 transferFrom | 581 409 | 555 251 | 549 590 | 550 528 |
| 47 calls | 1 467 465 | 1 430 509 | 1 419 046 | 1 420 916 |
| Deployment and calls | 1 669 839 | 1 704 823 | 1 619 267 | 1 629 734 |

Solar v50 is cheaper than Fixed on all 47 calls. On nine successful non-zero transfers between different addresses, the difference is only 799 gas, on four transfers one more 2 410. Option `-skip` at zero sum immediately emits an event. For a positive amount when the addresses match, it checks the balance and spends the final allowance, skipping the balance records. Without both optimizations, the best result of Solar is 1 653 832 of the gas of v21. This build is the cheapest when creating (193 301), and at least for 47 calls gives v56 (1 418 290).

[Gas on transactions](strict/gas.tsv), [setup](strict/settings.tsv), [hashes and ABI](strict/inputs.json), and [lows](strict/minima.tsv) are available separately. Minimums of different rows can refer to different builds.

## How the Zero Transfer Forecast Affects

Both Fixed builds use `--expected-calls 100` and equal weight methods. The second additionally receives `--zero-transfer-percent 20`. In the synthetic history of 47 queries, seven zero translations fall on the 31 attempt of `transfer` or `transferFrom` (22,6%). Such a composition is known before the profile is selected. It does not show the frequency of zero transfers in real networks.

| Indicator | Basic | 20% forecast | Difference |
| --- | ---: | ---: | ---: |
| Creation code without argument, byte | 526 | 543 | +17 |
| Executable code, byte | 482 | 499 | +17 |
| Deployment | 202 374 | 206 046 | +3 672 |
| 9 reads and 7 approve | 497 346 | 497 346 | 0 |
| 7 zero transfers | 208 314 | 167 521 | −40 793 |
| 9 successful non-zero transfers to another address | 365 462 | 365 682 | +220 |
| 4 Successful Non-Zero Self Translations | 114 858 | 114 962 | +104 |
| 11 failures | 281 485 | 281 764 | +279 |
| 47 calls | 1 467 465 | 1 427 275 | −40 190 |
| Deployment and calls | 1 669 839 | 1 633 321 | −36 518 |

All seven zero transfers go to a different address. Each of the three direct transfers is cheaper to 4 479 gas, each of the four delegated to 6 839. The fast branch saves the `Transfer` event and skips calls to the persistent storage. The remaining 40 deployment calls are more expensive by 4 275 gas. This difference is covered by one zero transfer between different addresses. At a positive sum, each transfer in this sample is more expensive for 19-30 gas.

The second build is still more expensive than the Lithe v37 on the 3 587 gas with deployment. For one call, it is inferior to the best in this metric builds Solar v56 on 8 985 gas and Lithe v37 on 6 359, ahead of solc v57 only on 69 gas. [Differences in transactions](profiles/gas.tsv) is calculated as the cost of the second assembly minus the cost of the first. [Hashes of both builds](profiles/inputs.json) is tied to the same [request](strict/requests.json) and response history.

## What's the comparison

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/token_compilers.py) runs each of the 58 unique code pairs of creation and execution on a fresh chain. Of the 99 settings, one is on the Fixed with 100 call prediction and equal weights. For [Solidity](../../fixed_profile/Token.sol), solc 0.9.0 (viaIR and legacy) and Solar 0.3.1 (gas and size), `runs` 1, 200, 10 000 and 1 000 000 are checked. Each mode has three storage schemes with and without `-skip` optimization. In `mapping`, both tables are normal, in `array` the balance lies in a direct slot, in `tag` [one hash with the 161 bit installed](../../fixed_profile/SharePool.pair.sol.part) is additionally used for allowance, as in Fixed. [Lithe 0.7.0](../../fixed_profile/Token.lithe) has two versions with regular tables, the purpose of compiling Prague. All performances take place on Cancun.

The constructor gives the creator 10²⁴ units without an event. Zero address can store funds and obtain permissions. The `transferFrom` requires permission even from the owner, and a maximum of uint256 is retained when written off. Each successful record returns `true` and one event. If there is a lack of balance or allowance, the revert returns empty data. There are no metadata or typed errors in this version.

[Script](../../../experiment/erc20/scenario.py) is adapted to these rules. In all 36 successes and 11 failures, response data, events and the absence of child calls are checked. After each transaction, the booth compares the release, four balances and 16 allowances with an independent model on integers. At the end, the zero address of 30 units and the allowance of one unit from the creator.

Outside of measurement, calls from zero address through `eth_call`, ABI errors, non-zero ETH, short constructor data, and deployments with other release addresses 0 and 2²⁵⁶-1 are checked. The Fixed `--allow-constructor-suffix` option resolves the data after the argument, like the references. Suffixes of one length and 32 bytes are checked. In the main series, exactly 32 bytes of the argument are transmitted.

### Static calls

In the main series, `STATICCALL` is further verified with the same sender and data at zero ETH. After decoding ABI in both translations, the benchmarks perform `TSTORE(0, 0)` until the means are verified as Fixed. Even when there is a shortage of funds, `StateChangeDuringStaticCall` occurs. In `approve` Fixed and standards are written directly through `SSTORE`. Removing the excess `TSTORE` from the Fixed saved the 104 gas on each of the seven calls and the 648 when deployed compared to the previous build. There are no external calls, so the benchmarks skip reading the lock. The arbitrary contexts of `DELEGATECALL`, the extraneous recordings in the transient storage, and all gas boundaries are not checked.

In [second](call/settings.tsv), the early entry has been removed from the standards. If there is a lack of balance, the static transfer can be completed by `REVERT` and return the remaining gas. Normal transactions match with the results of the first series. The best result of the Solar was 1 614 747 gas. The Fixed has the same price. [receipt](call/gas.tsv), [lows](call/minima.tsv), [manifesto](call/inputs.json) and [request](call/requests.json) are saved.

## Certificate and repetition

The Fixed certificate with six additional Lean Native facts is being verified. [PairHistory.Total](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/PairHistory.lean) links execution after successful creation to a model for finite sequences of direct calls. A permission table requires different keys to store different pairs of addresses (`LP.Separate`) and cover all calls with one area (`PairHistory.Covers`). The additional [PairScope](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/PairScope.lean) checks these conditions for pairs from [47 requests](strict/requests.json) with the seventh fact of Lean Native. The area does not automatically include all addresses and additional checks of the booth. Comparison with other compilers and gas costs have been tested experimentally.

From the root of the Lean and Python environment-installed repository, run the following commands: For two builds, you need free paths `.work/Token47` and `.work/TokenZero47`.

```sh
python3 -B bench/toolchain.py
python3 -B bench/test_token_compilers.py
python3 -B scripts/hence_alpha.py certify examples/fixed/Token.lean .work/Token47 \
  --engine fixed --trust native --expected-calls 100 --allow-constructor-suffix \
  --pair-scope bench/results/token_compilers/strict/requests.json
python3 -B bench/token_compilers.py --package .work/Token47/package --check
python3 -B bench/token_compilers.py --package .work/Token47/package --call-only --check
python3 -B scripts/hence_alpha.py certify examples/fixed/Token.lean .work/TokenZero47 \
  --engine fixed --trust native --expected-calls 100 --allow-constructor-suffix \
  --zero-transfer-percent 20 --pair-scope bench/results/token_compilers/strict/requests.json
PATH="$PWD/.work/bench:$PATH" python3 -B scripts/test_fixed_token.py \
  --package .work/TokenZero47/package --skip-zero
python3 -B bench/token_compilers.py --package .work/Token47/package \
  --compare-package .work/TokenZero47/package --check
```

Without the `--package`, the stand itself calls `hence.py build` without the additional PairScope. With ready-made packages, it calls `hence.py verify` for everyone. The `--compare-package` mode repeats a strict script on two Fixed builds and checks for matching queries, responses, events and checked states. Prediction is given at assembly. The booth compares actual bytes and gas cost. To write tables, replace `--check` with `--write`. The `--output DIRECTORY` option allows you to save them separately in the `strict`, `call` and `profiles` subdirectories.

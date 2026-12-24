# Holdout benchmark for SharePool and two tokens

[Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/project_pool_holdout.py) is composed after [12 pairs of programs](../compilers/settings.tsv) is fixed in commit `f9d860aa`. The addresses of all five senders and three expanded contracts are different from those of [feed-in](../history.jsonl). The weights of the optimizer are taken only from it. The booth compares the settings, tool versions and hashes of creation and runtime for both contracts of each pair. The same nine combinations of solc, Solar and Lithe were taken, selected from separate pool and token measurements. Other possible combinations have not been tested.

## What's tested

The [history](history.jsonl) has three deployments, 12 direct token calls, and 50 calls of all 13 pool methods. Two different issuers issue 8 000 019 X and 5 000 041 Y. The three liquidity providers share a pool with initial 403 007 X and 97 019 Y reserves. The fifth participant creates a pool, the fourth operates under permits. Among the operations there are the following cases.

- In an 14 transaction, the failure of the second token reverts the first debit and permission expense.
- In 20-23, a self-transfer through an intermediary consumes a portion of the permission. Attempt to exceed the remainder is rejected, the remainder is then written off in its entirety.
- In 32, the exchange of one unit of X gives a fractional result less than one unit of Y. Poole reverts the debit. In 40 and 55, at least one unit above the quote also causes revert. Repeated attempts with an exact quote pass.
- In 36, a allowance transfer increases the Y reserve by 10 001 without issuing shares. Subsequent prices and liquidity calculations use the increased reserve.
- In 59-65, the participants take everything, one of them reopens the pool with 113 X and 8 129 Y. The intermediary uses the previous perpetual permission to transfer shares. Their new owner withdraws the reserves completely.

The Anvil Cancun compares statuses, responses, 61 event log entry, 86 STATICCALL and 47 CALL. Python separately calculates the movement of funds and permits. After deployment, recordings, and five failures, 1 007 values are verified through `eth_call`. The gas of these reads is off. [Receipts](gas.tsv) takes into account the constructors with all the arguments and gas of the embedded calls within the parent transactions.

## gas cost

[All 12 variants](settings.tsv) is measured in its entirety. Here are the three Fixed profiles and the leaders of each other compiler by sum and call.

| Images. | Deployment | Calls | Sum |
|---|---:|---:|---:|
| PoolLeanOps | 768 646 | 3 160 676 | 3 929 322 |
| PoolAuto | 774 054 | 3 161 089 | 3 935 143 |
| PoolMinimax | 796 549 | 3 155 199 | 3 951 748 |
| solar-deploy | 790 505 | 3 171 956 | 3 962 461 |
| solar-calls | 837 430 | 3 164 911 | 4 002 341 |
| solc-deploy | 1 050 310 | 3 206 851 | 4 257 161 |
| solc-calls | 1 443 161 | 3 206 190 | 4 649 351 |
| lithe-deploy | 977 075 | 3 198 726 | 4 175 801 |

PoolLeanOps saved 33 139 gas by the amount relative to solar-deploy. On calls, PoolMinimax saved 9 712 relative to solar-calls. PoolLeanOps lost solar-calls to 31 from 62 calls, to 193 gas to `quoteY`. Direct token calls are cheaper than solar-deploy, 267 gas is cheaper than Fixed. From one synthetic series, it cannot be concluded that these results will persist with other load distributions.

## Re-checking

From the root of the repository in the [comparison](../README.md) environment, use free paths to build and output Lean. The cycle can be skipped if you have the first three packages.

```sh
for name in PoolAuto PoolMinimax PoolLeanOps; do
  python3 -B scripts/hence_alpha.py build examples/fixed/$name.json .work/$name --engine project --trust native
done
python3 -B scripts/hence_alpha.py build bench/results/project_pool/holdout/PoolLeanOps.json .work/PoolBoth --engine project --trust native
python3 -B bench/project_pool_compilers.py .work --holdout --check --linked .work/PoolBoth --lean .work/PoolHeld.lean
```

[A project with two histories](PoolLeanOps.json) receives the original series for frequency selection. For the additional series, it checks the same images, deployments, request tolerance, key sharing, transitions and precision gas receipts. In `Linked.lean`, these series correspond to `trace0Checked`, `trace0Executed`, `trace1Checked` and `trace1Executed`. The number of unique requests for key verification has grown from 49 to 99 at the pool and from 23 to 79 at the token. The `--linked` flag compares fresh build metadata, both sets of receipts, immutability of images and frequency forecast.

The `--lean` flag separately checks `ProjectReplay.firstFailure` for each of 12 pairs of bytecode on 65 transactions and recalculates the cost table. Verification trusts the `native_decide`. CREATE addresses are set. The model excludes signatures, nonce and fee payments in ETH. Compatibility of DSL for arbitrary inputs from competitors and general resistance to manipulation of reserves from this experiment do not follow.

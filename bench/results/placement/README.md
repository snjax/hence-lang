# Placement of blocks and frequency of Fixed calls

On the history of the three-token pool, the block reshuffle reduced the client by 15 bytes and saved **3 246 gas for deployment**. Ordering the selectors by frequency saved the **5 162 gas for 59 transactions**. For an individual Token, the same order selection gave 2 420 gas per 47 transactions without changing the deployment price.

The frequencies are taken from the measured histories. The result shows the effect of a good prediction at these inputs. With a different call distribution, the order may turn out to be worse. [Measurements and SHA-256 bytecode](gas.tsv) is obtained on Anvil Cancun.

## Pool and three tokens

Basic build uses [MarketCompact](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketCompact.json) settings with `compactPairs` from vendors. All builds assume 50 calls per image. `placed` adds `placeMethods` to both images, `history` also sets `callHistory` separately for client and vendors.

| Option | Pool, byte. | Every Token, byte | 4 deployments | 59 transactions | Totally. |
| --- | ---: | ---: | ---: | ---: | ---: |
| uniform | 995 | 438 | 916 275 | 2 838 663 | 3 754 938 |
| placed | 980 | 438 | 913 029 | 2 838 663 | 3 751 692 |
| history | 980 | 438 | 913 029 | 2 833 501 | 3 746 530 |

The booth alternates trades and liquidity management with direct token calls, including permission revocations, reverts, and full exit from the pool. In 41, the pool entry and 130 token inputs, of which 18 are direct and 112 are nested. Frequencies also include unsuccessful calls. Gas is taken from receipts of external transactions, so enclosed calls are paid once. `eth_call` test reads are excluded from price and frequency.

All three builds matched requests, deployment addresses, results, events, and call sequences, including nested answers and errors. The project is assembled with a strict design length and a joint `Linked.lean` test. Assumptions include correct deployment and activation, local direct token calls, and coverage of used key pairs. [Eight requests.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/LiquidityInterleave.scope.json) covers five permission keys in this history.

## Token separately

[First series](../token_compilers/strict/requests.json) includes seven zero translations. In [second](../token_compilers/mixed/positive.json), their sums are equal to one. The forecast of the share of such transfers is given by the suffix 0 or 20 in percent. The table shows the cheapest forecast for each series selected after the measurement. Both predictions are saved in [gas.tsv](gas.tsv).

| Series | Deployment | Equal-weighted calls | Calls with history | Just a history. |
| --- | ---: | ---: | ---: | ---: |
| strict20 | 196 150 | 1 421 347 | 1 418 927 | 1 615 077 |
| positive0 | 192 904 | 1 478 930 | 1 476 510 | 1 669 414 |

Both series have the same order of calls. The profile contains 18 `transferFrom`, 13 `transfer`, 7 `approve`, 5 `allowance`, 3 `balanceOf` and 1 `totalSupply`. 47 requests account for 110 selector comparisons of less, 22 gas each. The same effect is given by clearly defined `--call-weight` with these frequencies.

For comparison with [pre-measurement](../token_compilers/mixed/totals.tsv), the minimum amount Solar had was 1 619 267 and 1 670 892. The Fixed with the selected profile is cheaper on the 4 190 and 1 478 gas, respectively. On one call, the Fixed is more expensive than the best Solar v56 on the 637 and 702 gas. In this experience, other compilers were not re-started.

All four Token packages pass `certify` and `verify` independent validation without a profile. Let's say the suffix of the constructor's arguments, as in [feed-in](../token_compilers/README.md). Static calls, statuses, data returns, events, residues and permissions are checked. PairScope uses 47 original queries and seven modified queries. A frequency profile is not a substitute for a key split check. All builds use the `--trust native`. The price of gas is measured, there is no formal guarantee of consumption.

## Repetition

From the root of the repository with Lean and Python installed

```sh
python3 -B bench/toolchain.py
python3 -B bench/fixed_placement.py --check
```

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/fixed_placement.py) reassembles all packages in the time folder and compares the entire table. Option `--write` updates only `gas.tsv`.

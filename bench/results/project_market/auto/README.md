# Automatic assembly selection

[MarketAuto](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketAuto.json) and [PoolAuto](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/PoolAuto.json) set the same `"optimization": "auto"` setting. In each project, only the first history influences the choice of code. In the second market history, the same bytes work. In each line, the deployment cost includes the client and all instances of the token.

| History on the Cancun | Transactions | Embedded calls | Deployment | Calls | Totally. |
|---|---:|---:|---:|---:|---:|
| [MarketAuto](gas.tsv) | 63 | 112 | 902 219 | 2 832 936 | 3 735 155 |
| [MarketAuto, other sequence](../holdout/auto/gas.tsv) | 117 | 313 | 902 219 | 5 387 869 | 6 290 088 |
| [PoolAuto](../../project_pool/auto/gas.tsv) | 66 | 67 | 774 162 | 2 693 397 | 3 467 559 |

On [second-hand](../holdout/settings.tsv), the best of seven pre-selected pairs of other compilers spent 6 340 487 gases (Solar, m14-t07). At least on calls from another pair Solar (m08-t13), 5 395 088. MarketAuto won 50 399 on sum and 7 219 on calls. At the same time, in 73 of 117 receipts, it is more expensive than m08-t13. For each of the 30 quotations, `quoteX` spent more gas on 72, for 30 `quoteY` calls, the difference was 61. The remaining losses were on `approve` (8 × 65), `transfer` (3 × 14) and `allowance` (2 × 52).

Compared to the [MarketGuided](../holdout/settings.tsv), deployment costs fell on the 13 186, and calls on the 678 in the first series and on the 3 553 in the second, depending on the number of calls over the lifetime of the project.

For projects with more quotes, see [comparison with `auto-minimax` mode](../minimax/README.md), which reduces the worst cost of choosing a method and requires more gas when deployed.

## Reuse of reads

The compiler checks whether it is possible for several methods to bring the same `STATICCALL` together with the preparation of addresses in a common block. Each method has its own checks before the first reading and its own continuation address. When the next calculation coincides, the variant with general arithmetic is also checked. The estimate includes the cost of deployment and transitions, taking into account the forecast of frequencies. For successful ways, evaluation takes into account all transitions. At an early failure, some of them are missed. The gas in the table above is measured by receipts, including failures.

Compare the `d8049fd0` with the same settings without this conversion (historic build of `148455aa`). The size of the Market executable code was reduced from 959 to 936 bytes. Deployment fell on the 4 970, calls went up on the 182 in the first series and fell on the 437 in the second. In Pool, the size was reduced from 1 361 to 1 348 bytes, deployment fell in price on 2 808, calls went up on 90.

With the last use of the intermediate result, the compiler can pick it up from the top of the stack without the excess `DUP`. The return address and values required by the continuation are retained. Compared to the `a731596e`, this saved two bytes and 432 of gas on the deployment of each project, 90 and 552 of gas on the calls in the Market and 36 histories in the Pool. In the `optimization.client` profile, `shareReads` is responsible for combining reads, and `retireFormula` is responsible for deleting copies in the general formula. Both fields are of type `bool`. In `auto` mode, both conversions are available by default.

## General response to reading

In the token, after calculating the key, `balanceOf`, `totalSupply` and `allowance` can separate the loading code of the value and the return of 32 bytes. The compiler compares the cost of two placements of this block. In the first, it follows the calculation of the key from a pair of addresses. In the second, it follows the most frequent of the other reads. In the first Market history, 69 `balanceOf` calls had two `allowance` calls. The Pool has 41 and 0. In both cases, the compiler selected `balanceOf`. The `balanceOf`’s call became cheaper at the cost of the `PUSH` and `JUMP` (11 gas), and the `allowance` rose in price at the 11. Lean checks the address of the transition to the real `JUMPDEST` image and the cost of the path. Frequency profiles are not required for rechecking bytes.

Relative to `d8049fd0` on two histories Market calls fell on 728 and 2 493 gas, Pool on 442. The size of the token’s executable code (438 bytes) and the cost of deployment have not changed. In the second history of Market, quotes fell on 22 gas each, successful exchanges for 33. In `auto` mode, the choice is enabled by default. When explicitly configured, `compactPairs` and `placeGetters` are used in `optimization.providers` with a frequency forecast.

## Addresses on stack

When the external call address is already under the return address, the `STATICCALL` shared block can immediately take it from the stack. This saves one `DUP` on the call site. If both action and quotation are needed, the compiler can leave the first answer in the freed-up position of the second key. Then you don't need one `SWAP`. After reading it, the action uses the last answer in the testable subtraction. The order of calls and checks remains the same. Comparison of options is included in `auto`. The explicit setting of `optimization.client.borrowTargets` takes `true` or `false`.

Compared to the `bf39ae64`, the Market image shrank from 936 to 930 bytes, the deployment cost decreased by 1 296 gas, calls to the 226 and 866 in two series. Each successful quotation and exchange fell by 9 gases. On the Pool, another order of blocks reduced the image from 1 348 to 1 341 bytes. Deployment has become cheaper on 1 518 gas, calls totaling on 120. Successful exchange fell to 31, but the `seed` call went up to 11, and the successful `removeLiquidity` to 4 or 5.

In the future, [fusion](../../project_pool/README.md) reduced the Pool image to 1 337 bytes. In this history, the deployment fell by another 864 gas, and two successful `addLiquidity` calls to 11 gas each.

## Reproduction

You need [benchmarking](../README.md) to play it, from the root of the repository.

```sh
for name in MarketAuto PoolAuto; do
  python3 -B scripts/hence_alpha.py build examples/fixed/$name.json .work/$name --engine project --trust native
  python3 -B bench/project_auto.py $name .work/$name --check
done
```

The first command verifies the Lean approval for the original specification, images, and attached series. The second repeats the measurements on Anvil, comparing the results, events, child calls and expense for each transaction. `inputs.json` saves image hashes and histories, versions, and frequency forecasts. No series guarantees savings on arbitrary inputs.

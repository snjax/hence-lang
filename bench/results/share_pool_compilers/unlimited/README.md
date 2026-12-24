# When to skip writes for unlimited allowances

On the [57 SharePool requests](../strict/requests.json), the cheapest thing to deploy is an 100 call prediction assembly without the `--skip-unlimited`. The flag removes two maximum limit repeat entries. The 226 gas saving on calls only covers a fraction of the additional 1 728 gas per deployment.

| Forecast | Passage | Byte of execution | Deployment | 57 calls | Totally. |
| ---: | --- | ---: | ---: | ---: | ---: |
| 100 | No. | 1 378 | 397 225 | 2 409 350 | 2 806 575 |
| 100 | Yes. | 1 386 | 398 953 | 2 409 124 | 2 808 077 |
| 100 000 | No. | 2 044 | 540 503 | 2 406 912 | 2 947 415 |
| 100 000 | Yes. | 2 053 | 542 453 | 2 406 714 | 2 949 167 |

## What calls change the cost

Of the nine `transferFrom` calls, 52 and 53 are executed with unlimited allowance. The first one reverts due to lack of shares, the second passes. In [gas-table](gas.tsv), column `allowance` shows the permission at the input pair from the owner and the caller. The serial number is counted from the first request after the pool is created.

* In 100 forecast, both calls save 127 gas, and seven operations with a finite limit go up by 4 each.
* In 100 000 forecast, both save 115 gas. Three early failures from the limit go up by 4, the other four operations with the final limit go up by 5. Both forecasts the price of 48 other requests does not change.

Each [three-reference builds](../profiles/competitors.tsv) has a minimum sum of calls to its compiler in the `strict` series. The Fixed skip in both forecasts is cheaper than the solc `v92` and Lithe `v22` in each call. Relative to Solar `v91` in the 100 forecast, the savings on the two unlimited allowances are 45 and 36 gas. Fixed is more expensive on three early failures on 14 gas and on one `quoteX` on 2 gas. In 100 000 forecast, the savings on the two unlimited allowances are 56 and 45 gas. Three early failures are more expensive than the Solar by 3 gases each. At the total cost of deployment and all requests, both builds with the 100 000 forecast are inferior to the Solar `v86` with its 2 822 235 gas.

## Payback

At the same average query price, we estimate the costs for each image as `deploy + N × calls / 57`. With an equal forecast, the [becomes cheaper](payback.tsv) pass with 436 requests for 100 forecast and with 562 for 100 000. This is respectively 8 and 10 whole series with the same costs. If you choose from all four images according to this assessment, at least 435 calls give `uniform100`, from 436 to 3 393 - `unlimited100`, from 3 394 - `unlimited100000`.

This is an extrapolation of a single series. The cost depends on the percentage of permissions, failures and storage status. In the absence of unlimited allowances on the measured paths, the additional branch does not pay off.

## Reproduction

From the root of the project with the [mainstand](../README.md) environment installed, execute the command

```sh
python3 -B bench/share_pool_unlimited.py --check
```

The [Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/share_pool_unlimited.py) runs the `hence.py certify` for two new builds with `--engine fixed --trust native --optimize --skip-unlimited --allow-constructor-suffix --pair-scope` and equal weight methods. On the Anvil Cancun, it checks for the same queries, observed history hash, constructor conditions, and static calls. The [manifesto](inputs.json) contains images and reports. Certificates refer to supported direct histories after successful creation. Key separation is verified for pairs of these queries. External tokens are set via ABI with assumptions about supported child calls. Gas cost measures Anvil.

Prices for builds without a pass and benchmarks are read from [profile](../profiles/README.md) and [mainline](../README.md), where the commands for counting them are given. `--write` mode only updates the files in this directory.

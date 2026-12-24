# Checking the length of the calldata in the MarketSized Manager

[MarketSized](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketSized.json) includes an `auto-sized` profile. With respect to [MarketStack](../stack/README.md), only client bytes change. Three tokens have the same code. The forecast takes into account the first history along with the calls involved. The second history is played on the same images. Both were known in development.

## Results on Cancun

| Project | Deploy's four-star roles | Calls 1 | Amount 1 | Calls 2 | Amount 2 |
|---|---:|---:|---:|---:|---:|
| MarketStack | 907179 | 2831182 | 3738361 | 5382807 | 6289986 |
| MarketSized | 906315 | 2831010 | 3737325 | 5381487 | 6287802 |
| MarketStackTopic | 892055 | 2832232 | 3724287 | 5389390 | 6281445 |
| MarketMemory | 911067 | 2831441 | 3742508 | 5380554 | 6291621 |
| Solar m08-t13 | 955660 | 2841129 | 3796789 | 5395088 | 6350748 |
| solc m29-t53 | 1549830 | 2869059 | 4418889 | 5471677 | 7021507 |
| Lithe m01-t01 | 1144345 | 2867241 | 4011586 | 5486162 | 6630507 |

The client creation code was reduced from 1095 to 1091 bytes, runtime from 980 to 976. Deployment has become cheaper on 864 gas. Calls fell on 172 gas in [first](gas.tsv) and 1320 in [second](../holdout/sized/gas.tsv). Relatively MarketStack cheaper became 9 of the 63 and 61 of the 117 receipts, taking into account deployment. The rest of the receipts haven't changed.

| Method | Calls in history 1 | Calls in history 2 | Gas to call relative to Stack | Regarding Solar |
|---|---:|---:|---:|---:|
| quoteX | 3 | 30 | −22 | 0 |
| quoteY | 3 | 30 | −22 | −11 |
| totalShares | 2 | 0 | −20 | −17 |

In [method comparison](by_method.tsv), each external compiler for each history has one pair of images with a minimum sum of call gas. For the first history, the Cartesian product of client and token variants is considered, for the second [pre-selected pairs](../entry/README.md). Compared to the Solar, the price coincided in 7 and 33 receipts, respectively (`quoteX` and `transfer`), in other cases the MarketSized is cheaper. Among these receipts, the selected solc and Lithe have all the values above. The result is limited by these scenarios. In particular, [direct requests to the token](../stack/README.md) includes individual cases of `transferFrom`, where the same token is more expensive than Solar.

When choosing between profiles, the share of deployment costs is important. MarketStackTopic is worth less than MarketSized on 13038 and 6357 gas, respectively. For an already deployed project in the second history, MarketMemory calls are cheaper on 933 gas.

## How the compiler chooses the option

When reading the first four bytes, EVM complements the short input with zeros. A selector with zero at the end may match that input. The method with arguments already has a check of the minimum size of the entire tuple. [Optimizer](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/fixed_sized.py) tries to steer the branch straight to this check. For methods without arguments, a separate four-byte check is maintained. Lean checks the transition to the actual address, the length check code, the zero value condition, and the exact price of each branch.

Free bytes allow you to try tables on the older and younger five bits without collisions. In addition, the compiler tries to use one word return code for both simple reading from the repository and for existing transitions from other methods. The estimate takes into account two gases for an additional JUMPDEST and a replacement for MSIZE for PUSH1. The option is allowed if the estimated price of the deployment and each correct input does not exceed the original. The [Routes](routing.tsv) shows that the price of choosing the `quoteY` and `totalShares` has dropped from the 79 to the 57 gas. The `quoteX` saves 22 gas on its length.

Rejecting incorrect input is sometimes more expensive. In the test, `0x11` is supplemented to the `0x11000000` selector. With the same routing, the failure costs 7 more gas, as it now passes through a test costing 29 gas instead of 22. The test also checks for empty input for zero selector without arguments, all truncations of correct calls, non-zero value and swapping bytes of checks. A separate DSL Feed contract contains other names and methods with a zero last selector byte.

## Verification and reproduction

Lean in native mode checks MarketSized bytes and the exact gas of both histories, including 112 and 313 nested calls, request tolerance, and storage key sharing. The general theorem in Linked.lean requires successful contract activation, different roles, external creators, correct role binding, query acceptance, and key sharing. Gas is compared on Anvil receipts to Cancun. The target version of the Lithe compiler is Prague.

In [comparison](../README.md), execute from the root of the project.

```sh
python3 -B scripts/hence_alpha.py build examples/fixed/MarketSized.json .work/MarketSized --engine project --trust native
python3 -B scripts/hence_alpha.py verify examples/fixed/MarketSized.json .work/MarketSized --engine project --trust native
python3 -B bench/project_auto.py MarketSized .work/MarketSized --check
base=bench/results/project_market/sized
python3 -B bench/project_methods.py --sized | diff "$base/by_method.tsv" -
python3 -B bench/project_entry.py MarketSized .work/MarketSized | diff "$base/routing.tsv" -
PATH="$PWD/.work/bench:$PATH" FIXED_LEAN=1 FIXED_ANVIL=1 python3 -B scripts/test_fixed_sized.py
```

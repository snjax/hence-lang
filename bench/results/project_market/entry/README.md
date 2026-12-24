# Method entry costs

[MarketEntry](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketEntry.json) includes `"optimization": "auto-entry"`. Weights are taken from the first history, including nested and rolled back calls. The second series executes the same bytes. Both histories were available in the development of the optimizer.

For the client, the maximum cost from the selector extraction to the end of the length check and CALLVALUE is minimized, and for a miss to a general failure. At the same maximum, deploy and search cost forecast are compared. The header costs 18 gas for the no-argument method and 29 for the rest. With a zero junior selector byte, checking the length of up to four bytes is mandatory and costs another 22 gas. That is why this API can be allowed a second comparison in terms of cells without increasing the maximum in 108 gas. The top index with the direct addresses of transitions is selected. In each chain, the compiler puts the rarest selector within this limit on the last free place. For the token, the average cost is taken into account. At equal frequency, a method with a more expensive header is put earlier. Weights and search order are not prerequisites of proof.

## Cancun

| Image | Deploy's four-star roles | Calls of the first series | Sum | Calls of the second series | Sum |
|---|---:|---:|---:|---:|---:|
| MarketTopic | 899189 | 2832689 | 3731878 | 5387435 | 6286624 |
| MarketEntry | 914313 | 2831639 | 3745952 | 5380830 | 6295143 |
| Solar m08-t13 | 955660 | 2841129 | 3796789 | 5395088 | 6350748 |
| solc m29-t53 | 1549830 | 2869059 | 4418889 | 5471677 | 7021507 |
| Lithe m01-t01 | 1144345 | 2867241 | 4011586 | 5486162 | 6630507 |

On the shorter series, the [Topic](../topic/README.md) is still cheaper considering the creation. The new client grew from 916 to 986 bytes, the token remained 438 bytes. To reduce the costs of 1050 and 6605 calls, 15124 gas is required to be paid for when it is created. [method-book](by_method.tsv) selects the best sum of calls for each compiler in the [full-length](../frontier/README.md) first series and [measured](../holdout/README.md) second series. The client and token images are fixed for all methods of this series.

[Tracing](routing.tsv) includes top-level frames and child calls, 41+130 and 99+327. The route column sums the gas from PUSH0 before CALLDATALOAD to JUMPI with the match of the selector inclusive. ABI checks can go before or after this section and are not included. lockRead includes PUSH0 TLOAD PUSH1 JUMPI. transientWrites takes into account both PUSH and TSTORE, including opting out of writing in a static context. Expenses are given before gas returns and are already included in receipts.

| Series and image | Searching for a client | Search for a token | Checking lockdown | TSTORE notes with arguments |
|---|---:|---:|---:|---:|
| 1 Topic | 3487 | 6820 | 4715 | 9497 |
| 1 Entry | 2447 | 6820 | 4715 | 9497 |
| 1 Solar | 3102 | 8949 | 4715 | 9497 |
| 2 Topic | 12881 | 14509 | 11385 | 16991 |
| 2 Entry | 6303 | 14487 | 11385 | 16991 |
| 2 Solar | 6666 | 21007 | 11385 | 16991 |

Both quotes are now cheaper than Solar on 14 and 25 gas per receipt. On the first series, Entry is more expensive than Solar in 18 from 63 receipts, on the second in 13 from 117. Approval 43 of 62 has extra units of gas for the search, allowance 22 of 30. On transfer search is equal, but the receipt is more expensive on 14. On totalShares search is more expensive on 13, receipt on 3. Direct approve is more expensive than Lithe on 18. There are no separate solc losses in these series.

## Verification

In the [baseline](../README.md) environment from the root of the project

```sh
python3 -B scripts/hence_alpha.py build examples/fixed/MarketEntry.json .work/MarketEntry --engine project --trust native
python3 -B bench/project_auto.py MarketEntry .work/MarketEntry --check
python3 -B bench/project_methods.py --entry | diff bench/results/project_market/entry/by_method.tsv -
python3 -B bench/project_entry.py MarketEntry .work/MarketEntry | diff bench/results/project_market/entry/routing.tsv -
python3 -B bench/project_entry.py MarketTopic .work/MarketTopic
```

The last command needs an [Topic assembly](../topic/README.md). The tracer reassembles the Solar and checks each receipt against the stored data. Lean in native mode checks the delivery of two Entry images and the exact gas of the two end series. For the general theorem, Linked.lean’s conditions for deploying, activating, localizing direct inputs, covering and splitting keys are retained. Diagnosis of individual instructions and comparison of other images are performed separately from this theorem.

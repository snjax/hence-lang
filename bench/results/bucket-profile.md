# Configuring selector tables by call frequency

The comparison starts with [compaction](bucket-tail.md) and retains all the positions of the method bodies. On the Anvil Cancun, the deployment price remained the same. Call costs dropped by 88 gas in Market history and by 308 in both ThreePool histories. [Picture.](bucket-profile.json) contains bytecode hashes, index selection, number of inputs, and changes in method conversion costs.

| History. | byte | gas | Number of transactions | Gas calls before the after | Saving on success | Savings on rejections | Cheaper/more expensive |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Market | 3188 | 742300 | 163 | 5764968 → 5764880 | 22 | 66 | 14 / 10 |
| ThreePool, historical tokens | 8553 | 2125867 | 34 | 2265820 → 2265512 | 264 | 44 | 14 / 3 |
| ThreePool, project tokens | 8553 | 2125867 | 34 | 2248919 → 2248611 | 264 | 44 | 14 / 3 |

Market has retained the index for the remainder of the division by 31. The order of comparisons in the three groups has changed. For example, `getTokenToEthInputPrice` became cheaper on 22 gas, `ethToTokenSwapInput` on 22 more expensive. In ThreePool, the optimizer moved from the lower five bits of the selector to the higher. Six `exchange` calls saved 22 gas, one `get_dy_underlying` saved 66. Three `commit_new_fee` and `apply_transfer_ownership` calls have increased in price for 66 gas.

## Methods

Optional `backend.bucket.tune` receives the finished image with a lock and aligned table, transition addresses, empty input handler address or `None`, index mode and frequency of four-byte selectors. Short inputs are supplemented on the right with zero bytes as in `CALLDATALOAD`. For the zero-lower byte method, you need a length test start address. The default dispatcher hasn't changed.

The pass looks at 34 index mode and organizes comparisons in each frequency decreasing group. Unknown selectors are counted at the price of a complete search of the corresponding group. Filters limit the maximum chain length, prefix size, and number of non-zero bytes. The free space in front of the bodies is filled with zero bytes. At the same price of calls, the option with a smaller number of non-zero bytes receives preference.

The same histories are used for selection and verification. The result depends on the load. The price is measured by `gasUsed` receipts, including entry and base transaction value. Market shows the price of creating one exchange. The profile included 189 entries to both exchanges, taking into account the enclosed calls. The two factory setup transactions are accounted for separately in JSON, with the total price remaining at 137450. Six service transactions to tokens are excluded. The ThreePool has the price of creating the pool itself. On the tokens of the project, a mode selected with historical tokens was reused.

For each transaction, results, logs, status, enclosed calls, and price changes are verified by the sum of all inputs. Lean checks `IR.GatedBucket.check` on full bytes and rejects group address swapping. Separately, the cost of `IR.GatedBucket.cost` for the observed selectors, the reshuffling of selector and address pairs, the preservation of the empty input handler and the byte match of all code after the table are checked. Verification trusts the `native_decide`. The full protocol certificate for these images was not reissued.

## Reproduction

From the root of the project with Lean installed and `python3 bench/toolchain.py` tools run

```sh
python3 -B scripts/test_bucket_profile.py
python3 -B bench/bucket_profile.py --check
```

The first test checks the selection with a complete search of orders and modes on nine small tables. The second re-measures both versions of real contracts on a fixed Anvil 1.4.4+05794498 and performs Lean checks.

# Alignment of tables Market and ThreePool

The Python `compact_tail=True` parameter of `market.link_runtime` and `three_pool.runtime` changes the physical order of selector groups. In ThreePool, the compact layout is enabled by default. In Market, it is explicitly included. To reproduce the previous order, both functions take `compact_tail=False`. In the picture, the `default` key indicates the previous order, `compact` is compact. [Picture.](bucket-tail.json) contains SHA-256 four images, the deployment price and sums on calls.

| History. | Byte to the after | Gas Creation Before and After | Savings | Calls | Gas calls in both variants |
| --- | ---: | ---: | ---: | ---: | ---: |
| Market | 3190 → 3188 | 742708 → 742300 | 408 | 163 | 5764968 |
| ThreePool, historical tokens | 8555 → 8553 | 2126311 → 2125867 | 444 | 34 | 2265820 |
| ThreePool, project tokens | 8555 → 8553 | 2126311 → 2125867 | 444 | 34 | 2248919 |

`gasUsed` receipts on Cancun are measured, including the base transaction price and input data. In line Market, the price of one exchange is indicated, two exchanges are created at the same price. The amount covers direct calls from both exchanges, including rejections. The test additionally compares eight transactions to the tokens. In the ThreePool lines, the price of the pool itself is indicated without creating three coins and a liquidity token.

A group of `n` comparisons occupies `4 + 11n` bytes. The beginning of each group is aligned with four bytes. After the last group, alignment is not required. The builder transfers to the end of the group, which will be able to remove the maximum filling, and checks that the address of the beginning is placed in bytes in units of alignment. The sequence of comparisons of each selector is maintained. In both programs, two bytes are removed. The final creation price is also influenced by bytes of moved addresses in the code.

## Reproduction

From the root of the project with Lean installed and `python3 bench/toolchain.py` tools run

```sh
python3 -B scripts/test_bucket_tail.py
python3 -B bench/bucket_tail.py --check
```

The first test compares the size to a complete brute force permutation on the 510 synthetic tables. The second collects both variants from the same sources and runs Anvil 1.4.4+05794498 checks from the toolkit. Both histories compare the results, events, attached calls, status and gas of each transaction. Existing [Market](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/v1_market.py) and [ThreePool](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/three_pool_runtime.py) scenarios are used.

The Anvil version is significant in comparison to the [A snapshot of ThreePool's historic calls](history/three-pool-runtime.json). When launched with the system Anvil 1.8.1, the same `same_index_revert` and `overflow_revert` failures cost 22270 and 23110 gas. On the fixed version, we get 21804 and 22165 gases, respectively. The difference between 1411 gas and the historical series is not included in the savings from the layout.

Lean, through `native_decide`, checks `IR.GatedBucket.check` for each table on the full image and rejects the change of the address of the non-empty group to zero. Here, native Lean computations are entrusted. The check covers the lock dispatcher, selectors and transition points. For the compact Market, the full certificate is not verified by this test.

### Verification of ThreePool

```sh
python3 -B backend/three_pool.py --legacy-tail
python3 -B backend/three_pool.py --check
python3 -B scripts/test_three_pool_compact.py
```

The first command shows the dimensions of the old layout, the second checks the match of the standard generation with the Lean files. To compare the two layouts, the third test in an isolated copy reassembles the previous table and makes sure that checking the current profile rejects it. It then restores the compact version, checks the hashes of both runtime with the snapshot, and starts exporting the package via `verify_three_pool.py --export --link-peers`. The selected `ThreePool.hence`, bytes of creation and execution, the image of LP and the image of the three tokens in `ThreePool.Linked` are checked.

In the report of the final theorem, the `Remote.networkChecks` test uses `native_decide`. By default, the Lean kernel checks the four image equalitys. With the `--native-images` option, the test allows and reconciles four additional native tests. [Boundaries of the certificate](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/ThreePool.md) stays the same.

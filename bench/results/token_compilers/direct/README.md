# Direct entry in Token

Comparing [p03](../sweep/README.md) to the same profile and `--direct-entry` flag. In both cases, the optimizer obtained method frequencies from the same [47 requests](../strict/requests.json) on which the gas was measured, and the 20% prediction of zero-sum transfers.

| Anvil Cancun | p03 | Direct entry | Savings |
| --- | ---: | ---: | ---: |
| Bytes of creation code | 543 | 536 | 7 |
| Executable bytes | 499 | 492 | 7 |
| Deployment | 206 046 | 204 534 | 1 512 |
| 47 calls | 1 424 855 | 1 419 473 | 5 382 |
| Totally. | 1 630 901 | 1 624 007 | 6 894 |

Savings per call were 115 gas in 46 cases and 92 in `transferFrom.allEqual` cases.

[Receipts for each call](gas.tsv) takes into account the cost of the transaction itself. Verification compares status, outcome and events, checks the state after each operation and behavior at STATICCALL. Additional checks of ABI and the constructor are not included in the amount.

Both packages pass `hence.py certify` and `hence.py verify` with `--trust native`. Both check the splitting of keys for pairs from the request list. In this series, the token is called directly. A token without external calls can also be used as [pooler](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/README.md#pool-and-two-tokens-from-dsl). In the second case, Lean deduces the freedom of locking from the pool call history. The costs of calls through the pool are not included in the table. By default, the entry remains with a lock check.

## Reproduction

```sh
python3 -B bench/token_direct.py --check
```

The script reassembles both packages, compares the set of queries and results with a strict series, and compares gas and [artifact hashes](inputs.json).

# Flash loans with arbitrary borrower allowances

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/flash_allowance.py) creates a borrower with a given permission ERC-20, transfers the funds to the lender and the borrower, then sends out loan requests. All amounts are specified in the minimum units of the token. Running from the root of the repository requires Lean from `lean-toolchain` and [fixture](toolchain.py) to `.work/bench`.

```sh
python3 bench/flash_allowance.py
python3 bench/flash_allowance.py --checked
python3 bench/flash_allowance.py --checked 31 100 5 31 10 19 1
```

The first three numbers define the allowance, the balance of the lender and the balance of the borrower. The following numbers indicate the amount of loans. All arguments are in the `uint256` range. The sum of the initial balances is limited to the emission of 10²⁴. The `2^256 - 1` allowance is retained on successful payment. The final permit is reduced by the amount of the loan and the fee `1 + floor(amount / 1000)`. In case of revert, both balances, permission and fee counter remain the same.

Without numerical arguments, the booth checks nine scenarios with 28 queries. These include zero allowance, principal-only permission, lack of fee funds, final allowance per unit below the maximum, unlimited allowance, 1000 browsing, and no-query history. [packet-like](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/flash/allowance.json) has 3000 and 1999 loans. After seven requests from the lender 4006, the borrower 1, the permission is exhausted, the amount of fees 6.

## What's being tested

A typical launch takes bytes and expected receipts from [assembler](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/allowance.py), and addresses, dependency bytes, messages, and gas budgets from [Lean](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Flash/Allowance/Anvil.lean). The `--checked` flag further checks each `Allowance.certify` specialization in the Lean and repeats the check through the `leanchecker`. The certificate links the exact creation code, the borrower’s runtime, and the creation cost to the status and four values after each request. [replay theorem](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Flash/Allowance/Replay.lean) reads these values from storage after execution of bytecode on canonical calls with a budget of 165000 gas in excess of the base transaction costs.

The booth runs on Anvil 1.4.4 in Cancun without an access list. The lender and token pass the real deploy. The booth then sets their code at 256 and 30 addresses and transfers the slot release of the token. These two addresses are in the profile. The borrower is created by a separate transaction with nonce 2 at the calculated address. The constructor calls `approve` to the token. The stand compares the answer, gas and event `Approval`. After two translations and each query, it compares reading on ABI and physical slots. For loans, returns, events, and attachments are also checked, including a revert to read `feesPaid()` inside `onFlash`.

## gas

The new image occupies 208 bytes, including 32 bytes of the argument. The code of the installed borrower occupies the previous 122 bytes. [Formula Lean](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Flash/Allowance/Cost.lean) takes into account transaction data, code execution and placement. For zero, the flow rate is 87287, for a positive allowance it is `107187 + 12 × nonzero argument bytes`.

| Permission | gas | Contained gas approved |
|---|---:|---:|
| 0 | 87287 | 4268 |
| 1, 31 or 256 | 107199 | 24168 |
| 5005 or 2¹²⁸ + 1 | 107211 | 24168 |
| 2²⁵⁶ - 2 or 2²⁵⁶ - 1 | 107571 | 24168 |

At 31 allowance, 180 costs more gas than the previous [fixed-builder](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/flash_grant.py). The costs of individual loans in field `loanGas` measures Anvil on full receipts, including transaction costs and gas returns. The certificate guarantees the result with a given budget, the exact values of `loanGas` are not included in it.

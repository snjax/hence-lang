# Stable with three ERC-20s

For a single source file with optional CREATE and deployment limits, see
[deploying a pool from one file](projects/Guide.md).

[FullStable.hence](projects/FullStable.hence) declares the curve, the reserve and accrued fee on each coin, one initial allocation of shares, six swaps and three views. The pool normalizes token amounts with factors 1, 10¹² and 10¹². It uses `min ?` and `max ?` to specify the price, fees and payout. Lean checks the translation against the [expanded model](../../Hence/DSL/Contracts/Stable.lean). This example excludes liquidity withdrawals, re-deposits, parameter changes and external oracles.

## Prove a rule before compiling

Can a trader swap A for B, B for C and C for more A? Run `hence demo arbitrage` to check [NoArbitrage.lean](NoArbitrage.lean) against the Stable model alone. The [walkthrough](../../docs/no-arbitrage.md) explains why every nonempty sequence of swaps costs traders at least one base unit of some token in aggregate, including when the fee rounds to zero.

## How to Collect and Check

From the root of the project, execute

```sh
sender=0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
python3 scripts/link_stable.py --sender "$sender" --nonce 0 --out .work/LinkedStable
python3 scripts/link_stable.py --sender "$sender" --nonce 0 --check .work/LinkedStable
python3 bench/linked_stable.py .work/LinkedStable
```

The first Python command calculates four addresses for consecutive creations, links them to a single `Stable.bind` definition, and builds proofs. The second receives the addresses again and checks the transferred files in a separate directory. The sender’s address and initial nonce are set by the receiver. Lean files from the package are used for comparison only. The third command is designed for the specified address and nonce zero. It runs an Anvil local area network with Cancun rules.

The package includes `link.hence`, ABI of three images, creation and execution programs, Lean-project and `manifest.json`. The `token` image is used for A, the `six` image is used by two independent contracts B and C. B and C have the same name, symbol and six decimal places. Their addresses, balances and permissions are independent. For A, the accuracy is 18. The initial issue of each coin is 10²⁴ of its own minimum units.

| nonce | Contract | Gas creation without access list in this example |
| --- | --- | ---: |
| 0 | A | 231713 |
| 1 | B | 231665 |
| 2 | C | 231665 |
| 3 | pool | 457779 |

## What the proof says

* [delivered](../../scripts/StableLink.lean.in) captures four addresses, six byte arrays, the accuracy of tokens, the cost of creating a pool, and the implementation of specifications.
* [sequential](../../scripts/StableCreate.lean.in) connects the calculation of four addresses with the execution of constructors and the history of calls. The `applicable` terms list budgets, allowable goals, a limit on the caller when directly accessing the token, and a computable key sharing verification for that history. Proof involves free space for contracts and successive successful creation transactions from a given sender. Verifying signatures, including transactions in a block, and interfering with third-party programs between creations lie outside the boundaries of the model.
* [LossOnTrade](../../Hence/Stable/CycleVolume.lean) reads from logs. On each continuous fragment with at least one exchange, traders pay more than they receive in at least one coin. The result states nothing about the course of the external oracle or the outcome of each individual user relative to the real model.

To replay just this deployment, run `python3 scripts/check_linked.py --linked --only Stable`. The [linked research archive](Link.md#five-deployment-profiles) bundles the deployment and its proof dependencies at the [historical benchmark revision](../../bench/README.md#reproduce-the-historical-inputs).

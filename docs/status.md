# Alpha.3 coverage and gas costs

Use Hence Alpha.3 to check a proposed implementation against an approved specification. Start with a local contract, then choose a profile that covers the calls, storage and deployment assumptions your protocol needs. The verifier models a subset of the Cancun EVM. A certificate for a model does not certify a live deployment.

## Verify a contract

After [installing Hence](index.md#install-hence) and copying the examples, run these commands with a fresh output directory.

```sh
src=examples/static/Limits.hence
hence build "$src" .work/Limits --qualify
hence verify "$src" .work/Limits --qualify
```

[Limits](../examples/static/Limits.hence) caps reservations at 10,000. The compiler must implement the cap, including rejection when a request exceeds the available balance. Read the [conformance record](conformance.md#reading-an-auto-conformance-record) for the creation and runtime hashes, gas conditions and evidence that each method can succeed. Supply the source you reviewed independently of the package.

## Coverage

| Choose | Use it for | Check before relying on the result |
|---|---|---|
| [Auto](cli.md#inspect-and-build) | Local state, address balances, arithmetic, events and typed errors | `--qualify` adds gas bounds and one successful path per method. The history theorem covers direct calls after successful installation. |
| [Account book](fixed.md#building-the-token-from-a-specification) | The default build of `Token.hence` | Conservation of supply and correct use of allowances are separate claims. Full allowance histories require coverage and separation of the accessed keys. |
| [Indexed Auto](cli.md#check-an-indexed-token) | The same token with a collision-free allowance layout | Each new spender receiving a positive grant takes a permanent ID. Exhaustion can reject a new grant. |
| [Fixed](fixed.md#external-calls-and-trust) and [linked projects](network.md) | Lean contracts, external reads and payments | Check the installed peers, entry policy and state assumptions. A successful ABI response alone cannot establish payment. |
| [Pool](../examples/pools/projects/Guide.md) | Single-file V1, Liquidity and Stable projects | The compiler supports specific formulas and deployment shapes. The [Stable property](no-arbitrage.md) bounds aggregate committed swaps. |

### Specialized profiles

The [multi-file engines](../scripts/hence.md#multi-file-protocols) have separate certificates. Market covers 34 named exchange methods and ETH reception. `market-factory` adds creation and registration. The default ThreePool specification has 38 pool methods. The [second indexed swap test](../scripts/test_three_pool_exchanges.py) certifies a 39-method variant. `three-pool-linked` also checks the LP token and three asset instances. Review the required addresses, initial states, code images and key separation for each linked claim.

A journal can demonstrate that each pool entry succeeded at least once. It does not establish every possible interaction with external contracts or equivalence to the historical Uniswap V1 and Curve deployments. [Flash loans](flash-policy.md#what-the-proof-covers), [library placement](../scripts/hence.md#inline-and-linked-prices) and [upgrades](../scripts/hence.md#upgrades-without-data-migration) also have specific proof obligations.

## Gas on Anvil Cancun

The [benchmark tables](gas.md#independent-gas-targets) compare deployment and total call gas separately against solc, Solar and Lithe. They split successful calls from reverts and link the individual receipts. The standalone token uses the default account book. The pool workload deploys SharePool and two `Token.lean` instances. Neither measures the indexed token.

These figures describe the recorded workloads. To determine a sufficient budget for an Auto method, use [the gas proof](verification.md#gas-and-reachability). A cheap benchmark cannot guarantee that a different request will finish.

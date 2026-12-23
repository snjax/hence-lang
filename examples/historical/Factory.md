# Exchange factory

Profile `market-factory` puts the factory and the [Exchange](Exchange.md) template into one package. In [Factory.hence](Factory.hence), public table `getExchange` links the token to the address of its exchanger. For missing record, including `getExchange(0)`, the original value is zero.

```text
external createExchange(token: address) {
  require token != zero && getExchange(token) == zero
  let pool = atomic deploy Exchange.setup(token)
  getExchange(token) = pool
  return pool
}
```

The factory rejects zero address and re-registration. For a new token, it executes `CREATE` with the built-in Exchange creation code, checks that the code of the created contract is not empty, and calls `setup(token)` without ETH. Only after a successful call with a blank answer does she record and return the address. If the factory reverts, the creation of an exchanger is canceled.

## Assembly and inspection

You're going to need Python 3.11+ and [Lean with Lake](../../lean-toolchain). Run commands from the root of the repository. Specify a new directory for `build`.

```sh
hence explain examples/historical --engine market-factory --trust native
hence build examples/historical .work/Factory --engine market-factory --trust native
hence verify examples/historical .work/Factory --engine market-factory --trust native
```

`explain` shows the methods of both contracts. For `verify`, pass independently selected source [Factory.hence](Factory.hence), [Exchange.hence](Exchange.hence), [ExchangeActions.hence](ExchangeActions.hence), and [LiquidityToken.hence](LiquidityToken.hence) in one directory. [Checker](../../scripts/verify_atomic_factory.py) builds a statement on these texts and bytes from the package. It runs a local Lean check and checks the contents of the package, including `Certificate.lean` and `Certificate.lean.trust.json`. In `--trust native` mode, the trusted computing base includes native Lean computations. Field `trust.additional` lists the statements thus accepted.

| Contract | ABI | Creation code | Code of execution |
|---|---|---|---|
| Factory | `abi.json` | `creation.hex` | `runtime.hex` |
| Exchange | `exchange.abi.json` | `exchange.creation.hex` | `exchange.runtime.hex` |

You can [rename the creation method](../../scripts/test_factory_variants.py), its parameter and the local variable. The compiler recomputes its selector. The exchange calls `getExchange(address)` on the first deposit and when it locates a second pool, so that name is fixed. The [factory parser](../../Hence/DSL/AtomicFactorySource.lean) requires atomic deployment and a compatible `setup(address)`.

### Change the swap fee

The factory embeds the exchange creation code. Changing the fee in [Exchange.hence](Exchange.hence) therefore changes both runtimes. Keep the same multiplier in the exact-input and exact-output quotes. The compiler reads both directions and the payment guards from the model. It rebuilds the exchange and checks [equivalence](../../Hence/Market/Equivalent.lean) against the selected sources before certifying the factory.

```bash
hist=examples/historical
project=$(mktemp -d)
cp "$hist"/{Factory,Exchange,ExchangeActions,LiquidityToken}.hence "$project/"
sed 's/997/998/g' "$hist/Exchange.hence" > "$project/Exchange.hence"
flags=(--engine market-factory --trust native --requests "$hist/Factory.requests.json")
hence build "$project" "$project/result" "${flags[@]}"
hence verify "$project" "$project/result" "${flags[@]}"
```

The [same eight requests](Factory.requests.json) end with two trades through both pools. Read the last two outputs in `replay.selected.execution`. A successful first trade changes the reserves for the second.

| Fee | First trade | Second trade |
|---|---:|---:|
| 0.3% | Revert | 198,801,205,980,194 |
| 0.2% | 199,200,203,992,177 | 199,199,010,789,305 |

The values are base units of the output token. The original source cannot verify the edited package. The [regression test](../../scripts/test_factory_requests.py) calculates both quotes independently with integer division and checks the package again after moving it.

## What the certificate guarantees

The `scope` field contains `Market.ModelDelivery+AtomicFactory.AllCreates+FactoryHistory.Supports`. Even without `--history` (`transactions: 0`), Lean checks the [factory model](../../Hence/IR/Auto/AtomicFactory.lean) against the packaged bytecode.

* If a verified factory code is installed at an address outside the precompilation, [check-in](../../Hence/IR/Auto/FactoryEntry.lean) covers arbitrary data and the gas budget. Both methods require an `msg.value = 0`, a full selector, and an 32-byte word with an address that has the senior 96 bits zeroed. Extra bytes are allowed at the end. An input error results in an empty `REVERT` or exhaustion of the gas. Check the table reading and revert at re-registration.
* For free recording, [AllCreates](../../Hence/IR/Auto/FactoryRun.lean) links the execution of a factory frame to the calculation of the result at any gas budget. Static mode, depth limit, nonce limitation and address collisions are taken into account. The general formula uses the actual execution of the child call.
* [Rule for setup](../../Hence/Registry/SetupAdapter.lean) gives an accurate child call result at an acceptable `CREATE`. Addresses of the factory and token must be non-zero, the address of the exchanger must be outside of precompilation. Slot 0 of the transient storage of the exchanger must contain zero. A successful `setup` does not make any nested calls. With two cold keys, it consumes 44 496 units of gas inside the frame, with one heated 42 496 key, with two heated 40 496. With a smaller budget, it runs out of gas. Even after a successful `setup`, the factory may not have enough gas to record or return a response.
* [FactoryLink.Refines](../../Hence/IR/Auto/FactoryLink.lean) associates the registration with [transition DSL](../../Hence/DSL/AtomicFactory.lean) to call the factory to its own storage (`owner = codeAt`) if the recording is free and the conditions for `setup` are met with `CREATE`. If you refuse, the initial state of the frame is maintained. If successful, the returned address points to an exchanger with a verified code, nonce 1 and stored token and factory addresses. Check the actual call `setup`, the answer ABI and the match of the final table with the model in all keys.

### From deployment to trades

Every [factory certificate](../../Hence/Market/FactoryHistory.lean) includes two theorems. `FactoryHistory.SupportsStart` covers the first two steps below, before the trader addresses and requests are known. `FactoryHistory.Supports` includes the third step. Each check receives the ledger returned by the previous one.

1. [FactoryStart](../../Hence/IR/Auto/FactoryStart.lean) checks the deployment receipts of one or more Hence tokens and the factory, in that order. One creator starts at nonce zero. Constructors take no arguments or ETH. The opening balances are inputs. The token implementation establishes balances and allowances over all keys.
2. [FactorySeries](../../Hence/IR/Auto/FactorySeries.lean) checks a sequence of successful registrations. The token and pool addresses must be distinct within their respective lists. The factory installs the selected pool image and initializes the token, factory, metadata, zero supply, zero balances and zero allowances. Later registrations preserve these initializations. The registry, factory balance and creation nonce are tracked throughout.
3. [Book](../../Hence/Market/Book.lean) validates subsequent requests at the tokens and pools. The factory can service nested lookups. More registrations require a new deployment prefix. For every continuation accepted from this state with the same participant set, Lean relates the journal to the pool models and accounts for the tracked token cells.

To verify publication alone in Lean, pass a `FactoryHistory.Start` to `acceptsStart`. A successful check gives `Started`, which includes the deployment ledger, publication ledger and `FactoryHistory.Progress`. No trading journal or participant set is required. From that ledger, `Progress.journal` applies to every later choice of participants and requests that passes `Book.ready` and `Book.check`. The CLI option `--requests` still requires at least one trading request.

Use `Book.preflight` or `Book.budgeted` for free or paid local calls. For a mixed workload, [Next.checkCovered](../../Hence/Market/NextSeries.lean) checks participants through the last nested call and yields the joint audit. It takes no observed receipts. The check may execute complete frames and can reject executable workloads.

When a trading list is supplied, `Book.check` also runs that journal and checks all reached frames, including children that revert. The trading result uses the [Exchange assumptions](Exchange.md#all-34-methods-and-eth-reception), including key separation and the linked token models. Native evaluation is trusted.

Run `python3 -B scripts/test_market_factory_history.py` to verify deployment of two tokens and publication of two pools before choosing trades, then verify ten trading requests on a private Cancun chain. The regression also checks the raw receipts, gas and balances against Anvil. The optional `--history` input below covers factory transactions only.

### Supply inputs without receipts

Use `--requests` for a single proof covering all three stages. Start with [Factory.requests.json](Factory.requests.json). The [CLI example](../../scripts/hence.md#verify-a-factory-deployment-and-the-first-trades) shows the short run.

| Field | What to supply |
|---|---|
| `balances` | Opening ETH balances in wei, indexed by lowercase addresses. Include the deployment accounts with zero for empty accounts. |
| `deployments` | Token deployments followed by the factory. For each, supply `from`, predicted `to`, `gasLimit`, `timestamp`, `gasPrice` and optionally `accessList`. The creator begins at nonce zero. The bytecode comes from the verifier. |
| `registrations` | One or more successful calls to the factory. Use the request fields below with `keep: true` and the predicted `pool`. The asset is decoded from calldata. Lean checks the CREATE destination and the setup call. |
| `requests` | Calls to the deployed tokens and pools. Supply `from`, `to`, `input`, `frameGas`, `timestamp` and `keep`. With `gasPrice`, also allow `value` and `accessList`. Priced calls require `keep: true`. Frame gas excludes the intrinsic charge. |

The two-pool coverage example is included as `Factory.full.json` in `hence examples` from the npm package. From a checkout, generate it and replay it as follows.

```bash
python3 -B scripts/test_factory_requests.py --write .work
args=(--engine market-factory --trust native --requests .work/Factory.full.json --cover)
hence build examples/historical .work/MarketTrades "${args[@]}"
hence verify examples/historical .work/MarketTrades "${args[@]}"
```

[Selected](../../Hence/Market/FactoryJournal.lean) ties the input audit and trading proof to the same factory, creation code, pool runtime and requests. With `--cover`, the verifier also requires a successful committed invocation of each exchange entry. The factory must actually call the newly deployed pool for its `setup` invocation to count. The two pools share the ABI. Look at `coverage.targets` for the direct and nested hits at each address. `transactions` counts registrations and subsequent requests. The deployment count is separate in `replay.selected`.

A valid journal proves the checked executions under the model assumptions. It does not establish that every future transaction will succeed. Changing even the whitespace of the input file requires a new package because the file is pinned by digest.

## Verification of a specific history

For reference sources, [Anvil](../../scripts/test_atomic_factory.py) records the deployment and 25 direct factory calls to Cancun. Seven of them pass an access list, including those with repeatable addresses and keys. When calculating the initial fee, each entry is taken into account. A single entry is enough to warm up the key. The `--compact` flag chooses the same factory layout as the `hence`. Pass the same history file when you assemble and verify it. Its bytes are also included in the package.

```sh
python3 bench/toolchain.py
PATH="$PWD/.work/bench:$PATH" python3 -B scripts/test_atomic_factory.py --compact > .work/Factory.history.json
hence build examples/historical .work/FactoryHistory --engine market-factory --trust native --history .work/Factory.history.json
hence verify examples/historical .work/FactoryHistory --engine market-factory --trust native --history .work/Factory.history.json
```

[History check.](../../Hence/IR/Auto/AtomicFactory.lean) begins with the deployment of a factory with a limit of 1 000 000 gas without the transmission of ETH. The address of the factory is displayed from the address of the sender and nonce 0. Once deployed, the check will specify the sender 10²⁴ wei and nonce 1. The price of gas in the model is zero. Before each request, the next `CREATE` address must be free, with zero balance and nonce. There must be at least one successful registration in the series.

Lean executes bytecode, checks status, returned bytes, gas cost, and `CREATE` and `CALL` attempts, including canceled ones. After each request, it checks the table entries on the keys of the entire series, the code and nonce of the factory and exchangers, as well as the addresses of the token and the factory in the vault of each exchanger. In step `replyOOG`, one unit of gas is missing to return the response. The recording and deployment are cancelled, and `retry` successfully registers the same token. This result refers to the transmitted sequence.

## Gas comparison

[Stand.](../../bench/results/atomic_factory/README.md) compares [66 configurations](../../bench/results/atomic_factory/gas.tsv) to the same Exchange creation and execution code. For each compiler, the build with the lowest amount of five Cancun transactions is selected, taking into account the base transaction costs and calldata. It's deploying a factory, reading an empty record, making, reading a completed record, and refusing to repeat.

| Assembly | Total gas |
|---|---:|
| Hence compact | 1 600 513 |
| Solar 0.3.1 | 1 608 451 |
| solc 0.9.0 | 1 619 738 |
| Lithe 0.7.0 | 1 795 146 |

The best-selling variants of the Solar and solc use the same factory constructor generator as the Hence. From the difference from Solar to 7 938 units of gas, the factory deployment accounts for 7 784. For one exchanger, the best result of Solar is 759 804, Hence is 759 733. The difference is 71 unit of gas.

In [Lithe variant](../../bench/factory/AtomicFactory.lithe.in), the `CREATE` execution has been delayed. The code is collected for Prague and executed on the same Anvil node in Cancun mode. To return the address, this version calculates it in advance and stores a separate creation counter. His recording increases the cost. Measurement characterizes these implementations and the specific load.

# Hence

[Website](https://hence-lang.org/) · [Documentation and npm download](https://hence-lang.org/docs/#install-hence)

Hence is a declarative language for the EVM. Write a machine-readable whitepaper and prove economic properties before any bytecode exists. An AI agent can generate an implementation and run the verifier. Lean checks it against the same specification.

[Quickstart](docs/index.md) · [Prove no profitable round trip](docs/no-arbitrage.md) · [Balancer and PancakeBunny](docs/amm.md) · [Build the website](website/README.md)

**[0.1.0-alpha.3](docs/alpha.md)** · [Tagged downloads](https://github.com/snjax/hence-lang/releases/tag/v0.1.0-alpha.3) · [Language](docs/language.md) · [Development workflow](docs/development.md) · [Reentrancy](docs/reentrancy.md) · [Trust assumptions](docs/trust.md) · [Proof coverage](docs/verification.md) · [Gas benchmarks](docs/gas.md)

This research alpha targets Lean 4.35.0 and a subset of Cancun. It is intended for local experiments. Review the [architecture](ARCHITECTURE.md), [DSL](Hence/DSL/README.md) and [benchmarks](bench/results/README.md) before evaluating the guarantees. Contracts handling real assets need an independent audit.

Alpha.3 can [prove that a token preserves supply](docs/cli.md#check-an-indexed-token) before compilation and reuse that proof on the issued bytecode. Use `--qualify` to check gas bounds and reachability for supported Auto contracts. See the [coverage guide](docs/status.md) and [engineering notes](ALPHA.3.md) for the assumptions behind each result.

For a new contract, start with the [guide](docs/index.md) and the [Core language](docs/core-language.md). The [profiles of the alpha](scripts/hence.md) have examples for the [Auto compiler](examples/auto/README.md), [arithmetic](examples/checked/README.md), [balances](examples/ledgers/Credits.hence) and [external reads](examples/static/README.md). The historical protocols use specialized generators with the same verification tools.

To estimate audit scope, run `python3 scripts/count_evm.py --details`. It counts executable definitions in [EVM](Hence/EVM) and [World](Hence/World), including [local CREATE](Hence/World/LocalCreate.lean) and [transaction sequences](Hence/World/Series.lean). It reports input and storage validity predicates separately.

Run `python3 scripts/check_evm_closure.py` to compare both lists against the Lean dependencies of [nine entry points and two predicates](scripts/EVMClosure.lean). Shared definitions count once. Add `--details` to print declarations and source locations as JSON. The count excludes proofs, comments, empty lines and Lean directives. An audit must also cover DSL semantics, ABI rules, receipt comparison, certificate statements and the chosen trust mode.

## Quickstart

On Linux x86-64 with glibc 2.27 or later, install Node.js 18+ with npm, tar, gzip and [Elan](https://lean-lang.org/install/). The [npm package](npm/README.md) includes the generator and both solvers. Elan downloads the [pinned Lean and Lake toolchain](lean-toolchain) on first use.

For the prebuilt CLI, use the [npm install command](https://hence-lang.org/docs/#install-hence). To build the CLI from this repository and try the included contract, run

```sh
git clone --branch v0.1.0-alpha.3 https://github.com/snjax/hence-lang.git
cd hence-lang
npm install --global .
hence --version
hence explain examples/auto/Claim.hence
hence build examples/auto/Claim.hence .work/Claim
hence verify examples/auto/Claim.hence .work/Claim
```

For the prebuilt package, [verify its checksum](docs/alpha.md#install-the-tagged-cli) and run `npm install --global --offline --ignore-scripts ./hence-lang-cli-0.1.0-alpha.3.tgz`. Run `hence examples` in a new directory before trying the same commands. The CLI needs no system Python, pip or virtual environment. Python commands elsewhere in this repository are for engine development, benchmarks and specialized tests.

[Claim](examples/auto/Claim.hence) starts with 10,000 units. For a nonzero claim with `pay == true`, `redeem` debits the reserve and emits `Sent` or reverts with `Insufficient(amount)`.

* `explain` lists every method and what can make it revert.
* `build` compiles the contract and proves one theorem about the exact bytes. `.work/Claim` contains creation and runtime bytes, `abi.json`, the source and the hints for the proof.
* `verify` proves the theorem again from the source you approved and the bytes. Even a whitespace change requires a rebuild.

This is Core, the one engine of the beta. Its [trust assumptions](docs/trust.md#core-engine) include native evaluation in Lean, Z3 and cvc5. The [commands](docs/cli.md) and the [language](docs/core-language.md) have pages of their own.

The profiles of alpha.3 remain available with [`--engine alpha`](docs/cli.md#profiles-of-the-alpha) or by name. The examples and tools below belong to them. There, Lean checks the proof in the kernel by default. The [trust flags](scripts/hence.md#solver-trust) permit native evaluation, Z3 or cvc5. With an explicit trust mode, inspect the recorded dependencies in `trust.json` or the adjacent trust report. Use `prove` for [model properties](scripts/hence.md#model-property) and add `--package` to connect supported properties to bytecode calls. The `upgrade` command checks [state compatibility](scripts/hence.md#upgrades-without-data-migration).

## Examples and certificate scope

The [Fixed profile](examples/fixed/README.md) combines the constructor, `view` methods, updates and events in one Lean file. The `fixed` verifier checks the exact creation and runtime bytes against that specification. For [Bounds](examples/fixed/Bounds.lean) you can repeat the check with Z3 and cvc5 and compare queries and programs.

[PoolShares](examples/fixed/README.md#internal-pool-shares) tracks liquidity providers' balances inside the pool. The compiler derives creation and runtime code from nine methods and one invariant. The prover checks the code together with two tokens, initial issuance, rounding and pricing. The [Cancun benchmark](bench/results/pool_shares_compilers/README.md) compares deployment and 34 calls against solc, Solar and Lithe.

[SharePool](examples/fixed/README.md#transferring-shares-with-an-allowance) adds share transfers, allowances and spending on behalf of an owner. Verification covers bytecode and direct call histories for 13 methods. The [rules](examples/fixed/SharePool.rules) link two external ERC-20 tokens to pricing, share issuance and rounding on deposits and withdrawals. The check for key collisions covers selected owner and spender pairs. A [comparison of four profiles](bench/results/share_pool_compilers/profiles/README.md) shows how workload forecasts affect deployment and call costs.

For both share representations, [the compiler can infer rules from the DSL](examples/fixed/README.md#inferring-pool-rules). Lean checks every method with a payment sequence and matches the method list to the bytecode certificate. You can also supply an independent specification to check a particular rate.

Use `--engine project` to [build the pool and its tokens](examples/fixed/README.md#building-a-pool-and-tokens-with-one-command) from a [manifest](examples/fixed/Market.json). One theorem links the bytecode to source and settlement rules. Direct token calls between pool operations are permitted within the checked allowance scope.

The [liquidity example](examples/fixed/README.md#adding-and-withdrawing-liquidity) specifies eight methods. The pool receives preissued shares of a separate ERC-20 token. The `certify` command checks deployment, execution and [rules](examples/fixed/LiquidityMarket.rules) for prices, rounding and limits under assumptions about the three tokens. The [Cancun benchmark](bench/results/liquidity_compilers/README.md) compares 31 calls across Hence, solc, Solar and Lithe.

[Quotes and swaps](examples/fixed/README.md#quotes-and-transactions) share a pricing rule. `certify` checks the bytecode, links both ERC-20 tokens and proves payment rules and gas sufficiency under the stated conditions. The [Cancun benchmark](bench/results/quoted_compilers/README.md) covers deployment and 19 calls.

A [two-token exchange](examples/fixed/README.md#one-transition-for-both-swap-directions) expresses both swap directions as one transition. Under the token linkage assumptions, `link-roles --product` checks the maximum payout against actual balance changes on each successful swap. Use `--distinct` to [check at deployment](examples/fixed/README.md#different-addresses-during-deployment) that the two fields always receive different addresses on success. The [gas benchmark](bench/results/measured_compilers/README.md) covers deployment, four swaps and six failures.

The [PoolMath library](examples/libraries/README.md) shows how to build a shared contract and individual inline fragments from one file. Its certificate covers dispatch, including rejected requests. [Two clients of one formula](examples/libraries/README.md#two-clients-of-the-same-formula) compare inlining with an external call.

The `static` profile supports [ABI checks, explicit assumptions and certified external code](scripts/hence.md#external-reads). In the [three oracle variants](examples/oracle/README.md), one signature describes an incoming call and a request to a price source. The certificate states the selected trust mode.

[Inventory and Warehouse](examples/inventory/README.md) use conservation of a sum to support multiple layouts for the same source. The compiler can store one balance and recover the other from the invariant. Lean links each pair of initcode and runtime to a single specification and checks finite call histories.

To build Exchange or Curve 3pool with `hence`, select a [protocol profile](scripts/hence.md#multi-file-protocols).

[Uniswap V1 Exchange](examples/historical/Exchange.md) covers 34 named methods and `receive`. The [Market certificate](Hence/Market/Delivery.lean) links three DSL files, deployment and the history of supported calls. The [two-pool benchmark](bench/results/v1-market/README.md) measures the same bytecode and documents decoding differences.

Add [`--history`](scripts/hence.md#checking-a-specific-history-of-exchange) to check a specific sequence of Exchange calls from deployment. In the [example](examples/historical/Exchange.history.json), a call attempts to change an allowance without persisting the write. The client then queries the allowance and a quote.

To include ERC-20 verification, [generate a history](scripts/example_market_token.py) with `--certified-token`. The [joint certificate](Hence/Market/TokenHistory.lean) checks the installed token's bytecode and conformance to its DSL on every entry to its storage in that history, including reverted swaps.

The [`market-factory` profile](examples/historical/Factory.md) builds the factory and Exchange together. Lean checks dispatch, exchange creation and `setup`. The `--history` option adds a check of specific registrations and reverts. [Gas measurements](bench/results/atomic_factory/README.md) use the same Exchange template for Hence, Solar, solc and Lithe.

The [market-slices profile](scripts/hence.md#multi-file-protocols) supports [fee changes](Hence/DSL/Exchange/Fee.lean) in both price formulas, changes to conditions in `ExchangeActions.hence` and edits to two [imported modules](Hence/DSL/Exchange/Sources.lean) that preserve their model. It rebuilds bytecode and checks [storage history](Hence/Market/TotalHistory.lean) from deployment. With `--replay`, the [two-pool proof](Hence/Market/Network.lean) links five deployments. Alternating calls require preservation of slots on successful entry from another pool. The [activation proof](Hence/IR/Auto/ServiceActivation.lean) derives the address from sender and nonce and accounts for deployment, payments, rollback and transaction boundaries. Twelve local methods are independent of peer code. Four quotes require [token code checks on entry](Hence/Market/InputCoverage.lean). The [prover](Hence/World/CodeProbe.lean) can compute dynamic targets for a concrete state and request. Symbolic inputs require evidence about reachable code and exclusion of precompiles. For all 35 entry points, the verifier checks exact return bytes and `Program.admits` on success. Share issuance and redemption also check [calculations using actual responses](Hence/Market/LiquidityReturn.lean). The [gas proof](Hence/Market/FrameGas.lean) starts at the first instruction and covers the recorded history, blocked entry and rejected inputs. It includes 12 local methods, [four quotes](Hence/IR/Auto/ServiceQuoteGas.lean), [nine direct swaps](Hence/IR/Auto/ServiceTradeFrame.lean) including `receive()`, [eight routes through another pool](Hence/IR/Auto/ServiceRouteCosts.lean) and [both share operations](Hence/IR/Auto/ServiceLiquidityFrame.lean). Under the [stated conditions](scripts/hence.md#multi-file-protocols), supported execution in a writable frame returns data or performs an empty revert. Gas bounds for unknown external costs can exceed the block limit.

The default [Curve 3pool specification](examples/historical/ThreePool.md) has 38 methods, two [compiled formulas](examples/checked/solvers/README.md) and a separate [LP token](examples/historical/CurveLP.hence). The [lifetime certificate](Hence/ThreePool/Lifetime.lean) covers fresh deployment and sequences of supported direct calls to all 38 methods. It checks dispatch, exact initial storage, method preconditions, failure data and rollback. An [external code certificate](Hence/ThreePool/External.lean) derives the existence of outcomes, including failures, from bytecode checks at the four constructor addresses. The [linked proof](Hence/ThreePool/Linked.lean) checks nested frames, including reverted branches. Each method has a sufficient gas bound. Methods with external calls require a successful DSL prediction and assumptions about installed token contracts. The [39-method variant](scripts/test_three_pool_exchanges.py) adds a second indexed swap. The proofs cover this project's bytes. Equivalence to every historical entry point remains open.

## Pure formulas

```sh
python3 scripts/formula.py examples/ProRata.hence
python3 scripts/verify.py examples/ProRata.hence .work/ProRata
python3 scripts/formula.py examples/ProRata.hence --check
python3 scripts/test_formula.py examples/ProRata.hence .work/ProRata
```

[ProRata](examples/ProRata.hence) contains the entire original specification.

```lean
contract ProRata {
  external pure net(x: UInt, y: UInt) = x * 997 / 1000 + y / 1000
}
```

A verified `.work/ProRata` contains `creation.hex`, `runtime.hex`, `inline.hex`, `abi.json`, `meter.json` and `Certificate.lean`. The intermediate product can exceed 256 bits. The compiler splits the argument into quotient and remainder and proves the exact result for every input. See the [arithmetic lemmas](Hence/Proof/Range.lean) and [instruction selection](Hence/IR/Formula.lean).

The [independent package check](scripts/verify.py) reparses the specification, checks the JSON ABI and compares creation, runtime and inline bytes. It requires a theorem containing those literal bytes and rechecks three modules with `leanchecker`. An independently built `Expected` module uses the source and `meter.json`. The theorem includes the selector, deployment cost, gas for successful and rejected frames, inline gas and required stack space. Frame costs exclude intrinsic transaction costs. Build the Lean modules before verification. Add `--check` to reproduce generator output. Use an isolated environment for untrusted Lean code.

The [inline fragment](Hence/Proof/Library.lean) transforms the stack from `x :: y :: rest` to `bad :: result :: rest`. When `bad != 0`, discard the result and handle the error. The proof checks exact gas, stack capacity and memory preservation starting at the fragment's entry point with arbitrary surrounding bytes. External calls use the regular ABI, installed runtime certificate and call model. Surrounding code costs depend on the call site.

Every pure formula package requires a [substitution theorem](Hence/Proof/Substitution.lean). Both implementations derive a common value or error for every input pair. The external proof checks the ABI, journal, return to the parent and out-of-gas behavior. The inline proof checks the host frame transition and exceptional halt with rollback on insufficient gas. Call traces and remaining gas can differ. Hosts that inspect these observations require an additional proof after substitution.

For `(x + y) / d` with `2 ≤ d < 2^256`, the [calculation](Hence/Proof/Average.lean) handles carry. The `d = 2` case uses AND, XOR, SHR and ADD.

The `scripts/formula.py` profile accepts a pure method with two `UInt` arguments. It supports subtraction and division, including `x / y + y / x`. The [correctness rules](Hence/Proof/Guarded.lean) distinguish evaluation errors from results outside the ABI range. A build fails if no safe plan is found. The [verifier](scripts/verify.py) links the specification to literal source bytes via `DSL.BinarySource.Translation`. The [Auto compiler](examples/auto/README.md) has its own restrictions.

## Contract with a stored number

Use `scripts/cell.py` for [stateful formulas](examples/cells/README.md). [Sample](examples/cells/Sample.hence) stores the average of its current value and a new input. The slot starts at zero. The intermediate sum can require 257 bits.

```lean
contract Sample {
  state total: UInt

  external view read() = total

  external update(y: UInt) {
    let n = (total + y) / 2
    total = n
    return n
  }
}
```

```sh
python3 scripts/cell.py examples/cells/Sample.hence --controls
python3 scripts/verify_cell.py examples/cells/Sample.hence .work/Sample
python3 scripts/cell.py examples/cells/CheckedSum.hence --controls
```

[Sample.lean](Hence/DSL/Examples/Sample.lean) proves a property of the mathematical model. After `k` successful writes, the unrounded average exceeds the stored value by `r / 2^k` for `0 ≤ r < 2^k`. The [spectrum proof](Hence/Proof/Cell/Spectrum.lean) constructs an ABI call sequence for each `r`. In [CheckedSum](examples/cells/CheckedSum.hence) the slot equals the sum of accepted terms. Failures, reads and rejected static writes add nothing.

[Smoother](examples/smoothing/README.md) performs two integer averages and stores `⌊(3·level + sample) / 4⌋`. After `k` successful writes, the tight upper bound on the gap from exact arithmetic is `3·(1 − (3/4)^k)`. Repeated `observe(3)` calls attain the bound for every `k`. The proof includes successful bytecode execution.

Each package proves the [halt type](Hence/Proof/Cell/Strict.lean) with sufficient gas and an exact receipt for any gas budget. [Sum and Mixed](examples/deferred/README.md) handle overflow and division by zero without an explicit `require`. An explicit `require` in `CheckedSum` changes when failure occurs while preserving the cost of a successful write. Run `python3 scripts/check_cells.py` after `lake build` to check `Consequences.lean` for five examples, including histories from deployment and boundary cases. The compiler selects compact dispatch by default. Use `--standard` for general dispatch.

## Number per owner

[SampleAccount](examples/accounts/README.md) writes to `Account(msg.sender)` and can read any address. Build it with `python3 scripts/cell.py examples/accounts/SampleAccount.hence --controls`. The proof covers creation, arbitrary requests, results, all finite direct call histories and a per-owner rounding bound.

A bounded [A* search](scripts/inline.py) selects the evaluation order and stack reuse. Lean checks the result. For `MixedAccount`, the formula body shrank from 18 to 8 bytes and from 54 to 26 gas. When the divisor argument alone proves rejection, the compiler checks it before reading storage. A zero-divisor call uses 77 gas in the EVM frame instead of 2218.

For two implementations of addition, the [migration certificate](examples/accounts/README.md#compatibility-of-the-two-implementations) checks state, valid histories and successful results across code replacement at a call boundary. The [proxy package](examples/accounts/README.md#changing-the-version-on-the-deployed-proxy) links the result to three deployments, admin authorization and execution via `DELEGATECALL`. The first `upgrade()` switches to a certified version. Repeating the call preserves the selection.

For a two-token pool, [generate a certificate for your addresses](examples/pools/Link.md) and check sequential deployment by nonce.

Operational comparisons and measurement limitations are given separately for [migration](bench/Quota.md) and [Flash loans](bench/Flash.md).

## What exactly is verified

| Specification | Bytecode and properties | Scope |
| --- | --- | --- |
| [Auto](examples/auto/README.md) | Deployment, dispatch, handlers, errors and events. [Additional properties](scripts/hence.md#model-property) have separate proofs. | Supported expressions and field layouts only. Proof search can fail. |
| [static](examples/static/README.md) | Client with one or more reads via `STATICCALL`, binding to address and selected verification mode | To conclude a certified contract requires its actual bytes and assumptions about the state |
| [Token](Hence/DSL/Examples/Token.lean) | [Nine methods](Hence/Token/Certified.lean), deployment, events, typed errors, self-transfers and unlimited allowance | Fixed supply of 10²⁴. No permit, mint or burn. |
| [V1](Hence/DSL/Contracts/V1.lean) | [Nine methods](Hence/V1/Certified.lean), [history](Hence/V1/Scope.lean), [reserves, rights and surplus](Hence/V1/Properties.lean) | Two ERC-20 tokens, initial deposit and exact-input or exact-output swaps. Excludes ETH, factory, routing, transferable shares and further liquidity operations. |
| [Stable](Hence/DSL/Contracts/Stable.lean) | [Ten methods](Hence/Stable/Certified.lean), [history](Hence/Stable/Scope.lean), [invariant level](Hence/Stable/Properties.lean) and [reserve coverage](Hence/Stable/Margins.lean) | Three assets, six directions, one initial provider and fixed fees. Excludes withdrawals, administration, fee collection and changes to A. |
| [Quota](Hence/DSL/Examples/Quota.lean) and [QuotaReport](Hence/DSL/Examples/QuotaReport.lean) | [Proxy and migration](Hence/Upgrade/README.md), [rights across unit changes](Hence/Upgrade/Third/Model.lean) and [V3 method bytes](Hence/Upgrade/Third/Extension.lean) | Approved versions and a fixed schema. The [V1 → V2 → V3 history](Hence/Upgrade/Third/Migration.lean) uses two implementations at fixed addresses. |
| [Flash](Hence/DSL/Contracts/Flash.lean) | [Loan with a specific borrower](Hence/Flash/Certified.lean), blocking nested reads, two payments, balances, allowance and four events | For profile 256, 20, 30, the proof covers revert or an exact result. [Success](Hence/Flash/Live.lean) requires 165 000 frame gas and three levels of remaining call depth. |
| [Liquidity](Hence/DSL/Contracts/Liquidity.lean) | [12 methods](Hence/Liquidity/Certified.lean), [statements](Hence/Liquidity/Profile.lean), [deployment and histories](Hence/Liquidity/HistoryWorld.lean), [protection of shares and surplus](Hence/Liquidity/Properties.lean) | Two ERC-20 tokens, deposits and withdrawals for a specified share count, share transfers, four swaps and four views. Excludes the factory, ETH, management fees and LP allowances. |

For Liquidity, `Creation.preflight_sound` links three deployments and a finite sequence of pool and token calls in one world to DSL transitions. The `preflight` check covers addresses, entry gas and storage key separation. Settlement requires two successful token calls. Progress assumes sufficient gas and authorized payments. The failure path can depend on gas. `Creation.independent` compares two checked histories with the same successful pool requests. Returned bytes and final slots for reserves, supply and shares agree. Direct donations can change token balances. The pool excludes them from reserves and cannot spend them. Donations, transaction grouping and revert counts may differ.

The [attribution theorem](Hence/Liquidity/HistoryWorld/Attribution.lean) splits growth in X·Y/S² over any continuously active interval into nonnegative fee and rounding contributions. X and Y are reserves and S is share supply. Requests, receipts and the initial state determine both contributions. Comparing every future trader's outcome with exact arithmetic requires a separate proof.

The [proxy audit](Hence/Upgrade/Third/Audit.lean) reconstructs state from deployment using calls and receipts. It checks the slot map before each entry into implementation code and excludes nested calls. Reverts preserve the accounting journal. Reads and repeated migration attempts are covered.

Run `python3 scripts/liquidity_trace.py examples/liquidity/traders.json --receipts` to build a [history certificate](examples/liquidity/README.md) for 19 calls with 11 nested calls. Lean also checks selected receipt fields and nested requests from JSON.

[Flash](Hence/Flash/README.md) has three borrower constructors with a common runtime. In [FlashAllowance](examples/flash/README.md), the constructor accepts any `uint256` and the proof checks every request, both balances, remaining allowance and fees. `flash_client` starts with zero allowance. `flash_grant` approves 31 during construction. [Flash.Demo.scenario](Hence/Flash/GrantDemo.lean) links three deployments, funding and four loan attempts to final balances 102 and 3, fees of 2, zero allowance and a released lock. The first and last requests revert. A [deployment proof](Hence/Flash/GrantAddress.lean) computes the borrower address from the test sender and nonce 2. The [history](Hence/Flash/AnvilHistory.lean) covers six calls and valid extensions. [Isolation](Hence/Flash/Isolation.lean) covers reverted subtrees too. The [CREATE variant](examples/flash/create.md) derives the lender, token and borrower addresses from three consecutive nonces.

For Stable, [Volume.checkedLifetime](Hence/Stable/CycleVolume.lean) covers four deployments and any contiguous segment of a valid history. If a swap succeeds, traders in aggregate give more than they receive in at least one of the three assets. The proof links volumes decoded from `Exchange` events to actual transfers. Only swaps count. Individual profit and valuation at external market prices remain outside this guarantee.

V1 and Stable have specialized swap profiles with different functionality from historical Uniswap V1 and Curve. The base benchmark uses addresses 256 and 257 for pools and 30, 40 and 50 for tokens. For [V1 and Liquidity](examples/pools/Link.md) and [Stable](examples/pools/Stable.md), you can generate certificates from the sender and first nonce to check actual CREATE addresses. Stable fixes multipliers of 1, 10¹² and 10¹² in the pool specification. The main tables use Token copies with 18 decimals. In a separate profile B and C use 6 decimals. The [history proof](scripts/FixedPool.lean.in) covers deployment of all three tokens and links both token implementations to the pool. The following commands cover this profile and the configurable proxy.

```sh
python3 scripts/fixed.py examples/tokens/StableB.hence --stable
python3 scripts/quota.py build --policy reporting --creator 0x201 --proxy 0x300 --first 0x401 --second 0x402 --out .work/quota
python3 scripts/quota.py verify --policy reporting --creator 0x201 --proxy 0x300 --first 0x401 --second 0x402 --out .work/quota
```

All addresses share the [reference definitions](Hence/DSL/Contracts). The linker generates a `link` declaration and proof for specific bytes. Run `python3 scripts/check_linked.py --linked --anvil` to build, verify and execute V1, Liquidity, Stable, Flash and [upgradeable ERC-20](examples/tokens/README.md#proxy) packages locally. See [research packaging](#research-suite-and-local-packaging) for the requirements of the older linked archive.

## Boundaries of trust

1. The developer approves the [syntax](Hence/DSL/Syntax.lean), expanded terms, [semantics](Hence/DSL/Semantics.lean), ABI and root statements. The specification defines `UInt` fields, simultaneous updates and invariants. [StableTotal](Hence/DSL/Examples/StableTotal.lean) demonstrates a model property independent of EVM execution.
2. [EVM](Hence/EVM) and [World](Hence/World/Execution.lean) define execution. A successful scenario requires a definite interpreter result. Unsupported instructions and call types can leave execution undefined. Equivalence to Ethereum clients remains unproved. The theorems specify frame, journal, gas and deployment conditions. Consensus and user address selection are outside the model.
3. External calls can rely on an ABI, explicit assumptions or a bytecode certificate. In `examples/oracle`, `Quote` checks only the ABI. `Proportional` also assumes a quote formula. `Pricing` [checks deployment and call histories](Hence/Proof/OracleProgram.lean) including the `PoolMath` formula. Pools use Token certificates. Some methods require sufficient gas, depth and authorized payments. The analysis includes failures and rollback. Arbitrary third-party tokens need independent checks.
4. Storage representation requires separation of the keys in use. The [scope check](Hence/Token/PoolScope.lean) covers a particular finite history. It assumes no universal injectivity property of Keccak. Direct token calls cannot impersonate the pool. Invariant levels and reserve coverage alone say nothing about equality with each user's result under exact real arithmetic.
5. In strict mode, the Lean kernel checks proofs with `propext`, `Classical.choice` and `Quot.sound`. Selecting `--trust` adds the [specified dependencies](scripts/hence.md#solver-trust), including for clients of certified external code. Bytecode and proof generators are replaceable with rechecking. Statements, file handling, Lean and the local environment remain trusted. Independently check theorems against deployed bytes for critical use.

The [EVMLean bridge](independent/evmlean/README.md) translates statements about a specific ERC-20 and pure libraries to a second execution model. It also checks Keccak for arbitrary inputs. Coverage for other programs is listed per block. This separate check uses a different Lean version.

## Reproducing the release

For the distributed CLI and the source archive with Claim and Count, follow the [alpha release instructions](docs/alpha.md). The [engineering notes](ALPHA.3.md) list the additional checks for the compiler and the next milestone.

## Research suite and local packaging

For alpha.3, use the [split archive procedure](docs/alpha.md#build-an-archive-from-git) and the [release checks](ALPHA.3.md#release-checks). The published source archive includes verified packages for Claim and Count.

The separate research tools require Git, GNU tar and sha256sum. For [compiler checks in isolation](scripts/hence.md#reproduction-of-compiler-verification), run `python3 scripts/release.py --trusted --compiler-only` with both SMT solvers installed. This checks selected examples and a composite client. Full research packaging, including `--linked`, compares sources against [archived benchmark inputs](bench/README.md). These inputs predate the move to `UInt`. On the alpha.3 sources the offline comparison fails. The following commands document the historical workflow.

Prepare the local cache with `python3 bench/toolchain.py`. Release scripts copy Anvil from `.work/bench` to a temporary directory and check its SHA-256 against `bench/toolchain.py` at the selected commit. Setting `FIXED_ANVIL=1` adds checks for solc, Solar and Lithe. Binaries stay outside the archive. The `--compiler-only` mode skips this cache.

```sh
python3 scripts/check.py
lake env lean --run scripts/ABI.lean
python3 scripts/release.py
```

The first command rebuilds the project, compares generators, substitutes literal bytes into theorems, checks root axioms and examples, and tests an ADD to STOP mutation. Then `leanchecker` rechecks all Hence modules in a separate process. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The export command returns JSON keyed by specification name, with positional ABI parameters.

Release packaging starts from `git archive HEAD` in a fresh directory. Uncommitted changes stay local. On success, `.work/releases` contains an archive and SHA-256 checksum. The archive includes sources, `artifacts/manifest.json`, ABI, bytecode and `SHA256SUMS`. For independent verification, run the next command from a separate trusted checkout with the approved commit and unpacked directory.

```sh
python3 scripts/verify_release.py /path/to/hence-xxxxxxxxxxxx --revision HEAD
```

The verifier checks the file list and sources against that commit, rebuilds it, reruns `scripts/check.py --bundle` and compares every file including benchmark tables. The flag enables token generation for the 18/6/6 profile, module rechecking, the Liquidity history and checks for [stored-number contracts](bench/results/cells.tsv). Older studies in `experiment` provide comparisons outside certificate scope. The script performs no publication or transaction submission.

The `auto` profile supports [bytecode selection for a workload](scripts/hence.md#selecting-bytecode-under-load). In one [measurement](bench/auto.md#choice-of-transaction-history), deployment and 24 calls cost 677 234 gas with the selected `auto` build, 685 443 with Solar, 686 089 with Lithe and 716 069 with solc. Successful calls together saved 99 gas over Solar and 90 over Lithe. Failures cost 176 and 305 gas more respectively. Selection used the same workload as measurement.

See the [Anvil commands and limitations](bench/results/README.md) and [results table](bench/results/summary.tsv) for successful and rejected calls. The measurements apply to the specified programs and inputs. Universal gas optimality remains unproved.

## Licence

Hence's own code is available under the [MIT licence](LICENSE). The repository also contains files from Curve, Uniswap and other projects, used for research and comparison. They keep their own terms, and the MIT licence does not cover them. See the [list of third-party files](design/third-party.md).

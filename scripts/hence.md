# CLI reference

[Install the npm package](../docs/index.md#install-hence) and run `hence examples` once in an empty directory. Run `hence --help` for the full list of commands. Commands that reference `scripts/`, `bench/` or `Hence/` require a [source checkout](../docs/alpha.md#build-an-archive-from-git). Use a fresh output path for each independent example.

```sh
hence explain examples/checked/Square.hence --engine alpha
hence build examples/checked/Square.hence .work/Square --engine alpha
hence verify examples/checked/Square.hence .work/Square --engine alpha
```

`explain` parses the source and lists the selected profile and methods. For the Auto profile, it also runs the default compiler up to the proposal. Try `hence explain examples/auto/FixedUnits.hence`. You can inspect ABI selectors, constructor assignments, invariants, storage, checks, updates, events and return values before running a proof.

In this report, `$1` is the first ABI argument word. A 512-bit input consumes two consecutive words, high word first. `May write` lists the logical targets across all branches. `Derived` marks a field reconstructed from other fields. Each right side uses the state at entry, so updates apply simultaneously. `Require` comes from an explicit precondition. `Implicit` covers checks such as a debit that must be funded. The compiler can share checks or prove them redundant.

The report is a proposal. Packing, workload tuning and later proof attempts may change it. Use `verify` to check a specific package.

For an account book, compare the proposed entry policy with the guarded method plan.

```sh
hence explain examples/fixed/Token.hence --engine alpha
hence explain examples/fixed/Token.hence --guarded --engine alpha
```

The first command reports whether the compiler can use direct entry. The second shows the selectors, storage tables and effects, including the delegated debit in `transferFrom`. Both infer the plan from the source. The proof of the correspondence with that source and the bytecode checks run during `build` and `verify`.

`build` compiles the contract and checks the proof in Lean before writing the package to a fresh directory. A standard package includes `creation.hex`, `runtime.hex`, `abi.json` and a `.lean` certificate. Additional files and guarantees depend on the profile.

`verify` takes the approved source and the path to an existing package. Supply the source separately even when the package contains a copy. The certificate binds the exact source bytes. Even a whitespace change in a `.hence` file requires a new certificate.

## Single-file pool projects

A `deploy` block selects the pool compiler. You can require it explicitly with
`--engine pool` on `explain`, `build` and `verify`. See the
[pool guide](../examples/pools/projects/Guide.md) for the supported V1,
Liquidity and Stable variants.

```sh
pool=examples/pools/projects/FullStable.hence
hence explain "$pool" --engine alpha
hence prove "$pool" --no-round-trip --out .work/Claim.lean --engine alpha
hence prove "$pool" --no-round-trip --out .work/Claim.lean --check --engine alpha
hence build "$pool" .work/Pool --engine alpha
hence verify "$pool" .work/Pool --engine alpha
hence prove "$pool" --no-round-trip --out .work/Claim.lean --check --package .work/Pool --engine alpha
```

The [round-trip property](../docs/no-arbitrage.md) requires a full Stable
contract. The proof binds its literal bytes to a parsed model and uses the
three linked token addresses. By default the proof needs no bytecode.
With `--package` the CLI also verifies the deployment and checks the bound
on each interval of exchange receipts under `Stable.applicable`. An optional
`--out` saves the standalone model proof in either case. Add `--check`
to compare an existing file byte for byte with the proof reconstructed from
the source. Only the reconstructed proof runs in Lean. Both paths use the
standard axiom policy and accept no solver assumptions.

For Stable, `build --call-weight swapCB=9 --call-weight swapCA=4` prioritizes
the indicated [swap directions](../examples/pools/projects/Guide.md#optimizing-a-frequent-swap).
The weights are compiler hints. Run `verify` or `prove --package` without them.

Pool packages can move between directories. Keep all files together and
use the same Hence version to verify them. The manifest binds the portable
`lakefile.toml`. The verifier regenerates the project in a private directory
and binds its dependency to the local installation. It never runs Lake on
the delivered files. Older packages containing a relative checkout path
still require their original directory layout.

## Supply conservation

```sh
hence prove examples/fixed/Token.hence --conserves-supply --out .work/Supply.lean --engine alpha
hence prove examples/fixed/Token.hence --conserves-supply --out .work/Supply.lean --check --engine alpha
hence prove examples/fixed/Token.hence --conserves-supply --out .work/Supply.lean --check --engine alpha \
  --package .work/token --trust native
```

For the [account model](../docs/fixed.md), this checks initial issuance and
preservation of the sum of balances over every admitted history. Like
`--no-round-trip`, this command works on the source alone. Use `--check`
to replay the same strict model proof across [direct and guarded token
implementations](../docs/fixed.md#reusing-one-proof-across-implementations).
With a package, the model proof still uses strict replay.
To export the combined theorem, supply a new output path and omit `--check`.
After successful deployment at a non-precompile address, `StoredSupply`
proves conservation in the actual storage after every finite history of
direct calls. It needs no assumptions about allowance keys. The separate
`SupplyDelivery` result for the full account book still requires key
coverage and separation. The adjacent `.trust.json` lists trusted facts
for the combined theorem.

For [one ordered sequence](../docs/fixed.md#verifying-one-full-allowance-history),
add `--requests examples/fixed/Token.scope.json` to the command with
`--package` and `--trust native`. Provide a JSON array of `from`, `data` and
optional `value` fields. `RequestedHistory` proves key separation and
coverage for those calls, including rejections. One additional native
fact checks the inferred pairs. With `--check`, `--out` still names the
existing strict model proof. Omit `--check` to export a combined proof
that includes the actual list of calls.

## Publishing state before an external call

Fixed chooses reentrancy protection automatically in `explain`, `build` and `verify`. The `--engine cei` option remains an alias for `--engine fixed`. Lean can execute commands in source files. Review your source before selecting `--engine fixed`. When invoked through the development script in a Git checkout, the CLI recognizes unmodified `examples/fixed/*.lean` files by comparing their bytes with `HEAD` and passing the checked copy to Lean. With the npm package or a release archive, explicitly select `--engine fixed` for trusted sources.

```sh
hence explain examples/fixed/Settlement.lean --engine fixed
hence build examples/fixed/Settlement.lean .work/Settlement --trust native --engine fixed
hence verify examples/fixed/Settlement.lean .work/Settlement --trust native --engine fixed
```

Publication lets a callee observe a consistent new state before confirming the operation. If all callbacks must fail, pass `--guarded` at both build and verification time. This mode preserves the earlier history certificate format and is incompatible with `--optimize`, `--direct-entry` and `--closed-peers`. Ordinary `verify` also supports older packages. It uses the package format as a hint, reconstructs the statement, checks every file and stops on any error.

For multiple calls, `--closed-peers PATH` supplies a manifest of addresses and code. Pass the same manifest to `verify`. The verifier takes trusted addresses from this independent input. The manifest is incompatible with specialized layout flags, workload forecasts, `--gas` and `--requests`. These options use the standard history certificate and report the choice. For local pair tables, `--optimize` retains the package format of `certify` and selects direct entry when proved safe.

For the local `Token`, the prover rules out external calls and transient storage reads. In `assumptions.json`, `stableLocalReads` lists the stable getters checked by `PrefixDelivery`. With `guardedEntry = true`, the lock covers all entry points except those in `openWhileLocked`. For `profile = selective`, `Remote.Window.CheckedCalls` covers an individual call. Closed networks add a [history proof](../docs/network.md). See [reentrancy](../docs/reentrancy.md) for the selection rules and guarantees.

## Multi-file protocols

Pass the source directory or the pool fee file and select a profile explicitly. `explain` lists method names from the ABI generated in Lean. Successful `build` and `verify` commands print JSON with the certificate scope, trust policy and SHA-256 digests. The package contains data only. Verification uses local Lean modules.

| Profile | Source | Guarantees and limitations |
|---|---|---|
| `market` | [Three source files](../examples/historical/Exchange.md) | [Market.Delivery](../Hence/Market/Delivery.lean) links deployment, 34 methods and ETH reception to the model. With `--trust native`, [Market.ModelDelivery](../Hence/Market/Equivalent.lean) also accepts a changed swap fee. Both profiles prove [input histories](../Hence/Market/NetworkDelivery.lean) for linked installations, with explicit checks for storage conflicts. |
| `market-factory` | [Factory and three Exchange files](../examples/historical/Factory.md) | Lean checks the ABI and bytecode of both contracts, including registration and rollback at any gas budget. Exact gas for `setup` assumes cold keys for the new pool and [additional conditions](../examples/historical/Factory.md#what-the-certificate-guarantees). Requires `--trust native`. Add `--history` to [check a specific factory call history](../examples/historical/Factory.md#verification-of-a-specific-history). |
| `market-slices` | [Three Exchange sources](../Hence/DSL/Exchange/Sources.lean) | **Partial verification**. The generator rebuilds the code. Lean checks [linkage](../Hence/Market/Replay.lean) and [storage history](../Hence/Market/StateHistory.lean) after deployment. Requires `--trust native` for both build and verification. |
| `three-pool` | [Fee formula](../examples/historical/ThreePool.hence) or a directory containing [Public.hence](../Hence/DSL/ThreePool/Public.hence) and optional formulas | The [verifier](verify_three_pool.py) checks 38 methods by default under assumptions about external interfaces. |
| `three-pool-linked` | The same sources and two external code images | [ThreePool.Linked](../Hence/ThreePool/Linked.lean) links the pool to its LP token and three instances of the same ERC-20 implementation. Verification requires `--trust native`. |

Read `suffixIndependence` in the JSON from `build` or `verify` for `market --trust native`, Market journal checks and `three-pool-linked`. Every complete static request to a named pool method has [the same execution](../docs/conformance.md#trailing-calldata) after appending any bytes, at equal gas on entry. This includes failures and nested calls. It excludes the transaction's intrinsic gas and the empty input of `receive()`. This proof applies even to requests absent from a supplied journal.

```sh
hence explain examples/historical --engine market
hence build examples/historical .work/V1 --engine market
hence verify examples/historical .work/V1 --engine market

hence explain examples/historical --engine market-factory --trust native
hence build examples/historical .work/Factory --engine market-factory --trust native
hence verify examples/historical .work/Factory --engine market-factory --trust native

hence build Hence/DSL/ThreePool .work/Pool --engine three-pool
hence verify Hence/DSL/ThreePool .work/Pool --engine three-pool

hence build Hence/DSL/ThreePool .work/Linked --engine three-pool-linked --trust native
hence verify Hence/DSL/ThreePool .work/Linked --engine three-pool-linked --trust native
```

### Verify a factory deployment and the first trades

The [small journal](../examples/historical/Factory.requests.json) includes two token deployments, a factory deployment, two pool registrations and eight calls. Its last two trades differ by one unit of minimum output. The first reverts and the second pays 198801205980194 units.

```bash
hist=examples/historical
factory=(--engine market-factory --trust native --requests "$hist/Factory.requests.json")
hence build "$hist" .work/FactoryTrades "${factory[@]}"
hence verify "$hist" .work/FactoryTrades "${factory[@]}"
```

Lean executes the deployment inputs, checks the two CREATE addresses and starts trading on that same ledger. The verifier derives the participants and checks the touched cells and settlement of the entire sequence. It requires the same request file on both commands. Read `replay.selected.execution` for the individual responses. The [factory guide](../examples/historical/Factory.md#from-deployment-to-trades) describes the four input fields and the full workload. Use `--history` separately to check recorded factory receipts, including failed registrations.

To [change the fee](../examples/historical/Factory.md#change-the-swap-fee), edit both quote directions in `Exchange.hence`. The factory uses the same fee and payment guards as the standalone Market. The report includes `swapFee`, `initialPayment`, `ethInputPayout` and `tokenSaleBounds`. Rebuild the factory because its runtime contains the exchange creation code.

### Check atomic settlement

The Market, factory and ThreePool reports with `--cover` include `coverage.settlement`.
The [network certificate](../Hence/IR/Auto/ServiceAuto.lean) proves
[atomicity](../Hence/IR/Auto/JournalRollback.lean) for every admitted call sequence after deployment and pool registration.
Every failed frame restores its entry journal. If the outer transaction fails after a successful payment, all provisional transfers, storage writes and logs disappear. The next request sees that settled state.

For example, a failed request with a limit of 100,000 gas, 47,194 gas left and a price of 13 wei per gas costs its sender 686,478 wei. An exceptional halt uses the full limit. The verifier checks every other address's ETH balance for equality. Transaction opening and sender liveness remain in effect. The model leaves signing, nonce sequencing and fee recipients to the transaction layer. Frame-only replay charges no fee.

This guarantee applies to completed executions, including `REVERT` and exceptions. An unsupported instruction or child produces no receipt and cannot witness a rollback. A child can also revert while its caller continues and commits other effects.

### Check that a journal reaches every pool entry

Pass `--cover` on both build and verify to require a successful invocation of each pool entry in the checked journal. For example, from a checkout with the recorded Cancun inputs, run

```sh
hence verify examples/historical .work/V1 --engine market --trust native \
  --replay bench/results/v1-market/replay --cover
hence verify Hence/DSL/ThreePool .work/Linked --engine three-pool-linked --trust native \
  --replay bench/results/three_pool --cover
```

[JournalCoverage](../Hence/IR/Auto/Batch/JournalCoverage.lean) derives the selectors from the model ABI and executes the requests starting from the certified deployment. It counts an invocation only if the address and runtime match, the transaction is kept, and the frame and every caller above it return successfully. For example, a quote from a second pool inside a reverted swap cannot establish coverage. Calls under `DELEGATECALL` count only when a separate ordinary child enters the pool.

The Market check requires 34 named methods and one empty-calldata ETH payment with positive value. Both pools share an ABI. A success at either instance counts, including the factory calling `setup` on that instance. ThreePool requires all 38 pool methods. The token, LP and factory interfaces have their own delivery checks. The JSON field `coverage.targets` lists direct and nested entries by deployment. Missing entries fail verification with their selectors or `receive`.

For Market, `--cover` also requires [an input audit](../Hence/Market/InputBook.lean) of the same request sequence. The JSON field `coverage.inputAudit.source` is `selected` with `--requests` and `workload` otherwise. Lean constructs a candidate participant list from zero, the creator, the deployment addresses, the senders and the address arguments of complete static ABI calls. It ignores trailing data. It checks that the LP and token keys are separate before forecasting the requests.

A nested call may use an address absent from those inputs. [The schedule check](../Hence/Market/NextSeries.lean) inspects actual frames, including reverted and discarded calls, and rejects an uncovered cell. It can execute entire frames. A passing proof ties the forecasts, the journal and the pool and token audits to the same execution. This sufficient check can reject an executable journal. Omit `--cover` to check a partial workload using observed participants.

For ThreePool, [the input audit](../Hence/IR/Auto/Batch/JournalInputAudit.lean) uses the same `journalInputs` as the coverage proof. Lean derives the participants from the deployment and root requests, checks storage key separation and reserves the full gas limit and value for each payer. A successful journal alone does not meet these conditions. In particular, future refunds cannot fund the reserve.

When the journal executes but a sender falls short of this reserve, `--cover` identifies the first request that exhausts the sender's budget. The index starts at zero, excluding deployment. The shortfall covers **all** requests from that sender. For example, if 161,175,467 wei remain after deployment and the limits plus values add up to 161,175,468 wei, the diagnostic reports a shortfall of 1 wei. This is a sufficient funding condition for the input proof. An ordinary replay can still pass because it settles actual fees between transactions.

The field `coverage.inputAudit.policy` reports which admission rule applies. The verifier prefers `decoded` when no direct LP metadata update can reach its external call. Otherwise `handoff` requires the first kept LP request to give the pool control before any such update. This also covers discarded requests, even though they cannot witness coverage. The [rules for prefixes](../Hence/IR/Auto/Batch/JournalFunding.lean) apply at any cut of the admitted sequence. Neither rule turns a failed call into a success.

With `--requests`, only your sequence can supply witnesses. The `market` engine still needs the deployment from `--replay`. With `market-factory`, `--requests` supplies the deployments as well. A successful child call from the factory can cover `setup`. ThreePool also accepts a standalone request file containing its deployment. A successful witness rules out a method that always reverts on every path. It says nothing about how often other calls succeed. The delivery theorem checks the behavior of those calls within its specified domain.

### Cancun receipts and gas comparison

In the history of Market, ThreePool, or Fixed, each CREATE and CALL transaction may contain an RPC field of `accessList`. Without him, the list is empty. Specify for each element `address` (20 bytes) and `storageKeys` (an array of 32 byte keys). Each address costs 2 400 gas, each 1 900 key. Repeats are paid every time. Warm-up is valid until the end of the transaction, including embedded calls. The enclosed call does not accept its own list. In [ThreePool history with access lists](../bench/results/three_pool/access/README.md), you can compare the gas cost on the same calls. For Fixed inputs with `gasLimit`, the rules are the same. For ThreePool requests with `frameGas`, the access list is allowed together with `gasPrice`.

Pass the same receipt directory to both commands. Without `--replay` the verifier checks the base delivery certificate only. In the npm distribution, run `hence examples` in an empty directory and use `market=examples/historical/market` and `pool=examples/historical/three-pool` with `src="$pool"`. The following paths are for a Git checkout.

```sh
market=bench/results/v1-market/replay
pool=bench/results/three_pool
src=Hence/DSL/ThreePool/ThreePool.hence
hence build examples/historical .work/MarketTrace --engine market --trust native --replay "$market" --compare
hence verify examples/historical .work/MarketTrace --engine market --trust native --replay "$market" --compare
hence build examples/historical .work/MarketSlices --engine market-slices --trust native --replay "$market" --compare
hence build "$src" .work/PoolTrace --engine three-pool-linked --trust native --replay "$pool"
hence verify "$src" .work/PoolTrace --engine three-pool-linked --trust native --replay "$pool"
```

The final JSON reports transaction and nested call counts in `replay`. Receipt gas already includes child calls. Compare `sha256` and `replay.certificateSHA256` between build and verification with the same inputs and tool version. The latter equals `trust.sourceProofSHA256` and identifies the exact Lean certificate. The `trust.additional` array lists facts accepted through `native_decide`. To save the certificate, run [verify_market_history.py](verify_market_history.py) with the same receipts and comparison mode, or [verify_three_pool.py](verify_three_pool.py) with `--link-peers`, `--native-images` and `--replay`.

- [Market](../bench/results/v1-market/replay/README.md) uses `inputs.json`, `history.jsonl`, `gas.tsv` and `registry.creation.hex`, `registry.runtime.hex` images. Lean also checks the token installation, the registry, ETH transfers, and participants’ balances. The `replay.serviceModel` field specifies the DSL program, with which Lean compares nested calls of both pools, responses, and events. Depth of calls is taken from the EVM execution. A successful nested call is tested even with a parent revert. To re-enter a closed pool, including `STATICCALL`, lock and exact failure on gas are checked. After each transaction, the slots pool, participant shares and permissions for all pairs of addresses from the opening statement are checked. The `--compare` flag adds a historical V1 from the `v1` subdirectory. In `replay.comparison`, the fields `deploy` and `calls` compare the gas to the first discrepancy of the observed results. The `regressions` field specifies the transaction numbers on this prefix where Market is more expensive. The `differences` field lists discrepancies throughout history. Numbering starts with one.
- [ThreePool](../bench/results/three_pool/README.md) reads timestamps from `history.jsonl` and the `ThreePool` column of `gas.tsv`. The archived run uses an LP fee share of `3/8`. The separate example `examples/historical/ThreePool.hence` uses `301/800` and needs its own receipts. If `inputs.json` is present, the verifier checks the fork, deployment order, roles, receipt totals and all creation and runtime images before Lean replay. Lean checks the deployed pool, LP and coins against the trace and relates the pool state to the DSL. The optional `--gas` check is independent of the receipt totals.

Execution results and exact gas cost are set for specified transactions. Other sequences are subject to the general theorems of the selected profile.

Both `market` and `market-slices` verify the five CREATE operations in `--replay`. The two pools have identical code and independent storage. The first token transfer can succeed and then roll back if the second transfer fails. [ServiceTrace.withLeaves](../Hence/IR/Auto/Batch/ServiceLeaves.lean) checks the recorded calls, nested results, events and selected slots against each token's own model. The comparison with the external trace applies only to that trace.

The `suffixIndependence` report applies to every complete named call in `market-slices`, including a renamed or relinked method. The [source check](../Hence/IR/Auto/ServiceTail.lean) uses the supplied ABI widths and the actual runtime. Compare requests at equal frame gas. Empty input to `receive()` is excluded. The independent `coverage.checkedFields` report lists which economic effects are proved.

#### Run a different sequence on the same Market images

```sh
hence verify examples/historical .work/MarketTrace --engine market --trust native \
  --replay bench/results/v1-market/replay --requests examples/historical/Exchange.requests.json
```

Both `build` and `verify` accept a nonempty array. The [example](../examples/historical/Exchange.requests.json) gives a spender an allowance of 81, tries 87 with `keep: false`, and reads back 81. The final call reverts. The input contains only `from`, `to`, `input`, `frameGas`, `timestamp` and `keep`. Supply `gasPrice` with `keep: true` for fee settlement and optional `value` and `accessList`. Frame gas excludes the transaction base cost, calldata and access list charges. Funded calls need enough ETH, including the fee at the declared limit.

The new sequence starts **immediately after the five CREATEs**. Lean still checks the original replay separately. The additional [Selected theorem](../Hence/Market/Selected.lean) links the new requests to a single machine journal, the two pool audits and both token accounts. It checks storage separation over the discovered addresses, including discarded calls. It rejects an out-of-network target, an unpayable request, missing key coverage or a conflict. A revert is a valid execution result.

`replay.selected.execution` displays the machine responses in order with logs, child calls and gas. Those JSON fields are diagnostic projections. The theorem names the Lean samples and final ledger. `replay.selected.sha256` identifies the input file. The historical totals and optional `--compare` always refer to the original replay.

#### Which histories does the certificate cover?

Every full `market` certificate includes [Market.NetworkHistories](../Hence/Market/NetworkDelivery.lean), reported as `networkHistories`. It covers any linked installation with fresh pools running the certified bytes. The network must establish code coverage for ordinary calls and an issuance origin for each token to audit. The theorem accepts input requests alone. It requires valid ETH balances at reached pool entries. Bounded total ETH and absence of delegation discharge this requirement and give a checked prefix for **every** finite request list. The storage checks below apply to the pools and tokens selected for audit.

With `--replay`, read `replay.serviceNetwork.interleaved.universal` for the [theorem about arbitrary finite request sequences](../Hence/Market/Histories.lean). The verifier chooses the pool model, checks the code and takes the initial ETH balances from the last CREATE receipt. Any of the five contracts can be called next. The checker includes calls under reverted parents, gas prepayment and refunds. A transaction signature, the sender's nonce sequence and validator payments are outside this model.

* **First obstruction.** Under the funding conditions for `market`, [ServiceRoots.Prefixes](../Hence/IR/Auto/ServicePrefixes.lean) covers every finite list of requests. `ServiceRoots.inspect` returns an executed prefix and its final ledger. The next request, if present, either targets an address outside the plan, uses a different code and storage address, fails the payment or sender rules on that ledger, or stops at an unsupported execution with a precompile in its call tree. Reverts, exceptional halts and discarded writes count as executed calls. The same storage checks below apply to the prefix. No conclusion follows for the remaining suffix. With `--requests` the CLI requires the entire list to pass and reports a zero-based index on obstruction.
* **Admission.** [ServiceRoots.admission](../Hence/IR/Auto/ServiceRootInputs.lean) checks that each request is payable and enters installed code at its own address. Execution cannot enter a precompile, even in a subtree that rolls back. The decision may execute earlier requests to determine later balances and destinations. It takes no receipts as input. The recorded workload must also pass this test.
* **Funding.** `market` requires a post-CREATE ETH total below `2^256` and no `DELEGATECALL` instruction in the five images. The [funding theorem](../Hence/IR/Auto/ServiceFunds.lean) then establishes that the balance fits a word and covers the incoming payment at every pool entry. When `market-slices` reports `universal.funded: null`, the two entry conditions remain premises.
* **Execution.** Under these conditions every admitted sequence has a journal in request order and a final ledger with unchanged code. A revert is a defined outcome. A successful swap still needs the method's economic, peer and gas conditions.
* **Storage.** `poolKeys` checks the LP allowance pairs reached per pool. `TokenPeers.separate` checks each token's touched balances and allowances. With separate slots the theorem gives a DSL audit and final storage representation for both pools and token accounting on the same journal. A failed check requires a witness of distinct logical keys sharing a slot. That branch gives no model guarantee for the failed check. No global injectivity assumption is used.
* **Fixed participants.** In a full `market` certificate, [Book.Participants](../Hence/Market/Participants.lean) gives the funded audit without a storage conflict branch. Check `Book.ready` once for the creator and a list of participants. This checks separation for LP allowance pairs and token balance and allowance cells. Both local checks require direct calls and coverage of every required cell. They accept the 12 local pool methods with ABI-decodable input and zero call value, and calls to images verified by `Coverage.localOnly`.
  * With zero value and no fee, `Book.preflight` checks the requests alone.
  * `Book.budgeted` supports paid transactions and also reads initial balances and code. [Budget.check](../Hence/IR/Auto/JournalBudget.lean) reserves each sender’s total value plus the full gas limit times the effective price of each paid transaction. A positive reserve requires a sender with no code. Paid transactions require a fresh opening and `keep=true`. The check ignores refunds and incoming payments. A list that fails this check can still run if earlier calls return enough unused gas. Passing guarantees a journal and an audit, including any reverts.
  * For swaps and other interactions, the rule requires direct requests in the plan and an actual `driveJournal` result. `Book.covers` checks the recorded frames, including callbacks and reverted or discarded calls. The outer inputs alone cannot establish callback coverage.

* **Predicting the next local call.** Under the same network and funding conditions, [Next.AfterPrefixes](../Hence/Market/NetworkDelivery.lean) uses the ledger and journal returned by `ServiceRoots.inspect`. Check `Book.ready` and `Book.covers` on that prefix, including any callbacks. For each audited pool the theorem gives a DSL state covering all admitted next calls. The suffix, if blocked, is left out.
  * [Next.check](../Hence/Market/NextLocal.lean) requires a fresh opening, direct entry to that pool, `Request.payable` on the prefix ledger, a matching local method and ABI, zero value and coverage of the required allowance pairs. It checks the frame budget without executing the proposed call.
  * `participants.nextLocal.sufficientFrameGas` is **76,115** for all 12 local methods, including dispatch and lock checks. Add intrinsic and access-list gas for a transaction. Smaller budgets can work. For example, the [network test](test_service_network.py) observes the same successful approval at 76,114 frame gas and an exceptional halt at 1,000.
  * `Next.forecast` uses the audited state, method and frame. `Next.predicted` gives the exact return bytes, empty revert or static violation. Returns and reverts charge at most 76,115 frame gas. A static violation consumes all supplied frame gas. None of these calls enters a child.

* **Predicting the next direct swap.** The same [Next.AfterPrefixes](../Hence/Market/NetworkDelivery.lean) rule gives `Next.Swaps` for each audited pool under the network, funding and prefix checks above. `participants.nextSwap` covers all eight direct ETH ↔ token selectors and empty calldata (`receive`). [Next.swap](../Hence/Market/NextSwap.lean) takes the participant list, pool address, prefix ledger and proposed request. It reads the actual selector and checks for direct entry, `Request.payable` and `Replay.inBook` at the credited entry. The credited balance must fit one word and cover the payment. The participant list must cover any LP allowance pairs used by the frame.
  * The [parent cost model](../Hence/Market/Direct/Exact.lean) uses the supplied gas and actual transient gate. It handles short arguments after a matching selector, reverts and exceptional halts. Only child frames use the EVM interpreter, including any callbacks. There is no success or minimum gas claim.
  * The outer `none` declines inputs outside this rule. `some none` means `driveJournal` cannot execute this request, for example when a child reaches an unsupported precompile. `some (some o)` gives the exact receipt, including exit bytes, gas left and child observations. The next ledger is `i.settle k o` for request `i` and prefix ledger `k`, including rollback and fee settlement. To use that extended prefix for another forecast, check `Book.covers` with the new observations too.
  * **Checking that a swap has a receipt.** [Next.checkSwap](../Hence/Market/TransferProgress.lean) in `participants.coveredSwap` checks the same inputs for all nine entries and runs no frames. Once the entry checks pass, it accepts early exits at a busy gate, insufficient dispatch gas, a failed initial guard or a read-only frame. Otherwise it checks the token in the pool slot and any potential ETH payout or refund recipient. Both must be outside the precompile range. Empty or [supported call-free code](../Hence/Market/Exact/Progress.lean) suffices for either. For ETH recipients only, [empty-input analysis](../Hence/World/CodeEmpty.lean) also accepts a pure path to a halt within 64 instructions, for every transfer amount. For example, the registry rejects empty calldata before reaching its dynamic call. An unresolved branch or a longer path may still fail the check. An address that only receives ERC-20 tokens needs no code check.
  * On acceptance, `Next.Transfers` guarantees that `Next.swap` produces `some (some o)` and `driveJournal` gives the matching receipt and next ledger. A return may still be discarded by `keep = false`. Errors revert with empty data or halt exceptionally with zero frame gas. Either error undoes all frame effects, including any earlier payment. Transaction fees still apply. If the check declines a request, the broader `Next.swap` rule remains available.

* **Routing through another pool.** [Next.route](../Hence/Market/NextRoute.lean) covers the eight token-to-token and token-to-exchange methods in `participants.nextRoute`. The parent reads the configured token and factory from the current ledger. Registry lookups, token calls and calls to the other pool execute against that ledger. A later failure can undo an earlier successful payment.

  * **Checking that a route has a receipt.** [Next.checkRoute](../Hence/Market/RouteProgress.lean) in `participants.coveredRoute` uses the same entry checks and takes no receipt or assumption about the peer. Its [bounded probe](../Hence/World/CodeProbe.lean) executes a concrete prefix to resolve dynamic calls. It can run the entire frame and replays earlier children through completion when their replies or effects may matter. It declines entered precompiles, unsupported execution and unresolved paths. The 1,024-step search limit applies per path in the recursive probe. Completed siblings can raise the total above that limit.
  * The [continuation check](../Hence/World/CodeSuffix.lean) follows both branches after a call for up to 96 instructions and five conditional jumps per path. If every continuation is local and covered for any child reply, the probe can certify a call-free child statically or apply the same rule recursively to a dynamic peer. If this fails, bounded execution can still resolve the call. These limits concern proof search only. A passing check gives `Next.Routed` with an exact receipt, settlement and rollback on failure. The receipt can show a failed trade.
  * In the [five-contract network test](test_service_network.py), all 33 route checks passed. Counting EVM steps including completed children, the probe executed 14,142 of the 15,546 steps in a full replay. The eight successful trades took 6,113 of 7,473 steps, skipping the last token transfer and both caller continuations. Four late failures took 2,559 of 2,603 steps. All 21 early failures ran through completion. These counts exclude the static analysis itself and are specific to this workload.

* **Adding and removing liquidity.** [Next.liquidity](../Hence/Market/NextLiquidity.lean) covers both selectors in `participants.nextLiquidity`. It reads the LP supply and the caller's units from the credited ledger. The proof equates those reads and the configured addresses to the corresponding fields of the audited DSL state. Both evaluators use the same input checks, child execution and result conventions as `Next.swap`, with a matching selector required.

  * **Checking that a liquidity change has a receipt.** [Next.checkLiquidity](../Hence/Market/LiquidityProgress.lean) in `participants.coveredLiquidity` requires the same entry checks and supported call-free token code. A withdrawal also checks the sender as an ETH recipient. A deposit with zero LP supply checks the registry for this exact token lookup. Every checked address must be outside the precompile range. For the registry, [fixed-input analysis](../Hence/World/CodeFixed.lean) also accepts a pure path to a halt within 64 instructions and 4,096 bytes of memory. It uses zero value and the lookup calldata and covers every child gas budget.
  * On acceptance, `Next.Positions` guarantees a matching receipt and settlement, including rollback on empty revert or exception. This sufficient check may decline early failures, and acceptance alone does not guarantee successful minting or withdrawal. The broader `Next.liquidity` forecast remains available.

* **Quoting a trade.** [Next.quote](../Hence/Market/NextQuote.lean) handles the four price queries in `participants.nextQuote`. It charges for the parent's dispatch, any token balance query and the reply. A zero amount can revert before the query. If the query runs, its observations survive even when the parent reverts.

  * **Checking a price against an installed token.** Under the same network, funding and prefix conditions, [Next.Priced](../Hence/Market/QuoteProgress.lean) in `participants.pricedQuote` covers exact-input and exact-output prices in both directions. `Next.checkQuote` requires the pool in the participant book and the address in its current token slot in the certified token list. It checks fresh direct entry, `Request.payable`, a full matching ABI request with zero value and a credited ETH balance that fits one word.
  * A **7,549 gas** frame budget suffices, excluding intrinsic and access-list charges. Smaller budgets may work. On acceptance, `Next.quotePrice` uses the checked DSL arithmetic and the actual reserves. It runs neither frame. Execution returns the exact 32-byte price on success, including a rounded price of zero. Zero input or a failed arithmetic check gives an empty revert. Both outcomes consume at most 7,549 frame gas.

### Check that the next Market call has a receipt

[Next.checkNext](../Hence/Market/NextProgress.lean) takes the participant list, pool address, prefix ledger and request. Under the same deployment, funding and prefix conditions, `Next.AfterPrefixes` gives `Next.Definite` for every audited pool. With direct entry, `Request.payable`, `Replay.inBook` and the selected coverage check, `Next.interaction` must produce `some (some o)`. The one-request journal is exactly `([i.record k o], i.settle k o)`. This includes reverts, exceptional halts and fee settlement. A declined check makes no prediction.

The verifier reports this rule in `participants.nextDefinite`. It checks a busy transient gate first, then empty calldata, then the 34 unique selectors in the verified dispatch table. A selector miss has its own refusal path. Empty calldata uses the direct swap check. The [composition rule](../Hence/IR/Auto/ServiceProgress.lean) allows the existing forecast order to stay unchanged.

* Local calls use up to 32 certified segments. Price queries require supported call-free code outside the precompiles at the current token address, even when a malformed request would skip the query. Neither check needs a fresh opening or a minimum gas budget. Use `Next.Priced` above for the stronger price guarantee.
* Named direct swaps first use `Next.checkSwap`. If it declines, a matching `swapArm` can use [Coverage.Suffix](../Hence/World/CodeSuffix.lean) with a bound of 1,024 steps per path. This checks the calls actually reached. Both this check and the route check can replay a complete frame. The liquidity and empty-calldata checks retain their static rules. Forecasting an accepted request can still execute children.
* In the [two-pool test](test_market_next_probe.py), an ETH payment to the second pool exhausts its 2,300 gas stipend. The caller reverts. The check certifies this receipt and settlement. The separate sale check still declines to certify an economic rejection. A request reaching an unsupported precompile also fails the receipt check.

### Check a sequence from deployment

[Next.checkSchedule](../Hence/Market/NextSeries.lean) takes the participant list, pool roots, deployment plan, creator, token addresses, post-CREATE state and requests. The verifier reports the rule in `participants.nextSchedule`. Given [NetworkHistories.Deployed](../Hence/Market/NetworkDelivery.lean) and a passing check, `NetworkHistories.Deployed.schedule` proves that `driveJournal` completes the entire list. [Series.Scheduled](../Hence/IR/Auto/ServiceSchedule.lean) gives the definite forecast, exact receipt and settlement for every step. Reverts and exceptional halts count as receipts. No prior run, receipts or success assumption are required.

The check requires `Book.ready` and direct entry to planned addresses. Pools use `Next.checkNext`. Other targets require `Request.payable` and `Coverage.Suffix.checks` on the credited state with 1,024 steps of prefix fuel per path. The checker forecasts each nonfinal call to advance the ledger and checks `Book.covers` on its record. Peer forecasts execute the EVM. Pool forecasts may execute children. The last call needs only its step check, which can still run an entire route or peer frame.

To audit the last request too, use `Next.checkCovered` with the same arguments. The report lists this rule in `participants.nextCovered`. [Book.checkFrames](../Hence/Market/BookFrames.lean) checks the final frame and its descendants, including calls that revert. It checks the LP pairs and token cells accessed under each storage owner with 1,024 steps of prefix fuel per path. The last receipt need not be supplied. [Deployed.covered](../Hence/Market/NetworkDelivery.lean) gives the schedule, completed journal and `Book.Audited` for the entire list. Both checks can decline an executable sequence. For example, omitting an address used only by the last request may leave the schedule valid while blocking this audit.

### Predict several Market calls

[Next.series](../Hence/Market/NextSeries.lean) takes a participant list, the deployed pool roots, token addresses, a starting ledger and a list of requests. Mix all 34 methods and ETH reception across pools. The 12 local methods, including setup, use [generated summaries of storage paths](../Hence/Market/LocalSegments.lean) for exact gas, logs and rollback. The separate `nextLocal` rule still supplies a sufficient gas bound.

`Next.mixed` also takes the deployment plan. It can run direct calls to other contracts in that plan through the interpreter. A call to a pool always requires the pool forecast. An unknown selector produces a revert or an exceptional halt with the exact remaining gas. The next request can still run. An empty request goes to the receiver. A request outside the plan or a declined pool forecast stops the prediction.

Start from a prefix executed by `driveJournal` with `ServiceRoots.inPlan` on every request, `Book.ready` for the participant list and `Book.covers` for the prefix. With `--replay`, [NetworkHistories.Deployed](../Hence/Market/NetworkDelivery.lean) supplies the network premises at the verified post-CREATE state and the verifier checks `Book.ready` for `accountBook`.

For each request the driver chooses the pool by address, checks direct entry and the selected forecast's preconditions, then checks participant coverage of the new record. It settles the request before predicting the next one. Nested calls run in the EVM interpreter. The `participants.nextSeries` and `participants.nextMixed` reports name three possible outcomes.

| Result | Meaning under `Next.Sequences` or `Next.Mixed` |
|---|---|
| `none` | The model declines the sequence. This can happen for an unknown participant, even in a reverted child. No execution claim follows. |
| `some none` | The interpreter cannot complete the journal. For example, a child reaches an unsupported precompile. |
| `some (some (records, ledger))` | The interpreter gives exactly these records and final ledger, including reverts, rollback and fee settlement. The combined prefix and extension have a joint audit and can be reused as a covered prefix. |

The [five-contract regression](test_service_network.py) checks one journal of 168 requests. The next-receipt check accepts all 160 pool requests, with 74 successes and 86 failures. These comprise 49 local calls, 37 direct trades, two empty requests, 33 routed trades, 18 liquidity calls and 21 price queries. The narrower local and price checks accept 48 and 20 respectively. Eight other requests call deployed peers directly. The test also verifies `checkSchedule` on all 168 inputs together and derives execution from the deployment guarantee. The test compares exit bytes, remaining gas, child observations, logs, refunds, selected storage cells and final participant balances against a separate interpreter run.

### Check what a Market trade delivers

The replay report lists `participants.pricedPurchase`, `participants.pricedSale` and `participants.pricedRoute`. Each order check starts after a covered prefix. The price comes from the order and pool reserves. The checker executes the reached child calls with their gas budgets and compares their effects with the prediction. A declined check establishes no outcome.

| Check | Returned on success | Settlement guarantee |
|---|---|---|
| [ETH to token](../Hence/Market/PurchaseProgress.lean) | Tokens bought for exact input, ETH spent for exact output, empty bytes for the receiver | Token balance changes and the ETH refund, with gas accounted for separately |
| [Token to ETH](../Hence/Market/SaleProgress.lean) | ETH bought for exact input, tokens spent for exact output | Token balances, allowance and ETH payment to the chosen recipient, including when the recipient is the sender |
| [Token through ETH to another token](../Hence/Market/RouteOrderProgress.lean) | Tokens bought for exact input or tokens spent for exact output | Sender allowance, both token transfers, ETH moved between pools and four ordered logs |

A finite allowance falls by the number of tokens spent. The maximum uint256 allowance stays unchanged. A sale may pay the recipient before collecting the tokens. If collection then reverts and enough gas remains to roll back, the checked outcome restores all persistent storage and reverses that ETH payment. The sender still pays for gas.

Success requires a sender distinct from the pool. A successful sale also needs a recipient distinct from the pool. Successful ETH payouts and positive purchase refunds require a destination without code outside the precompile range. A rejecting contract needs a covered receiver and a child `REVERT`. Exhausting the child's gas does not establish that result.

### Start trading after factory deployment

Every `market-factory` certificate includes two [Lean guarantees](../Hence/Market/FactoryHistory.lean). For `FactoryHistory.SupportsStart`, supply the creator, opening balances, deployment receipts, token addresses and registrations in `FactoryHistory.Start`. The checker takes the factory address separately and recovers the initial token and LP states from execution. You can then choose participants and requests. For `FactoryHistory.Supports`, include both in `FactoryHistory.Input` to check a specific trading journal. [The factory guide](../examples/historical/Factory.md#from-deployment-to-trades) gives the exact scope and an executable example.

From the same post-registration ledger, `Progress.journal` covers every choice of participants that passes `Book.ready` and every workload that passes `Book.check` for those participants. These checks can execute entire frames. A live factory contains CREATE, so the separate whole-image coverage test for read-only registries does not apply.

### Check a trade through two pools

Run `Next.checkRouteOrder registry accountBook tokenSites pool k i` after a covered prefix. The eight routed methods name either a target token or its exchange. A token lookup requires a matching registry. A direct exchange address skips the lookup. A valid trading pair needs two unlocked pools with installed code and distinct tokens from the certified list.

For a first deposit or a token route, [Next.registryMatches](../Hence/Market/ShareProgress.lean) accepts either the exact read-only registry image or a verified lookup in a live factory. For the latter, the analyzer follows the bytecode for this request, checks the token address used as the storage key and compares the entire current word with the expected pool address. Changing a high bit invalidates the check. This establishes one lookup. Other keys and the origin of the stored address need separate evidence.

For exact input, `Next.routePrediction registry k i kind` prices the source tokens in ETH, then prices that ETH in the target token. For exact output it works backwards from the requested token amount. Once the check passes, read `fill` to distinguish two outcomes.

* A fill fixes `sold`, `bought`, the returned ABI word `result` and the intermediate amount `ether` in wei. Gas charges are separate.
* An absent fill means the pool reverts with empty data. This restores balances and allowance even if the first token transfer succeeded.

The check compares the prediction with the metered parent rule and the actual child outcomes. It declines exceptional halts and disagreements. A declined check leaves the outcome open.

### Check a Market deposit or withdrawal

In `participants.pricedChange`, [Next.changePlan](../Hence/Market/ShareProgress.lean) predicts the LP units, ETH, tokens and ordered child calls from the request and credited state. Use `Next.checkChange registry accountBook tokenSites pool k i` to confirm that prediction after a covered history. It requires a retained request, an unlocked pool, the installed token, a distinct sender and a successful check of potential child calls. Withdrawals require a sender with no code outside the precompile range.

* The first deposit checks the registry code and token-to-pool lookup. It takes the maximum token amount and issues LP units for the pool's entire credited ETH balance, including earlier donations. The LP minimum applies only to later deposits.
* A successful deposit returns the minted units. A withdrawal returns the two payouts. The check covers the sender's LP balance, total supply, both token balances, allowance and ETH settlement with gas charged separately.
* If the check passes and `fill` is absent, the pool reverts with empty data and rolls back its changes. A child revert may carry arbitrary data. A child exception fails the comparison. If the check declines, no conclusion follows.

The older `interleaved.auditRequires` fields describe a separate projection using [Stable](../Hence/IR/Auto/ServiceRoots.lean). The universal theorem includes writes through other contracts and needs no separate stability premise. Without a recording, `market-slices` exposes the [deployment rule](../Hence/Market/Universal.lean) under `coverage.networks`. It requires verified installation, initial storage and issuance.

For `market-slices`, `replay.serviceNetwork.interleaved.projection` describes [general verification of pools and tokens](../Hence/Market/AutoNetwork.lean). The check starts with a post-CREATE state and reproduces all subsequent gas prepayment and refund requests. It finds pairs of owners and recipients of LP permissions, checks the distinguishability of their keys and compares the final balances of ETH with the receipt. The `inputs` field also takes into account direct requests to tokens and the ledger.

When the replay proves the funding conditions, `market-slices` also reports `interleaved.universal.prefixes` and [`localForecast`](../Hence/Market/NetworkForecast.lean). For any finite list of requests, the first theorem covers its executable prefix and identifies the first blocked request, if any. A revert, exception or discarded transaction still counts as an execution.

The second theorem starts from the audited state of each pool after that prefix. The checked role table selects a local getter or update. For every input accepted by `Witness.localCheck`, evaluating the translated DSL gives the exact ABI return, empty revert or static exception, with no child calls. The check requires direct entry, a payable request, a free guard, valid ambient values and calldata, and the verified frame gas bound. The audit must separate the LP keys of each pool. For example, `allowance(a, b)` requires that pair in the pool’s verified footprint. A new pair, a swap or an underfunded frame falls outside this forecast.

Both `market` and `market-slices` check the same participant set with `--replay`. The [address book](../Hence/Market/Book.lean) in `replay.serviceNetwork.interleaved.book` covers **all** LP allowance pairs and token balance and allowance cells for a fixed set of participants. Lean starts with the ETH ledger and zero address and adds addresses decoded from token and LP calls, including children. It checks that distinct keys have separate slots and that the recorded workload passes the same admission rule as future histories. A failed separation check rejects the certificate.

For example, if Alice and Bob are listed, the result covers Alice's allowance to Bob even when they have never interacted. A later approval to an unlisted Carol falls outside that result. The EVM does not enforce a participant list. The universal theorem checks the slots actually reached, including keys outside this set. See the [two-pool example](../examples/historical/Exchange.md#checking-unused-allowances).

[projection](../Hence/IR/Auto/ServiceProjection.lean) includes calls through other contracts, including `setup` from the registry. If the external call is cancelled, the internal records do not enter the confirmed state. Enclosed calls within the already selected input check the rule of the method itself. For direct and enclosed calls to each token, a single history with reverts is saved. The certificate contains a rule for other entry points that will pass the same checks.

A separate `interleaved.slotPolicy` theorem allows a call through a different contract to be excluded from history if it is proven to retain permanent slots. This applies to a quotation or exchange when the conditions of the method are met. For `setup`, transfer of shares and changes in liquidity, there is no such guarantee.

The `market` profile has two modes. `explain`, `build`, and `verify` commands require by default that all three files match by byte with the references. With `--trust native`, you can change the [swap fee](../examples/historical/Exchange.md#changing-the-swap-fee), the [first-deposit minimum](../examples/historical/Exchange.md#changing-the-first-deposit), the [ETH payout comparison](../examples/historical/Exchange.md#changing-the-minimum-payout-comparison) or the [direct sale bounds](../examples/historical/Exchange.md#changing-the-token-sale-bounds), rename local variables and internal transitions or move a transition to another file. In the expansion methods and in `receive`, permutations and repetitions of neighboring net checks with the same empty failure are allowed. Calling, writing, sending ETH, or checking with a named error interrupts such a block.

The `explain` command has the `--trust native` flag only available from the `--engine market`. It checks the equivalence of the model and shows the future `Market.ModelDelivery` profile. To verify bytecode and obtain a certificate, run `build` with the same flags. Lean receives three `.hence` files as byte lists and uses local project modules. Lean files from the input directory are not executed.

[Market.ModelDelivery](../Hence/Market/Equivalent.lean) associates the three source files with both images and the original theorem of valid histories. [Equivalence test](../Hence/IR/Auto/ServiceEquiv.lean) covers ABI, method selection, execution plan for any external contract responses, and a variety of valid end states. The build generates both images anew. Re-checking takes bytes from the package and checks them independently of the compiler.

In `market-slices`, the `--replay` and `--compare` flags work after the DSL edits. Verification re-arranges the three source files, reassembles both images and requires their matching with those specified in the record. Transferring the internal transition between files can save bytecode. If you change bytecode, you need new receipts. The guarantee of matching behavior with the edited model refers to the history. For arbitrary inputs, there are restrictions from `coverage`.

For example, if you raise the minimum down payment to 7 000 000 001 wei in a copy of the `examples/historical` source, you get another code, so you can write a new pair of histories on Anvil and check the package again.

```sh
hence build .work/Edited .work/Issued --engine market-slices --trust native
python3 bench/v1_market_history.py --package .work/Issued --minimum-initial 7000000001 --output .work/EditedHistory
hence verify .work/Edited .work/Issued --engine market-slices --trust native --replay .work/EditedHistory --compare
```

The `--minimum-initial` setting sets the expectation of the Anvil scenario. Lean derives the condition from the original DSL. In this scenario, gas cost is compared on five deployments and 166 matched calls. When the pool is reopened in transaction #172, the amended contract rejects the 10⁹ wei contribution. There is no gas in comparison from this place. The whole experiment, including editing the source code, reproduces `python3 scripts/test_market_recompile.py`.

For `three-pool-linked`, `replay.activation` identifies the pool creation, transaction 5 in the example. [FromActivation](../Hence/IR/Auto/Batch/Activation.lean) verifies the deployment prefix, matches constructor roles to installed images and establishes the initial state for subsequent direct pool calls.

Under `replay.journals`, [NetworkFromActivation](../Hence/IR/Auto/Batch/FixedActivation.lean) covers direct requests to all five deployed contracts. The sender must be able to pay and the execution tree must avoid precompiles. The fixture starts with zero ETH. The network model omits transaction fees and sender nonces. A revert is a completed call with rollback.

* [FixedNetwork](../Hence/IR/Auto/Batch/FixedNetwork.lean) relates pool calls to DSL transitions and persistent storage. The journal includes discarded calls. Only committed effects enter the persistent history. A nested callback forms part of its enclosing external transition.
* [QueriesFromActivation](../Hence/IR/Auto/Batch/QueryNetwork.lean) checks a further direct LP request after a prefix. The scanner allows the LP token to enter other frames only through `STATICCALL`. A query into the pool satisfies `StrictStep` even inside a reverted call. This covers any LP selector, including `set_name`. Changes to LP state have their own check.
* [BooksFromActivation](../Hence/IR/Auto/Batch/FixedBooks.lean) checks initial issuance and storage for each underlying token. Its separation condition concerns the balance and allowance keys reached during execution, including nested calls and reverts.

The verifier runs the requests in `replay.journals.inputs` from the activated state. [JournalReplay.Linked](../Hence/IR/Auto/Batch/JournalReplay.lean) connects the pool and underlying tokens on one journal. [Participants.Certified](../Hence/IR/Auto/Batch/JournalBook.lean) adds the LP ledger and checks a **finite address book**. For `n` addresses, Lean checks all `n²` LP allowance pairs and `n + n²` balance and allowance cells per coin for distinct slots within each ledger. The `addressBook` field lists the addresses, counts and number of LP pairs actually visited. For example, the supplied history uses no LP allowance pair, yet the three addresses give nine checked pairs.

The same certificate covers other completed direct histories from that deployment over **any** address list that passes `Participants.ready`. The list must cover all accessed LP pairs and coin cells, including those in nested, reverted and discarded frames. A new spender can join by checking the expanded list once. After the first retained successful LP call leaves the pool as issuer, Lean also proves completion and preservation of the issuer for payable direct requests with covered keys in the inspected prefix. A top-level sender may not impersonate the pool when calling the LP token. Reverts remain possible. The proof uses concrete slot computations within the book and makes no global assumption about the hash function.

All four gas tables below support [PrefixResult.admitted](../Hence/IR/Auto/Batch/JournalFunding.lean). Choose a checked address list and admit the whole input sequence using `closedHistories` or `ordinaryHistories`. Split it at any request boundary, even before the first request. Lean derives the journal and pool state at that point and proves that the remaining inputs continue from that exact state. These conclusions require no observed receipts or storage keys. The 11 methods with external calls still need a successful prediction for their gas guarantees.

The field `replay.journals.inputs.allMethods` reports the number of methods covered by [ThreePool.allMethods](../Hence/ThreePool/Settlement.lean). Pick any method in the source, any covered prefix and a checked participant book containing the pool and sender. Submit a fresh, payable direct call with zero value, the matching selector and a full ABI head. A state change needs a writable frame. At any frame gas limit, including zero, [RowSettles](../Hence/IR/Auto/Batch/JournalSettlement.lean) gives a journal receipt and the settled world. A revert restores the credited world before fees. An exceptional exit also leaves zero frame gas. This permits rejection. Use the individual tables for return values, storage and gas thresholds.

[Participants.LocalAfter](../Hence/IR/Auto/Batch/JournalLocal.lean) covers the 27 methods that make no external calls. Each row of `replay.journals.inputs.localFrames.rows` bounds the gas threshold of the next call after any covered direct prefix. Use a fresh, payable direct request with zero value, a matching selector and enough ABI words. A row marked `write` requires a writable frame.

The proof covers **every frame gas budget**. Below the threshold the frame rolls back with an exception and no gas left. At or above it, the frame returns or reverts with the bytes specified by the DSL and pays the exact charge for the selected path. A rejection restores the credited world before journal settlement. Even a dirty address word must be rejected within the listed limit. For example, on the initial cold state, `balances(3)` runs out of gas at 239 and reverts at 240. The row is a ceiling, so a smaller budget can suffice. These budgets exclude transaction intrinsic and access list charges. Calls with an unknown selector or a short ABI envelope fall under the separate dispatch rules.

For the other 11 methods, each table's `funded` field identifies the theorem that derives the next outcome from the accepted DSL, request and state after the prefix. The verifier checks this for [reads](../Hence/ThreePool/ReadSuccess.lean) and [transfers](../Hence/ThreePool/MoveBudgets.lean) separately. The request must satisfy the [entry checks](../Hence/IR/Auto/Batch/JournalEnvelope.lean). Use a fresh, payable direct call, zero value, a matching selector and a valid ABI envelope. A state change needs a writable frame. For coin reads, include the pool in the checked participant book. For transfers, include both pool and sender. LP supply reads need no additional key.

Use the listed `frame` for a return. Add `gas.denialExtra` to cover a rejection too. Transaction intrinsic and access list charges are separate.

| Table in `replay.journals.inputs` | Model checked against the prefix | Extra gas for pool rejection |
| --- | --- | ---: |
| [coinReads](../Hence/IR/Auto/Batch/JournalFunding.lean) | Ordered reads of covered coin cells | 5 |
| [lpReads](../Hence/IR/Auto/Batch/JournalLeaf.lean) | Reads of LP `totalSupply()` | 5 |
| [moveFrames](../Hence/ThreePool/MoveFrames.lean) | Coin and LP reads, transfers, minting and burning | 0 |

The verifier checks that these tables and `localFrames` cover every ABI index exactly once. Each child sees the state after earlier calls in the frame. A refusal by a coin or LP token produces an empty revert at the pool, even when the child returns a typed error. At the sufficient budget the receipt carries the exact return or revert bytes. On success the encoded DSL state determines the new values of the declared pool slots. Every other persistent slot of the pool retains its entry value. Rejection restores the entire credited state before fee settlement, undoing earlier transfers.

To compute an outcome in Lean, use [quoteCoins or quoteShares](../Hence/ThreePool/ReadForecast.lean) for the read schedules and [quoteRequest](../Hence/ThreePool/MoveQuote.lean) for transfers. Supply the certified gas table, the pool and the logical peer state at the end of the prefix. These functions run before the new receipt is available.

* `some (.done result)` predicts a successful return with encoded output words.
* `some (.denied bytes)` predicts a revert with those bytes and rollback before settlement.
* `none` leaves the outcome open. This may indicate a missing participant, an unsupported schedule or insufficient frame gas. The two `FundedAfter` theorems rule this out for admitted calls under the stated gas and participant conditions.

[ThreePoolForecast](../tests/ThreePoolForecast.lean) constructs the logical states from deployment, approvals and LP handoff. It also compares token balances, allowances and the child call sequence against the model. Those tests extend beyond the proof about pool storage.

A `three-pool-linked` certificate without a journal requires a represented entry state and a model of the peers. With a journal, `ReadForecast.After` and `MoveForecast.After` derive these from activation after each direct prefix covered by a separated participant book. The constructor check matches the ordered peer addresses with the four token models. Swapping two assets with the same bytecode fails this check.

The [read checker](../Hence/DSL/Fixed/StrictReads.lean) considers all single-word responses. For the sufficient budget, [infer_read_plan](../Hence/IR/Auto/Batch/ReadSuccess.lean) derives the order and number of reads on successful branches and checks that schedule against the bytecode table. Refusals may end the sequence early. Recovering from a refused child requires a different rule.

For a read below the sufficient budget, use [targetCoins or targetShares](../Hence/ThreePool/ReadBudgets.lean) with the same logical state. The DSL supplies the schedule. For each accepted target, `everyBudget` establishes that the transaction settles and at least one of three cases holds.

1. The predicted return or rejection occurs.
2. The parent exhausts its gas, with a shortfall witness and rollback.
3. The parent reverts with empty data after an underfunded child. The [child witness](../Hence/IR/Auto/Batch/ReadShortfall.lean) identifies the actual call and proves that increasing its gas to the sufficient budget would return the expected word.

The cases need not be ordered by gas. A child may run out of gas while the parent retains enough to revert. With a slightly higher budget the child can finish, leaving the parent too little gas to finish its own return. See [ThreePoolReadOOG](../tests/ThreePoolReadOOG.lean).

For the six methods that can transfer assets, use [targetMoves](../Hence/ThreePool/MoveBudgets.lean) with the logical coin and LP states. [MoveForecast.allGas](../Hence/IR/Auto/Batch/MoveBudgets.lean) selects the method from the certified ABI rows and derives the sequence of reads and writes from the DSL. Include the pool and the caller in the participant book. The journal certificate proves that every admitted request has a forecast, even at zero gas. For example, a caller may ask to exchange a coin they do not own. A refusal from the token must produce a prediction for the rejected trade. The verifier cannot skip that trade because the transfer failed.

[StrictCalls](../Hence/DSL/Fixed/StrictCalls.lean) checks each reachable call and its continuations. [OptionWord](../Hence/DSL/Fixed/OptionWord.lean) derives bounds on amounts from successful checked calculations. The `option_word` tactic finds the result being sent, follows its projection through the successful computation and checks all branches. For example, an input to subtraction still needs its own upper bound. [Independent quotes](../tests/FixedOptionWord.lean) exercise this check without any pool-specific rules. [MoveAdmission](../Hence/IR/Auto/Batch/MoveAdmission.lean) combines these checks with the certified method table and the participating token models. The resulting prediction admits the same three outcomes at the actual gas budget. If a later payment fails, earlier writes roll back across the entire call tree. [ThreePoolMoveOOG](../tests/ThreePoolMoveOOG.lean) exercises this after two successful calls.

The [gas rule](../Hence/IR/Auto/Batch/ReadPlan.lean) uses the gas retained by EIP-150 even if the child exhausts its grant. A child budget of at least 2,048 gas leaves 32 gas for the read rejection path. For [writes](../Hence/IR/Auto/Batch/MovePlan.lean) a budget of at least 2,944 leaves 46. The current profiles cover these thresholds within the listed budgets. For example, 488,022 gas suffices for `remove_liquidity` when the last `burnFrom` fails for lack of LP shares, after three successful transfers.

For example, discarding the first deposit leaves LP supply at zero. The listed budget of 271,948 gas plus 5 suffices for `get_virtual_price()` to revert with empty data. After a retained balanced deposit, the method returns `10^18` at the listed budget. For `exchange`, 427,147 gas covers both a successful swap and a slippage rejection after a successful `transferFrom`. In the latter case the user keeps the transferred tokens. Use receipts to measure actual gas consumption.

In field `replay.journals.inputs.automatic`, the scope of [JournalReplay.Explained](../Hence/IR/Auto/Batch/JournalDirect.lean) is indicated. For any sequence of direct queries with a zero value and without a separate calculation of fee, the engine outputs the execution and projection on the DSL pool from the input data. Allowed any data for the pool and base tokens, LP allowed selectors 13 local methods. Gas, transaction start and result saving can be changed from request to request. For each base token, the theorem gives an account or presents a key conflict. Separating all keys, including LP, gives `Eligible` full tolerance. For the case of a collision, the theorem indicates conflicting keys, accounting for them is not guaranteed.

[JournalReplay.LocalHistory](../Hence/IR/Auto/Batch/JournalLedger.lean) in the `replay.journals.inputs.localHistory` field associates the same journal with a pool, three coins, and LP. For any list of direct calls after activation, you can select the sender, gas, time and save or revert the result (`keep`). Payment is zero, there is no separate fee. Pools and coins have arbitrary data. For LP, arbitrary data is allowed, including unknown selectors, truncated arguments, incorrect addresses, and additional bytes. The only exception to the `JournalReplay.requestsExcept` is the `set_name` (`0xe1430e06`) selector at 68 byte length. For a shorter entry with the same selector, a failure is proven. [Controller's certificate](../Hence/CurveLP/Wire.lean) ensures that, in the absence of a suitable local method and without exception, bytecode will end up with an empty `revert` or exhaust gas. The [LedgerMiss](../Hence/IR/Auto/Batch/LedgerMiss.lean) retains such a call in history with a precise remaining gas, no state change, and no child calls. For each of the four token books, the result is either an DSL history with a final state or a pair of different keys with a single storage address. Such conflicts are determined by real calls and do not cancel the guarantee for the pool.

[JournalABI](../Hence/IR/Auto/Batch/JournalABI.lean) checks all roles associated with the LP image, including argument types, results, and read mode. The engine itself proves the coverage of the enclosed calls and the existence of execution. No proof of `covers` or successful `driveJournal` is required. Examples of negative checks are found in [TestJournalABI](TestJournalABI.lean). To obtain this guarantee, it is enough to transfer to `--requests` an object with five CREATE entries in `deployments` and an empty `requests` list. A separate array of requests from `--replay` should not be empty.

The `replay.journals.inputs.probed` field extends the warranty for a pool and three coins to LP's arbitrary data, including `set_name`, unknown selectors, and corrupted arguments. The call must go directly to one of the five contracts. Before execution, the possibility to pay for gas and transfer ETH is checked. The engine executes queries after the designers without prompting answers. [JournalReplay.Diagnosed](../Hence/IR/Auto/Batch/JournalProbe.lean) sets the maximum executable prefix. `JournalReplay.Explained` is valid for it with condition `JournalReplay.complete`. Revert EVM, exclusive termination and cancellation of the result do not interrupt the prefix. For the selected sequence, `selected: true` means that Lean has verified the execution of all requests. Compliance with the LP model and key sharing are checked separately.

[JournalReplay.JointHistory](../Hence/IR/Auto/Batch/JournalPrefix.lean) in the `replay.journals.inputs.jointHistory` field links five contracts to one EVM log and one end state. After a verified deployment, direct calls to any of them can be alternated with arbitrary data, the amount of transfer and the price of gas. For the entire executed prefix, Lean checks the pool transitions and displays a record of each coin and LP or indicates a storage key conflict. Lack of funds or an inadmissible sender of a paid call stop the execution before the call. If the next request satisfies `Request.payable`, but the execution has stopped, Lean proves that the request is addressed to LP, has passed the initial ABI check for `set_name`, the current issuer is different from the pool, and a precompile is found in the tree of that request. The usual revert is included in the verified prefix. For the request that stopped the execution, and all subsequent transitions are not proven. CLI only accepts the history as a whole.

#### ThreePool histories

Every linked history and constructor scenario requires [ThreePool.Launch.Supports](../Hence/ThreePool/Launch.lean) for the exact pool initcode and runtime and the coin and LP creation images. The verifier checks two things. The law must hold for every accepted installation. The submitted five constructors must also pass the check, even with an empty request list. Look for `activation.launch` under `scenario` or `replay` in the JSON report.

The caller supplies the deployment addresses. Lean executes all five constructors, checks the peer code and initial balances, and assigns coin roles in the order encoded by the pool constructor. Priced deployments must cover each gas advance from the opening balances. Recorded histories omit creation prices. The proof starts before the first trade. Subsequent requests still have to satisfy the participant, funding and call conditions below.

[JournalReplay.Participants.Closed](../Hence/IR/Auto/Batch/JournalClosed.lean) gives a way to establish key separation before executing the requests after handoff. Choose a finite address list. Check `Participants.ready` once for the LP allowance pairs, all three coins' balance and allowance cells and the required creators. Then use `Participants.admit` on the root requests. The first must be a retained ordinary LP call that hands the issuer role to the pool. The remaining direct requests can use any calldata and frame gas. A request sent directly to the LP cannot impersonate the pool. [Budget.check](../Hence/IR/Auto/JournalBudget.lean) reserves each sender’s total call value and full gas limits at the submitted prices, starting from the balance after deployment. A free call with zero value needs no reserve. A revert can return value and unused gas. The check ignores future refunds and incoming payments, so it may decline a sequence that could execute. The verifier still checks the selected journal separately.

For every finite admitted list the five contracts have a common execution, with one record per request. Reverts and discarded subtrees still count. The proof accounts for the pool state, coin balances and allowances, LP program and final issuer without a later key-conflict alternative. Individual requests can still revert. An unadmitted list can use the more general journal checks.

For a journal starting at activation, inspect `replay.journals.inputs.ordinaryHistories.appliesToInputs`. The `Participants.admitDecoded` check uses the same participant and funding tests without requiring a handoff. An empty journal is valid. For every admitted list, `Participants.closedDecoded` gives one receipt per request and a common history for the five contracts. The final issuer may change.

The restriction concerns a direct LP call to `set_name(string,string)` with zero value. The reader requires a 68-byte head including the selector, two valid slices bounded by 64 and 32 bytes, and at least 290 gas at frame entry. When any check fails, the bytecode stops before calling the issuer. These requests qualify even if the issuer is a system address. Valid slices may share a tail. A well-formed call at exactly 290 gas is already outside this admission rule. The threshold covers reaching the method body. Execution can still fail afterwards. Use handoff mode to cover calls that may reach the issuer.

The CLI reports `replay.journals.inputs.closedHistories.appliesToInputs` for the selected requests. [Participants.derive](../Hence/IR/Auto/Batch/ParticipantInputs.lean) builds the address list from creators and root inputs, including addresses in discarded requests. For example, six addresses require 36 LP pairs and 42 cells per coin. The `addressBook` field is a separate check derived from actual visits. Its address list can be smaller.

[JournalReplay.ParticipantFrames](../Hence/IR/Auto/Batch/JournalParticipants.lean) binds the child calldata in the same history. For every observed child of a direct request to the pool or a coin, every ABI address argument is the parent's caller or the contract handling that request. The child receives zero native value. The check includes reverted calls and only covers the executable prefix. LP roots are outside this rule. See `replay.journals.inputs.participantFrames` for its scope.

[JournalReplay.StableRole](../Hence/IR/Auto/Batch/JournalHandoff.lean) closes the case of a regular launch. The first successful saved LP call immediately after deployment must install the pool by the issuer. The `replay.journals.inputs.stableRole.confirmedInTrace` field indicates whether Lean has confirmed such a transmission on the original track. When passing another list through `--requests`, this feature still refers to the original track. The theorem applies to any first call that satisfies `handoff`.

After that, any finite sequence of direct requests to the five contracts is allowed when `Request.payable` is executed in the state before each request. To verify this condition, `affordable` takes into account fees and refunds already written off. No re-execution is required for free zero-sum calls. In a direct request to LP, the sender must be different from the pool address. For enclosed calls, the methods available from the pool code `totalSupply`, `mint` and `burnFrom` are checked. Lean checks the protection of the `issuer` field by describing methods including `set_minter`, and takes into account reverts and `keep=false`. The result is the execution of the entire sequence with the preservation of the issuer or proof of the match of slots of two different pairs of LP allowances. The conditions for separating the keys of coins to account for their balances are retained.

[JournalReplay.AfterSetup](../Hence/IR/Auto/Batch/JournalWhole.lean) combines these findings. For any such series, the Lean gets a complete history of all five contracts on a single journal with a total final state, or two conflicting LP keys or coins. The existence of the series is derived from the launch conditions. In `journals.inputs.afterSetup.appliesToInputs`, CLI shows the result of computing `setupScope` to Lean for **chosen** queries. This field may be different from `confirmedInTrace`. For example, if the first query is discarded or there is a reading before the role is transferred, the area of this theorem does not fit. Verification of specific receipts and the `JointHistory` theorem are retained.

For submitted requests, the certificate also contains [JournalReplay.SelectedNetwork](../Hence/IR/Auto/Batch/JournalWhole.lean). The approval covers every request from the list, even if the first call reads the state or reverts. Pool, three coins and LP use one performance log and one final state. The verifier determines that the slots for the different keys reached are separated. In the report, this result is in `journals.inputs.selectedNetwork`. It refers to the selected history and does not require the transfer of the issuer role at launch.

[JournalReplay.PrefixHistory](../Hence/IR/Auto/Batch/JournalPrefix.lean) in the `replay.journals.inputs.prefixHistory` field reconstructs the LP history on the same maximum prefix, including all 14 methods. Enough direct calls. Paid calls require `keep=true` and credit checks. Free zero-sum frames allow for arbitrary sender and `keep=false`. For each sequence, Lean receives either a history with a representation of the final state or two different permission keys with a single storage address. [Route checks](../Hence/IR/Auto/Batch/JournalRoutes.lean) re-introduces the valid pool calls from the state prior to each call. [General mechanism](../Hence/IR/Auto/Batch/JournalExtension.lean) accounts for successful, cancelled and unsuccessful executions on the same receipt.

With `set_name`, [TextSource.Audit](../Hence/IR/Auto/TextAudit.lean) links the request address to the current `minter`. If the child frame is created, it is `STATICCALL owner()` with the original state before recording. The entire subtree is readable, including possible reentrancy to LP. Success requires that the actual response allow the record to be sent. When `minter` points to a pool, an owner check on the pool model is additionally valid. [Reentrancy test](TestJournalSelfProbe.lean) compares the canceled and saved `minter` shift, the reference to the LP itself, and the stop on the precompile. A universal prefix statement does not require call isolation. To convey a specific history, CLI also applies the more stringent `SelectedWriter` and `Dialogues` checks described below.

If you fail, `Request.payable` CLI rejects the certificate with the query index and the `Unpayable request` message. If the execution is interrupted on a valid request, CLI rejects the certificate and displays the index of the first unsupported request from scratch, the destination address, selector, and the `minter` LP value before the attempt. In a verified deployment, the theorem requires a precompiled contract in the tree of that request. His exact address does not follow from this conclusion. For the input LP with the received header `set_name`, it is further proved that the stop point `minter` differs from the pool address. Deployment error or access to an off-network address is not covered by this diagnosis.

For a separate check of the selected LP call list, theorem `JournalReplay.Catalogued` starts counting from the verified state after creation. It automatically selects key pairs for the entire sequence. Each LP frame is required to conform to one of 13's local methods, including nested calls and canceled attempts. In the `replay.journals.inputs.lp` field, the `covered` feature means that [JournalReplay.Partitioned](../Hence/IR/Auto/Batch/JournalPartition.lean) has proven this condition on current build requests. Both counters must be zero. `setName` includes requests with an `set_name` selector, even with an incomplete header. `malformed` includes other direct queries that don’t pass ABI. For them, an empty revert or proven exhaustion of gas to child calls and records is permissible. Correct request, rejected due to the condition of the contract, is retained in the account of its method.

The `replay.journals.inputs.lp.combined` has an extended [JournalReplay.Writable](../Hence/IR/Auto/Batch/JournalWriter.lean) warranty. It links local methods and direct `set_name` calls to a single LP model throughout the journal. For any valid `coversWriter`-coated sequence, a successful name change implements a record from DSL over decoded strings. If you make an error or cancel a request, the next call sees the previous state. In the end, the compliance of the storage of the final model is proved. For selected queries, `JournalReplay.SelectedWriter` checks the coverage itself. `set_name` nested and LP reentrancy are excluded from `set_name`. Direct out-of-catalog entry without a full header is allowed with empty `REVERT` or proven gas exhaustion. In both cases, no child calls and a full revert are required. The reason for the revert and the compliance of the actual response of `owner()` are verified separately.

`combined.authorization` field refers to [JournalReplay.QueryWriterHistory](../Hence/IR/Auto/Batch/JournalPolicy.lean). For each completed history that `ServiceRoots.Admits` allows, the verifier restores the pool state before each direct LP call. If the issuer's address in LP's storage matches the expanded pool address, `set_name` either ends up making an error prior to an external request, or makes exactly one `STATICCALL owner()`. If successful, the pool is unlocked and the sender matches the owner in response and in the pool model. This is also true for the subsequent cancellation of the result. Key separation and `coversWriter` are used to verify the entire sequence of changes LP. These conditions are not required to verify the pool response. After a change of issuer, the pool owner guarantee does not apply to the response of the other contract.

A separate `JournalReplay.divergence` check maps responses, events, and state to the DSL pool, LP, and three tokens. In the case of `set_name`, the token request and the pool response are verified. Even if the call is canceled, its internal execution is checked. If the string goes beyond the declared boundaries, the check requires an empty revert or confirmed gas shortage before accessing the pool. An unsupported parameter scheme or a model conversion error stops the issuance of the certificate. This is a computational check of a particular sequence. For another list, it needs to be repeated.

If there is a shortage of gas in the LP method, before the first child call, `LeafBudget` checks the stop location. A repeated step from the same state with the additional gas must execute the instruction. After an external request, [QueryBudget](../Hence/IR/Auto/Batch/QueryBudget.lean) reproduces nested calls with the original budget, checks the order of answers, the exact list of executed records and their revert. Only the stopped instructions receive additional gas. External reports of exhaustion of gas in itself prove nothing.

For an aborted call, the pool [check-in](../Hence/IR/Auto/Batch/JournalReplay.lean) compares the part of the action already performed with DSL. Each `STATICCALL` or `CALL` child with zero ETH must match the sender, address, mode, and arguments. The verifier substitutes the actual answer and checks the next call. It is possible to interrupt the action only with confirmed exhaustion of the gas. The revert records of each contract regarding **poolside** status, event recovery and gas return meter are checked. Child calls are supported without further calls. In normal success or `REVERT`, the action must be completed by DSL. These checks refer to the selected sequence of requests.

In `replay.journals.inputs.lp`, the `setName` field counts all `set_name(string,string)` calls. [Certificate `JournalReplay.Dialogues`](../Hence/IR/Auto/Batch/JournalDialogue.lean) distinguishes between the following cases.

* `dialogues.count` takes into account requests to the pool. Both ABI declarations are checked, including the type of result, the single isolated `STATICCALL owner()`, the match of observation with the frame, the state of the pool and the response to its DSL. `dialogues.exhaustedAfterQuery` specifically states how many of these cases the parent has exhausted gas after the request. The `dialogues.exhaustedInQuery` meter highlights among these instances of gas shortage within the request itself. For them, the initial budget of the attached frame, the reason for its stop and the revert of permission for DSL are checked. The case is covered when the parent has also exhausted the gas.
* `dialogues.noCode` takes into account requests to a normal address without a code. For example, before transferring authority to a pool, the issuer of LP may be its creator. Lean checks for the absence of code at the beginning of the attached frame and excludes precompiles. Zero byte returns are not acceptable for an `address` response. The LP method must reject such an answer and roll back without records or events.
* `dialogues.deniedPeer` takes into account failures when requesting an unknown method from a deployed contract. The `dialogues.deniedSelf` subset allocates calls to the LP itself. The engine checks the absence of a method in the recipient model, the only `STATICCALL` nested without descendants and state changes, as well as the revert of the parent. Both fields appear at non-zero counters.
* `dialogues.rejectedBeforeQuery` takes into account failures in decoding, checks for empty revert, no observed calls, events and records in normal and transient storage.
* `dialogues.exhaustedBeforeQuery` takes into account stops due to gas shortages prior to the first request, including during decoding.

When referring to the issuer, the engine executes the LP method with a decoded response from the same frame. Revert of the caller and cancellation of the entire attempt do not exclude it from the test. For an arbitrary journal, this certificate does not apply.

The [stand-alone](../examples/pools/ThreePool.requests.json) has enough input, no node and no receipt archive.

```sh
hence build Hence/DSL/ThreePool .work/PoolScenario \
  --engine three-pool-linked --trust native --requests examples/pools/ThreePool.requests.json
hence verify Hence/DSL/ThreePool .work/PoolScenario \
  --engine three-pool-linked --trust native --requests examples/pools/ThreePool.requests.json
```

JSON has two arrays. In `deployments`, once specify the roles of `coin0`, `coin1`, `coin2`, `lp` in order of deployment, then `pool`. Each record must have `role`, `from`, `to`, `input` (constructor arguments only), `gasLimit` and `timestamp`. Addresses and senders are set by the environment. Calculating addresses by nonce and calculating ETH for gas outside of this model. [Lean calculates receipts](../Hence/IR/Auto/Batch/ProjectInputs.lean) from bytes of creation, checks the address occupancy and the choice of providers by the constructor. The `requests` array begins immediately after the pool is created. It involves the transfer of LP issuance rights and the permission of tokens if they are needed by the script.

`scenario.journals.inputs.execution` displays the cost of deployments and the result of each request. For the call, the status, output bytes, number of child calls and events, the cost with the basic transaction fee and the `keep` feature are indicated. In `keep: false`, the result of the trial execution is given before the changes are canceled. The report data is used for diagnostics. The certificate verifies the inputs, execution and compliance of DSL. In the example, the quote is 999600. The exchange with such a minimum reverts, with a minimum of 999599 the balance increases by 999599. The reason is [retaining-committee](../Hence/DSL/ThreePool/Math.lean) relative to the conversion into units of the token.

To test [quotations](../examples/pools/ThreePoolRules.lean) on the model itself, run the next command from the dependency environment in `requirements-solvers.txt`. Specify the new name of the output file. Use only trusted local Lean files, as Lean executes commands in them.

```sh
hence prove examples/pools/ThreePoolRules.lean --engine alpha \
  --relation ThreePoolRules.quoteBound --trust z3 --out .work/QuoteBound.lean
hence prove examples/pools/ThreePoolRules.lean --engine alpha \
  --relation ThreePoolRules.noOvershoot --trust z3 --out .work/Bounds.lean
hence prove examples/pools/ThreePoolRules.lean --engine alpha \
  --relation ThreePoolRules.monotoneRamp --trust z3 --out .work/Monotone.lean
```

For any state equal to the amount actually received, one pair of coins, the same gain and fee up to 100%, the two successful functions satisfy `paid ≤ quote ∧ quote ≤ paid + 1`. Here, `paid` is the amount the pool commissioned to transfer. The input fee of the token can change the amount received by the pool, and the output fee can change the transfer to the recipient. The property limits the difference between specific formulas `getDy` and `exchange` in a single exchange. It does not limit the accumulated error of a series of transactions and does not guarantee the success of the call itself.

Two more rules test the smooth change in `A` gain. In a successful calculation, the value lies between the initial and the target. For any two successful reads at different times, the value of the schedule moves monotonously towards the goal. Rounding can leave it in place.

`--relation` takes the name of the `Prop` definition. In the premises, indicate successful calculations of the form `f ... = some result`. [Autoprover](../Hence/Automation/Checked.lean) discloses the functions called and their arithmetic operations. Coinciding opaque computations, such as solving a pool equation, give the same result. First, Lean tries linear arithmetic. Optional `--trust z3` and `--trust cvc5` allow you to transfer the remaining target to the selected solver. `unknown`'s response stops the check. Next to the proof, an `.trust.json` file with the used requests and their hashes is saved in trust mode. Other examples are given in [test](../tests/CheckedPaths.lean). This mode works without the bytecode package.

The `hence build` and `hence verify` commands also accept `--requests` along with `--replay` for the `three-pool-linked` profile. The next command checks the standard history and, from the same boundary, executes one additional scenario after the first five deployments. In it, a direct request for `name()` goes to LP before transferring authority to the pool.

```sh
cat >.work/requests.json <<'JSON'
[{"from":"0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266","to":"0xcf7ed3acca5a467e9e704c703e8d87f634fb0fc9","input":"0x06fdde03","frameGas":400000,"timestamp":1700000060,"keep":true}]
JSON
hence build Hence/DSL/ThreePool .work/LinkedInputs \
  --engine three-pool-linked --trust native \
  --replay bench/results/three_pool --requests .work/requests.json
hence verify Hence/DSL/ThreePool .work/LinkedInputs \
  --engine three-pool-linked --trust native \
  --replay bench/results/three_pool --requests .work/requests.json
```

To save the proof itself in a separate file, use the same entry list.

```sh
python3 scripts/verify_three_pool.py Hence/DSL/ThreePool .work/PoolInputs \
  --export --link-peers .work/Inputs.lean --native-images \
  --replay bench/results/three_pool --requests .work/requests.json
```

By default, each element of the array opens a new transaction with zero payment. `frameGas` specifies a frame budget with no underlying transaction cost. With `keep: false`, the state returns to its original state and after a successful call. Response fields and enclosed calls are prohibited. The number of requests and the SHA-256 file are available in `journals.inputs`. The gas in receipts refers to the history of `--replay`.

For each `execution.calls` element in `execution.receipts`, events and nested calls are available on the same index. `logs` includes the address, topics, and event data that survived the call. In `children`, nested calls go in the order of frame entry, including branches that later rolled back. For `DELEGATECALL`, the `value` field is equal to `null`, as the command inherits the value from the parent frame. With `keep: false`, the result of the simulation is visible, and the state for the next step remains the same. This report is used to check with the EVM client. Lean independently checks the execution of the original requests.

To verify the payment of gas in a scenario without `--replay`, you can add an object `balances`. Its keys are addresses in 20 bytes, values are sums in wei. The rest of the accounts start from zero. The `gasPrice` call is created via `Request.funded`, requires `keep=true`, and can include `value` and `accessList`. The price is set in wei per unit of gas. Even at zero price, it is verified that the sender does not have the code. Before the call, there should be enough funds for `value` and the entire gas limit, taking into account the calldata and the access list. When revert, ETH and the remaining gas are returned to the sender.

In each line `deployments`, you can also specify `gasPrice`. Then `balances` sets the state to the first CREATE. Each sender must pay for the entire `gasLimit` in advance. After successful creation, [settleCreates](../Hence/IR/Auto/Batch/ProjectInputs.lean) returns the cost of unused gas to the sender. Constructors are local, get a zero ETH, don't call other contracts, and don't read balances. Therefore, the engine calculates their receipts separately and transfers the balances at the time of activation of the network. The `creationPaid` check compares these with the expense of each receipt and the balances that start the calls.

The next example adds payment to all deployments and saved calls, and the last request tries to pass 1 wei to LP and must roll back.

```sh
python3 - <<'PYTHON'
import json
from pathlib import Path
data = json.loads(Path("examples/pools/ThreePool.requests.json").read_text())
calls = data["requests"]
data["balances"] = {calls[0]["from"]: 10**18}
for deploy in data["deployments"]:
    deploy["gasPrice"] = 3
for call in calls:
    if call["keep"]:
        call["gasPrice"] = 2
calls.append(dict(calls[0], value=1))
Path(".work/priced.json").write_text(json.dumps(data))
PYTHON
hence verify Hence/DSL/ThreePool .work/LinkedInputs \
  --engine three-pool-linked --trust native --requests .work/priced.json
```

For these five contracts, all methods reject payment in ETH. [JournalReplay.Balanced](../Hence/IR/Auto/Batch/JournalCheck.lean) verifies for the selected history the equality of `final + Σ(gasUsed × gasPrice) = initial` for each sender, network address and account with a given initial balance. `scenario.journals.inputs.execution.funding` shows account balances from `balances` before the network was created, after the last CREATE, and after all calls. The fee is debited only in the lines from `gasPrice`. The model takes the effective price as input, does not calculate the allocation of fee between the validator and the incineration, and does not verify signatures and transaction numbers.

`replay.activation.interleaved` describes the additional theorem `ProjectReplay.MixedFromActivation`. For asset accounting, the LP direct call set is limited. It includes all ABI selectors except the `set_name`, which triggers an external contract. For the remaining allowed inputs, the autoprover checks the absence of nested calls using the installed bytecode. Direct transactions with tokens can change their state, but leave the pool storage unchanged.

[ProjectReplay.TokenAccounting](../Hence/IR/Auto/Batch/MixedTokens.lean) associates the same executions with models of the three underlying tokens. Direct transactions with the token and nested calls from the pool consistently update one model of the token. The revert of the parent restores it. When deploying the pool, the tokens’ bytecode, initial balances and permissions, as well as the absence of collisions between different keys are checked. From the example, a set of keys is taken, including calls inside rolled calls. For any number and order of calls with these keys, the proof does not require re-checking the state between transactions. Amounts and gas can change. For new keys, it is enough to check `prepared` on the extended set in the same initial state. The terms of the scope are reflected in `replay.activation.interleaved.scope`.

[ProjectReplay.ProfileAccounting](../Hence/IR/Auto/Batch/ProfileHistory.lean) binds LP to the model after any boundary of such a sequence. At the selected point, a correct representation of the state of LP is required. When all pairs are represented, [directory](../Hence/CurveLP/Catalog.lean) allows direct and nested references to 11 methods with zero payment and correct ABI arguments. These are `totalSupply`, `mint`, `burnFrom`, `balanceOf`, `allowance`, `transfer`, `minter`, `decimals`, `set_minter`, `name` and `symbol`. Including the authority to change the issuer and ABI lines from packed fields are checked. For an arbitrary partial set of pairs, the original catalog of the first three methods is retained. None of these 11 methods record permissions. Conditions are verified by actual inputs, including calls within cancelled operations. Outputs, gas, events, state changes and reverts follow from bytecode execution. `replay.activation.interleaved.lpAccounting` indicates how many calls in this example satisfy the input condition after the last direct call to LP or the creation of a pool. In the standard transaction history, there are 6 such 13 calls.

In `lpAccounting.writable`, `approve` and `transferFrom` are added to these 11 methods. The certificate covers any finite [multiple pairs of permit holder and recipient](../Hence/IR/Auto/Batch/LedgerDomain.lean) for which the difference between slots of different pairs has been verified. All references to `allowance`, `approve`, and `transferFrom` must fall into the selected set. In `approve`, the owner is determined by the sender of the current call, including the nested call in the cancelled transaction. The amount and number of calls are not fixed. A general assumption about Keccak injectability is not required. For `transferFrom`, the key is formed by the owner of the first argument and the sender of the call. The branch is also checked without debiting the issuer’s permission or unlimited limit. For both branches, the key must be included in the verified set.

For the `lpAccounting.writable`, the Lean also collects multiple pairs from local LP calls after creating a pool, checks key sharing and validation of inputs. The plurality of catalog selectors and playback models must match and contain 13 of different selectors. In the standard history, 14 has verified calls after transaction 5, including direct `set_minter`. The number of requests is indicated in `writable.sampledVisits`. The `set_name` method with external call is not included in this catalog.

[ProjectReplay.Initialized](../Hence/IR/Auto/Batch/ProfileStart.lean) removes the presupposition that LP is conceivable at points in `lpAccounting.initialized.starts`. In a standard example, this is creating a pool in transaction 5 and assigning a pool by the issuer through `set_minter` in transaction 6. [SlotShield](../Hence/IR/Auto/Batch/SlotShield.lean) checks the execution of the LP constructor and local customization calls. Each entry must lie outside the balance and allowance ranges. Therefore, all balances and permissions are zero, including keys that are not found in receipts. [LP adapter](../Hence/CurveLP/Bootstrap.lean) compares issuer, zero output, and metadata. From each verified point, arbitrarily long mixed series can follow, with the same root call constraints and actual LP inputs. The terms of the keys and the status of the remaining tokens remain in force.

The `replay.tokenModel` and `scenario.journals.inputs.tokenInstances` list three coins for which the engine plays `DSL.Examples.Token`. [ServiceTrace.projectToken](../Hence/IR/Auto/Batch/ServiceLeaves.lean) collects all requested balances and permission pairs from direct and nested calls. For `transferFrom`, a specific call sender is used. Even zero reads and calls within the cancelled transaction are checked. With the same code, each coin has its own fortune. Reconciliation covers the selected history and all the records in it.

For specified receipts, `replay.lpModel` further checks [LP](../Hence/CurveLP/Replay.lean) from the moment it is deployed. [LeafReplay](../Hence/IR/Auto/Batch/LeafReplay.lean) reproduces the call tree on the same bytes and compares results, events and status at frame boundaries. Each copy has a separate model. A successful nested call changes it until the next call, the parent's revert restores the condition. The packaged metadata, issuer, release, balances and allowances in the sample from the history and all the keys that the model recorded are checked. When physical slots match, the check ends with an error. A regular profile takes 13 techniques, including reading lines. Unknown selectors and too short requests are rejected. For another history, this LP test needs to be repeated.

If there is a direct LP `set_name(string,string)` call in history, the CLI automatically plugs in the 14 method to verify that history. `replay.lpModel.queries` displays the number of such calls and the verification conditions. The limits on the length of the name and symbol are 64 and 32 bytes. The decoder independently checks the offsets and lengths of both rows. They can refer to a single piece of data. Alignment of displacements and filling to the word boundary is not required, and bytes outside of both lines do not affect the result. [StaticQueries](../Hence/IR/Auto/Batch/StaticQueries.lean) verifies the actual `STATICCALL` with the announcement in DSL of the token. The receiver must be a deployed pool. Its own DSL determines the acceptable response to `owner()`. Internal calls from this reading are prohibited. When a name is shortened to 32 bytes, its value is determined by the length and first word. The unused second word may retain its original meaning.

The universal directory for `MixedFromActivation` still excludes `set_name`. The `lpAccounting.writable.sampledVisits` counter only includes inputs from 13 local methods.

The research packaging command `python3 scripts/release.py --linked` requires the [historical benchmark inputs](../bench/README.md#reproduce-the-historical-inputs) and runs checks on Cancun Anvil. It checks the hashes of the already assembled ThreePool and adds bytecode LP and coins from the same revision to the temporary copy. For a separate run, the `.work/PoolTrace` package collected above from the `--engine three-pool-linked` will suit.

```sh
python3 scripts/test_three_pool_queries.py .work/PoolTrace
python3 scripts/test_three_pool_empty.py .work/PoolTrace
python3 scripts/test_three_pool_owner.py .work/PoolTrace
python3 scripts/test_three_pool_exhaustion.py .work/PoolTrace
python3 scripts/test_three_pool_child_gas.py .work/PoolTrace
python3 scripts/test_three_pool_payout_gas.py .work/PoolTrace
```

`queries` verifies line decoding, failure to an outside sender, and substitution of pool response. `empty` verifies requests to the issuer without a code before transferring the role to the pool and rejects the substitution of a precompile or third-party contract. In `owner`, the pool remains the issuer. The test checks the discarded change of ownership, cancellation of the application and successful transfer of rights after a delay. The former owner loses the right to the `set_name`, the new owner gets it. The previous `owner()` response cannot be inserted into the receipt. The `exhaustion` test checks Anvil for gas shortages before the request, after a successful response, and after two entries in storage. The `child_gas` test checks two adjacent limits at which `owner()` ends with zero balance. With 2 323 units of gas, it does not return the answer, while with 2 324 it returns the owner’s address. These `--trust native` checks cover specific histories and do not extend the universal directory.

[Payment test](test_three_pool_payout_gas.py) verifies `withdraw_admin_fees()` after directly transferring seven units of the token to the pool. At this state, with the 40 852 frame budget, all four external calls are successfully completed, but the pool cannot remove the lock. Translation and event are cancelled. At 40 853, the payout goes through. To check the substitution in the journal itself is [Lean regression](TestJournalPaymentGas.lean).

### Verification of formulas and external contracts

Both ThreePool profiles accept a [fee rule](../examples/historical/ThreePool.hence), [proposal limits](../examples/historical/ThreePool.md#set-limits-on-proposals) and optional getters in one file. Declare `maxFee`, `maxAdminFee` and `adminDelay` before the rule. These constants govern queued proposals and keep the 38-method interface intact. The local verifier supplies the rest of the model. Check the selected values with `hence explain` or read `proposals` in the build and verification reports.

```sh
hence explain examples/historical/ThreePool.hence --engine three-pool-linked
hence build examples/historical/ThreePool.hence .work/Priced --engine three-pool-linked --trust native
hence verify examples/historical/ThreePool.hence .work/Priced --engine three-pool-linked --trust native
```

The [default rule](../Hence/DSL/ThreePool/ThreePool.hence) is `checked lpRate(fee: UInt) = fee * 3 / 8`. In `x * n / d`, both coefficients may be constant expressions, as in `fee * (300 + 1) / (8 * 100)`. Each intermediate value must fit 256 bits and the denominator must be positive. The [Lean checker](../Hence/DSL/Checked/Scale.lean) relates the calculation to the approved source for every argument, including overflow. Replacing `3 / 8` with `6 / 16` changes the overflow boundary. The certificate leaves the economic choice of rate to you.

Local names in a `let` binding apply within the rule. The compiler can substitute their values directly.

```text
contract ThreePool {
  checked lpRate(fee: UInt) {
    let numerator = 300 + 1
    let denominator = 8 * 100
    return fee * numerator / denominator
  }
}
```

Set `const pairedDecimals = 8` before `lpRate` for assets with 18, 8 and 8 decimal places. The default is 18, 6 and 6. The compiler derives `reserveMultipliers` for prices and settlement. See [reserve units and a replayable exchange history](../examples/historical/ThreePool.md#change-reserve-units).

An optional second rule, `checked charge(amount: UInt, rate: UInt) = amount * rate / 20000000000`, changes the denominator used for quotes, settlements, liquidity fees and admin accrual. See the [six-direction exchange test](../examples/historical/ThreePool.md#change-the-fee-denominator). The CLI reports this divisor in `charge.denominator`. For [rounding up](../examples/historical/ThreePool.md#round-fees-up) use `(amount * rate + 19999999999) / 20000000000`. A nonzero offset appears in `charge.bias` and must be smaller than the divisor.

Use [`checked swapOutput(delta: UInt)`](../examples/historical/ThreePool.md#change-the-swap-rounding-rule) after the rate rules to adjust the normalized reserve difference before swap fees. Its default is `delta - 1`. Run `hence explain` to see the folded expression.

To expose an existing field, add a line such as `external view paused() = killed` after the rule and before the closing brace. The [extended example](../examples/historical/ThreePoolViews.hence) exports a deadline, the LP token address and the pause bit. The model supplies the return types. For an indexed field, write `external view reserve(i: UInt) = balances[i]`. The fixed length comes from the model. An index outside the collection reverts. Both profiles support up to 16 extra methods in total. The imported [Public.hence](../Hence/DSL/ThreePool/Public.hence) supplies 14 getters, three [pricing views](../examples/historical/ThreePool.md), two [guarded cancellations](../examples/historical/ThreePool.md#cancel-a-pending-proposal) and the [pause controls](../examples/historical/ThreePool.md#pause-and-resume). A custom cancellation takes no arguments and sets a writable deadline to zero after the sender check. [ThreePoolActions.hence](../examples/historical/ThreePoolActions.hence) adds a view and two guarded deadline increments. The [example with a recorded journal](../examples/historical/ThreePool.md#postpone-a-pending-proposal) shows the supported guards, checked arithmetic and indexed event. Unknown fields, duplicate names and selector collisions fail validation. See the [complete example](../examples/historical/ThreePool.md#change-the-fee-or-expose-a-field).

A change to either coefficient or to the list of views triggers regeneration in a private workspace. Verification reads candidate images from the package and compiles the approved local model. It never imports the delivered Lean files. The report includes the two coefficients and a digest of the exact source.

For a directory input, start with [Public.hence](../Hence/DSL/ThreePool/Public.hence). It declares the methods and events. Add `ThreePool.hence` to override the fee rule or declare extra views. Both files share one namespace. A view moved between files must appear exactly once. The compiler supplies the Lean libraries. If you include copies of those modules they must match the installed versions byte for byte.

A change to `Public.hence` triggers a fresh build of the pool model. The compiler supports the pool's existing typed library calls and the expressions and updates accepted by the pool generator. Unsupported actions fail the build. Verification compares the selected sources with the delivered files, even when a change leaves the ABI intact. After adding a method, include a successful invocation in a new journal to pass `--cover`.

Supply both iteration formulas `Invariant.hence` and `Reserve.hence` or use the [library pair](../examples/checked/solvers) by omitting both. You can name subexpressions inside `iterate` with [`let`](../examples/checked/solvers/factored/Invariant.hence) and rename parameters while preserving their positions.

```sh
mkdir .work/PoolSource
cp Hence/DSL/ThreePool/Public.hence .work/PoolSource/
cp examples/checked/solvers/factored/*.hence .work/PoolSource/
hence explain .work/PoolSource --engine three-pool
hence build .work/PoolSource .work/Factored --engine three-pool
hence verify .work/PoolSource .work/Factored --engine three-pool
```

When checking the package, Lean analyzes the selected files. After substituting the names, the number of arguments, the order of operations, the constants, the accuracy and the limit of iterations must match. In particular, the transfer of division through multiplication can change rounding or cause overflow. [Rule of verification](../Hence/IR/Checked/Replacement.lean) does not allow such a replacement. In both profiles, the correspondence of the formulas is checked by the Lean kernel.

In `three-pool-linked` mode, the build adds `curve_lp.runtime.hex` and `token.runtime.hex` files to the package. When checked, Lean receives bytes of both files from the package. The `runtimeSHA256` field contains bytecode hashes in the order of roles, while the `sha256` field contains file hashes. `trust.additional` lists four bytecode comparisons and role match checks performed through `native_decide`. To check the package of the entire pool, you can not change the mode and omit some files.

The theorem requires the matching of the installed code with these images, the correct representation of states and the separation of keys. The three addresses of the coins use independent states. The `--gas` flag displays the [sufficient limits for all 38 methods](../examples/historical/ThreePool.md) along with the terms of application. Embedded calls require supported execution and DSL-compliant token responses.

For LP, `ThreePool.Linked` includes [testing of dynamic arguments](../Hence/CurveLP/Arguments.lean) of the `set_name` method. It applies to any data with a valid call header, any gas and any storage. [General rule](../Hence/IR/Auto/Dynamic.lean) checks for relative displacements, lengths from DSL, and data availability, including for matching or unaligned biases. If the line does not fit, the call is rolled back without child calls, with a lack of gas, an exception occurs. Otherwise, [frame-check](../Hence/IR/Auto/DynamicFrame.lean) confirms the positions and lengths of both rows in the stack before preparing the owner's request. [External request rule](../Hence/IR/Auto/DynamicQuery.lean) associates the first action of DSL with the address from the slot `issuer`, the selector `owner()` and the flag `STATICCALL`. For the presented address, it outputs the execution before the return of control to the parent, taking into account the warming up, the remaining gas, the failure in depth and the arbitrary result of the child call. Prior to the control transfer, the status of accounts and storage do not change. Unsupported child code execution gives `none`. [Verification of response](../Hence/IR/Auto/CallerGuard.lean) associates the result of `owner()` with `require` from DSL. One full word equal to the address of the sender is enough. Child call revert, incomplete word, non-zero senior bits and someone else's address do not allow recording. Remaining gas, revert and observations are taken into account. [Certificate of record](../Hence/IR/Auto/TextExecution.lean) associates both decoded strings with the DSL transition for any successful call when the LP state is correctly represented. Invariant, the representation of balances and allowances in a given key area, and the event log are stored. For errors, DSL responses and gas behavior are separately checked. Unsupported external code can still give `none`.

[Eligibility check](../Hence/IR/Auto/TextProvider.lean) does not require the veracity of LP balances. After any valid prefix in `QueriesFromActivation` for the next direct `set_name` call with the received header, the actual address from slot `issuer` is checked. If it is equal to the address of the deployed pool, the call ends in the EVM model and success requires the removed lock pool and match the sender with the current `owner` to DSL. This is a necessary condition for success. If you change `issuer` to another address, you cannot apply the certificate of the original pool to it. The generator receives a selector, tariff and address field from the getter certificate. The pool and LP must be outside the precompilation range.

In `market-slices`, for a successful direct exchange, verification links [read-in reserve and price](../Hence/IR/Auto/ServiceSuccess.lean) to [payment and result](../Hence/IR/Auto/ServiceTradeResult.lean) of a single execution. The order of calls, the token response, the return of change, the event, the returned bytes, the removal of the lock and the safety of the pool storage are checked. For an external token with one ABI, a successful response does not guarantee the funds will be credited. For an acceptable state with the same token address, [propeller](../Hence/IR/Auto/ServiceTradeHistory.lean) checks the result of the initial action through `Program.admits`. Responses to external calls are taken from the EVM execution. This applies to all eight direct methods and ETH reception. For eight exchanges through the second pool, [check-up](../Hence/IR/Auto/ServiceRouteModel.lean) also takes into account pool selection, factory response and second pool quotation, price caps, and responses to both payments if necessary.

In JSON for `market-slices`, the `coverage.checkedFields` field groupes the full ABI signatures into [certificate](../Hence/Market/Replay.lean) fields. The `swap` group includes eight direct exchanges and `receive()`, the `routedResult` group includes eight exchanges through a different pool. For both groups, the result of a successful call is checked. For `liquidityRun.success`, the stages of issuing and redemption of shares are checked.

`coverage.interactionFailures` covers the 23 entries that call another contract. These are both liquidity methods, all sixteen swaps, four price quotes and `receive()`. The [checker](../Hence/IR/Auto/ServiceInteractionProbe.lean) starts at PC zero with the installed bytecode, journal and frame. It follows the executed branch and checks the pool’s own `CALL` and `STATICCALL` instructions. Failures caught inside a token or peer, including calls made by delegated code, do not trigger the rule.

| Outgoing request | Accepted result |
| --- | --- |
| Factory lookup | Successful return with a clean ABI address |
| Reserve or peer price | Successful return with a full ABI word |
| Token transfer or collection | Successful return with ABI `true` |
| Peer swap | Successful return with at least one full word |
| ETH payment | Successful completion |

[Read decoding](../Hence/IR/Auto/ServiceReadResult.lean) uses the view signatures in the imported interfaces. A selector that matches several declarations is rejected only if every matching output type rejects the returned bytes. A zero address or a zero price can satisfy ABI decoding and fail a later economic check. The rule checks reply bytes and cannot establish that an arbitrary token returning `true` actually moved funds.

The verified dispatcher chooses which calls to inspect. For guarded methods a child cannot re-enter the pool and launch another request. A quote can read the same token recursively. For example, the first `balanceOf` may call the pool again, catch a nested failure and return a valid balance. Both reads can have identical addresses and calldata. The four signatures in `firstChildOnly` each have a single direct read. Lean identifies it by its position before every descendant in the execution journal.

#### Which failures force the parent to roll back?

The package binds the following rules to the same deployed bytes and [Market witness](../Hence/Market/InteractionFailure.lean). The Market conclusions require a direct installation, a valid environment, a matching model state and separated live keys. The call-specific rules additionally require an admitted, unlocked parent. They apply to any direct call, including the first and last. Each rejection restores the full entry journal. In a writable frame or a view with the [sufficient gas budget](../Hence/Market/FrameGas.lean), a rejected interaction must satisfy the source relation for an empty revert.

| State | What the verifier needs | What it establishes |
| --- | --- | --- |
| Exception at any instruction, including during ABI or lock checks | [FrameAbort](../Hence/IR/Auto/FrameAbort.lean) finds the failing instruction from byte zero or takes a reached state whose demand fails. | Rollback, zero gas remaining, earlier observations preserved exactly. The frame fails the applicable funding condition. |
| Before a call | [Scan](../Hence/IR/Auto/InstructionScan.lean) the image, starting at byte zero and skipping PUSH data. Check the shared rejection target. | Every reachable CALL or STATICCALL has a recognized continuation, including after dynamic jumps and earlier child calls. A DELEGATECALL in this image fails the scan. |
| Parent exception at the call instruction | [CallAbort](../Hence/IR/Auto/CallAbort.lean) reports missing stack arguments, insufficient gas for the call overhead, or a nonzero payment from a read-only frame. | Rollback, zero gas remaining and no new observation. A permitted, sufficiently funded Market entry cannot take this branch. |
| Local refusal before child launch | [Local refusal](../Hence/IR/Auto/ServiceLocalRefusal.lean) at a reached instruction due to depth or insufficient balance | Rollback, exact rejection gas and no new observation |
| Direct child completed with zero status | [Entered call and child result](../Hence/IR/Auto/ServiceChildRejection.lean) at a reached instruction. No condition on the returned bytes. | Rollback, exact rejection gas, the direct receipt and its entire subtree following all earlier observations |
| Direct child succeeded | Same evidence. A word or boolean handler receives fewer than 32 bytes, or a boolean handler loads a word other than one. | Same rejection guarantee. For a complete word copied to offset zero the verifier can use the returned bytes directly. |
| ABI rejects an otherwise valid word, e.g. a dirty address | [ABI probe](../Hence/IR/Auto/ServiceInteractionProbe.lean) with a supported prefix and local continuation, or a symbolic rejected receipt with `Coverage.Children`. Quotes require the first direct read. | Rollback and rejected receipt. The handler alone only checks the length of an address word. |
| Child catches a nested failure and succeeds | Apply the tests to the direct child, even if a descendant used identical addresses and calldata. | The nested failure alone does not imply rollback of the parent. |

`Market.Replay.localRefusal`, `Market.Replay.childRejection` and `Market.Replay.rejectedCall` search from byte zero. Use `childRejection witness fuel journal frame` to get the direct call PC, rejection gas and receipt without simulating the parent continuation. A missing answer is inconclusive, including when fuel runs out or the probe encounters an unsupported instruction or precompile. None of the rules assumes the parent result. The symbolic handler rules take the reached instruction and its actual refusal or child execution. They require no search budget, valid return jump, minimum memory size or additional proof about the remaining code. The [stack bound](../Hence/IR/Auto/StackLimit.lean) follows from the interpreter. A call consumes at least six words and leaves one status word.

Gas below is measured from the first instruction after the call through empty revert. One unit below the stated charge yields an exception and zero remaining gas.

| Handler | Rejection gas |
| --- | ---: |
| Status only | 21 |
| Full word | 32 |
| Boolean and return jump | 46 plus memory expansion for `MLOAD(0)` |

The boolean handler reads memory before branching. Empty memory adds three gas. A one-byte output buffer at zero has already paid for the first word. Zero status always forces rejection, even if a reverting child returned a word equal to one. On success, a short **copy** can leave stale bytes in memory despite a full reply. For example, a zero-width output leaves a pre-existing one untouched. The rule checks the actual loaded word and switches to the returned word only for a full copy at zero.

An unrecognized continuation fails the package check. [CallAbort.probe](../Hence/IR/Auto/CallAbort.lean) takes a search budget, journal and frame. It returns the PC and cause for an exception at the call instruction. The check order follows the EVM model. It checks stack arguments first, then the gas charge for memory expansion, warm or cold access, payment and account creation, then the static context. Exactly enough gas clears the cost check, even if no gas remains for the child. Exceeding call depth or paying more than the balance instead returns status zero to the parent.

The [symbolic rule](../Hence/IR/Auto/CallAbort.lean) proves that every exception at a reached CALL, STATICCALL or DELEGATECALL is classified. It works even without a handler, a completed child or a search budget. The Market scan separately excludes DELEGATECALL.

#### Where did the frame run out of gas?

`coverage.frameAborts` covers all 35 entries, malformed calldata, nonpayable calls with value and attempts to enter a locked contract. [FrameAbort.probe](../Hence/IR/Auto/FrameAbort.lean) returns the state just before the failing instruction. Inspect `cpu.pc`, `env.gas` and `FrameAbort.demand` there. The classifier distinguishes three cases.

| Demand | Meaning for the current instruction |
| --- | --- |
| `gas n` | Exactly the remaining budgets below `n` raise an exception. For example, writing zero to an untouched, initially zero cold slot costs 2,200 gas but needs at least 2,301 to clear the SSTORE sentry. |
| `fault` | No gas budget fixes this instruction in this state. Examples include stack underflow and a forbidden static write. A static CALL with value remains a fault even if the gas check also fails. |
| `unsupported` | The machine has no rule for this opcode. The checker draws no conclusion about the exit. |

The theorem varies only the gas at that exact PC. Changing the initial gas can change earlier branches, forwarded gas and child outcomes. A threshold for one instruction therefore gives no estimate for the entire transaction. The symbolic rule uses a reached state with the actual preceding calls. It preserves their observations even when the parent later rolls back.

For every modeled execution that ends in a parent exception, Lean proves that `FrameAbort.probe (frame.gas + 1) journal frame` finds a witness. This uses the interpreter’s fuel bound. A shorter search or an unsupported path, including a precompile, may give no result. A child failure handled by the parent does not by itself count as a parent exception. A normal `REVERT` also falls outside this category.

For a first deposit in an empty pool, `coverage.initialPayment` is saved by the comparison operator from DSL (`comparison`), the predetermined threshold in wei (`amount`) and the lowest allowable amount (`effectiveMinimum`). For example, `msg.value > 15` allows contributions from 16 wei. At `msg.value >= 0`, the minimum remains 1 wei due to the overall `msg.value > 0` check. If the minimum amount does not fit into the word EVM, the generator rejects the description. The certificate checks both the initial comparison and the actual threshold in bytecode.

[Comparison of actions](../Hence/IR/Auto/ServicePrefixEquiv.lean) allows permutations and repetitions of neighboring computations and conditions without side effects if everyone has the same empty error. Such a group can be checked after an external call. The calculation takes into account the answers already received at this point. A call, record, event, branch, or typed error separates the groups. Transfer of the check across such border is prohibited.

For example, after reading the reserve when issuing shares, you can swap the independent definitions `amount` and `minted`. Repeated condition `amount <= maxTokens` in the same group does not add instructions. The compiler determines the assignment of the calculated values by their use in payment and the return result. The verifier independently compares groups and all actions according to the original DSL. This normalization preserves the behavior of the model, including failures. Bytecode’s failure compliance coverage is listed separately below.

The `coverage.storageHistory` field describes the state of the pool storage after deployment and at each step of the finite sequence of calls. [Certificate](../Hence/Market/TotalHistory.lean) receives input frames without finished results. For each frame, Lean proves the result in the EVM model and keeps the order of calls. Saved personnel and personnel thrown away by an external call are taken into account. When a frame is rejected or discarded, the next step begins with the previous state. List `liquidityTransitions` specifies the methods of issuing and redemption of shares. `swapsPreservingStorage` lists exchanges that, if successful, keep the pool’s persistent storage.

In `coverage.storageHistory.successfulCalls`, the `returnBytes` list covers all 35 entry points with `receive()` in mind. From [history](../Hence/IR/Auto/ServiceStateHistory.lean), you can select any successful frame, including a frame later canceled by a parental call. [The result](../Hence/Market/StateHistory.lean) associates the returned bytes and post-call state with a model of the same frame. `programAdmits` includes all 35 points. For each successful operation, the `Program.admits` ratio of the source program is checked. For the two methods from the `liquiditySettlement` [further inspected](../Hence/Market/LiquidityResult.lean), the read reserve or factory response, price, restrictions, payments, change in shares, events, and returned words. [Verification of DSL performance](../Hence/Market/LiquidityReturn.lean) uses the same sequence of responses for these methods.

`coverage.storageHistory.funded` combines these results with [staffing](../Hence/Market/FrameGas.lean). For any calldata, the lock is checked first. When the block is busy, `lockedEntry` (120 gas) is enough, with free and incorrect ABI or unacceptable payment, `invalidABIOrNonpayableValue` (378 gas in the example) is enough. For the received call, the `admitted` table for 35 signatures, including `receive()`, is used. In static mode, the warranty for the received call is valid on 12 reads from `staticAdmitted`.

When the keys are split and the budget is sufficient, [proof-of-story](../Hence/IR/Auto/ServiceFundedHistory.lean) gives for each recorded frame an DSL result, a classified revert, or a lock failure. This also applies to footage, the result of which was later canceled by the parent. `execution.requires` specifies the conditions of the first mode. You need gas for deployment, direct execution of the installed code outside of precompiles, valid environmental values and split keys for all used accounts. Every child call actually launched must have a result in the model. Revert and exclusion are also considered results. [Staff transfers](../Hence/IR/Auto/ServiceTotalHistory.lean) covers the owner’s persistent storage. The rest of the state, including the balances and initial values of slots for gas charging, is set at the input of each frame.

In the second mode, the `coverage.storageHistory.journal` [direct-chain](../Hence/IR/Auto/ServiceJournal.lean) starts with a single state of all accounts. The code and slots pool must match the result of the deployment. Each request sets a frame, the parent’s decision to save the result, and the optional start of a new transaction. The model carries the balances and storage of all contracts, including changes made by child calls. Before entering, the sender’s funds and the admissibility of the transfer in static mode are checked. The ETH payment is credited before execution and cancelled along with the recordings when the frame is refused or discarded. A new call inside a transaction sees its temporal data. Starting a new transaction clears them and fixes the original slots values.

`coverage.storageHistory.active` checks [starts before CREATE](../Hence/IR/Auto/ServiceActivation.lean). From the sender's address and his nonce, the pool address is displayed. A valid nonce, a free address outside of precompiles and sufficient gas are assumed. The constructor is executed with zero translation ETH. Execution continues from the received state. Restrictions on entry points, payment of calls and key sharing are the same. Signatures, transaction fees, and sender nonce updates remain outside the model.

For a finite history, [`Witness.preflight`](../Hence/Market/TotalHistory.lean) calculates the deployment address and checks the activation conditions. It is [extracts pairs of the owner and recipient of the permit](../Hence/Market/LiveInputs.lean) from `approve`, `allowance` and `transferFrom` decoded queries. For different pairs, the difference between the calculated slots is checked. A global assumption about Keccak injectability is not required here. [Interim requests](../Hence/IR/Auto/ServicePreflight.lean) is executed once with a search restriction. The next request receives the result, taking into account the payment and revert. The last request is sufficient to check the entry or prefix. The `verifyBatch` theorem connects a successful test with the result of the constructor and the compliance of the entire history of the specification.

#### Which external calls does the model cover?

For a Market frame the [input check](../Hence/Market/InputCoverage.lean) tries to establish that every child that starts has a modeled result. A child can return, revert, or hit an EVM exception. This check alone says nothing about whether a token honors its economic obligations.

| Path | When the input check suffices |
| --- | --- |
| Locked entry, invalid calldata or nonpayable value | The pool stops before any call. |
| 8 local reads and 4 local writes | No external execution is needed. |
| 4 quotes | If the token frame starts, the token must be outside the precompile range and its code must pass `FrameSupport.localOnly`. |
| 19 other entries, including `receive()` | Static execution, less than 115 gas, or failure of a checked guard before the first call. Other cases require checking the child paths. |

For concrete inputs, `Witness.detect` tries this check first and then [follows the execution](../Hence/World/CodeProbe.lean), including targets computed from earlier replies. A small search budget may leave the question open. It does not change the frame's gas.

To locate a missing rule, call [`FrameSupport.inspect journal frame`](../Hence/IR/Auto/FrameSupport.lean). The `coverage.frameSupport` certificate applies to the installed Market image outside the precompile range. At the full interpreter bound of `frame.gas + 1`, Lean rules out search exhaustion and proves two possible outcomes.

- `.completed result` gives the exact interpreter result and discharges the child execution requirement, even for caught child failures and parent reverts.
- `.missing gap` means execution reached a different code address where the model has no rule. Check `gap.entry.depth`, `gap.frame.codeAt` and `gap.frame.owner`. The last two can differ under `DELEGATECALL`. If `gap.before` is `none`, the target is a precompile (addresses 1 through 10). For `some p`, `p.cpu.pc` and `World.Execution.opcode p` identify the unsupported instruction.

For symbolic inputs, [`Witness.active`](../Hence/Market/TotalHistory.lean) also accepts a table of external images checked with `FrameSupport.accepts`. Every reached frame must execute outside the precompile range and use empty code, the pool image, or one of the listed images. There is no need to supply child results.

The [block scan](../Hence/IR/Auto/InstructionScan.lean) checks entry and every legal `JUMPDEST`. It skips instructions after `STOP`, `JUMP`, `RETURN`, `REVERT` or `INVALID` until the next legal destination. It decodes `PUSH` widths even inside skipped regions and always checks the fallthrough of `JUMPI`. This handles dynamic jump targets when every possible destination passes.

If a legal destination in inline data or metadata fails this test, the [second scan](../Hence/IR/Auto/DirectScan.lean) tries the region from byte zero through the last terminator before the first policy violation. Lean checks that execution stays inside this region. Every fallthrough must remain inside it, including after a child returns. Each jump must take its destination directly from a preceding `PUSH1` through `PUSH32` and target a decoded `JUMPDEST` in the region. A computed target or a `PUSH` crossing the boundary fails this check. The concrete check remains available if neither static strategy succeeds.

Both scans use the full installed runtime. `CODESIZE` includes the entire suffix and `CODECOPY` can read it. Try `python3 scripts/test_code_coverage.py --solc` with the benchmark toolchain installed to check the proxy with its original metadata and every one-byte substitution of a jump destination.

Theorem `JournalHistory` refers to valid queries. The sender, the frame budget and the list of hot addresses are set by the environment. Signature, nonce and payment of gas are outside the verification. Prerequisites for child call responses and the admissibility of entering DSL are checked on the status obtained after the previous step and the payment is credited. The conduct of external contracts is checked at level ABI.

For 12 local methods, the `coverage.localFrameGasCaps` field specifies a sufficient frame budget from the start of dispatching. Eight reads require units of gas to guarantee 2 942, and four state changes require 76 115. Actual consumption depends on the branch and the state of the storage. With these budgets, [certificate](../Hence/Market/StateHistory.lean) associates every valid result with the model, including revert and exception when attempting to write in a static call. Key sharing is required for recording. The basic cost of the transaction is not included in these numbers.

For four quotes, `coverage.quoteFrameGas.sufficient` indicates [gassing](../Hence/IR/Auto/ServiceQuoteGas.lean) for each signature. In the original example, it is 17 817 for a given input and 18 179 for a given output. Slot 0 should have a token address, and the ETH balance should be placed in 256 bits. If a token is invoked, its execution must have a result in the model, including a revert or exclusion. The parent will return the word or revert. The calculation takes into account the gas remaining in the parent frame on EIP-150. An external token can use up the additional gas it receives, so `boundsConsumption` is equal to `false`.

For direct exchange, the `coverage.directFrameGas.sufficient` field contains [budgetary](../Hence/IR/Auto/ServiceTradeFrame.lean) from the first byte for eight methods and `receive()`. On the original Exchange, the boundaries lie between 8 843 416 and 11 189 503. They assume that an external token will consume all the gas transferred to it. This is a conservative margin for the continuation of the challenging contract on EIP-150. When comparing efficiency, use the measured gas cost. `boundsConsumption` is equal to `false` in the report.

The budget guarantees a return of data or an empty revert when the conditions from `requires` are met. The frame must allow recording and executing the storage owner's code outside of precompiles. You need the result of each launched child call in the model. Slot 0 stores the address of the token. The balance of ETH with already credited `msg.value` must be placed in 256 bits and be not less than `msg.value`. The budget does not guarantee that the external transfer will be successful. From [individually](../Hence/IR/Auto/ServiceSwapGas.lean) to the cost of reading and translating a specific Lean token also proves the upper limit of the flow rate. These limitations do not follow from ABI.

For eight exchanges through another pool, the `coverage.routedFrameGas.sufficient` field contains a budget from the first byte for each validated signature. [Calculation.](../Hence/Market/Replay.lean) takes into account address search, price request, reserve reading, limit checks, and payments on those branches that are possible for this method. The terms are the same as the direct exchange, except for the requirement for a credited `msg.value`. When searching for the second pool, the address of the factory must match the value in its slot.

With an unknown flow rate of each child call, the supply of EIP-150 can exceed the available block gas many times over. These values cannot be used as an estimate of the transaction price. To settle with [member budgets](../Hence/IR/Auto/ServiceRouteCosts.lean), transfer to `Witness.routeBudget` the restrictions of the token, factory, quotations and payment. Theorem `Checked.routeFunding` tests their applicability to observed calls as separate presuppositions. The address of the second pool is taken from the argument or response of the factory. If the roles match, all applicable restrictions must be met. The upper limit of the expenditure of the parent frame is valid when the budgets of all the roles used are set.

For the release and redemption of shares, `coverage.liquidityFrameGas.sufficient` gives a budget from the first byte. [Calculation.](../Hence/IR/Auto/ServiceLiquidityFrame.lean) covers the first installment, replenishment and redemption. A maximum of two possible branches are taken for the contribution. Requires a non-precompile write frame, the results of launched child calls, a correct representation of the state of DSL in storage, a imagineable balance of ETH and already credited `msg.value`. In the original example, without restrictions on child calls, 19 071 313 is sufficient for the deposit and 21 365 595 for repayment. In [testament](test_market_liquidity_frame.py) with a given cost of responses of external contracts, 66 808 and 99 201, respectively, are sufficient. Borders take into account gas for continuation after external calls. The actual frame consumption in the same test is 58 481 on the first installment, 19 683 on the replenishment and 54 001 on the repayment.

All 35 inputs have a sufficient frame budget, so `sufficientGasForCalls` is equal to `true`. The fields `lifetime` and `completeFailureCoverage` remain equal to `false`. In particular, these estimates do not prove the completion of arbitrary external bytecode in the EVM model and do not cover all the reasons for exceptional stoppages. The `externalBehavior` field with the value of `ABI` means that the proof is based on the observed responses of counterparties.

`coverage.earlyRequirements` lists the conditions of [tested part DSL](../Hence/IR/Auto/ServiceEarly.lean) for each signature. The numbering of arguments starts from zero. If at least one of the above conditions is false, both an empty model error and an EVM failure before an external call are checked. When the gas is exhausted, the EVM returns the exception. Compliance with all conditions does not guarantee the success of the operation. `checkedFailures` separately lists incorrect ABI, invalid ETH translation, and input when blocked. The `rollback` warranty applies to completed execution frames, including subsidiaries.

In `coverage.earlySummary`, the `conditionCount` counter counts each condition once for each signature. In the reference exchange, 13 inputs have a total of 40 conditions. Six more entry points are empty. The `entriesWithoutConditions` field lists them separately. For example, `tokenToTokenSwapInput` first requests a pool address from a factory. Checking after a factory response is no longer an early failure.

In `coverage.liquidityRefusals`, [denial-check](../Hence/Market/LiquidityRefusal.lean) associates the DSL state with the EVM storage at the method input. Autoprover [branch-line](../Hence/IR/Auto/ServiceBranchGuard.lean) and checks them against the disassembled source before the first external call. For an empty pool, the addresses of the factory and token and the minimum down payment are checked. To replenish, a positive minimum of the received shares is checked. Repayment requires non-zero release. In case of violation of the verified condition on the selected branch, EVM reverts the frame with an empty failure or exclusion in case of a lack of gas. External responses are not required.

`sourceDemands` takes into account the seven conditions for issuing shares on both branches together and the five conditions for redemption. Of these, three and four are already included in `earlyRequirements`. Repeating and reshuffling these net checks within the block retains the number of conditions. Checks after a call, recording or typed error are not included in this counter.

The `coverage.directPriceBounds` field shows how each direct exchange checks the price after reading the reserve. For a given input, the result is compared to a minimum (`>=` or `>`), for a given output, the flow rate is compared to a maximum (`<=` or `<`). The `receive()` has a minimum of one. The data is taken from a table that Lean compares with DSL and executable branches.

In the `coverage.directRefusals` field, the signatures from [Proven revert after reading the reserve](../Hence/IR/Auto/ServiceTradeRefusal.lean) are listed. For valid entry without locking in the recording mode and the `balanceOf` call, an unsuitable response, price calculation error and limit violation are checked. The proof uses the same token response for DSL and EVM. In the model, exactly one external read is allowed, the initial state is saved and an empty error returns. For bytecode, the revert of the entire parent frame, observations of nested calls and the remainder of gas are checked, including an exception in case of a lack of gas for failure. Other reasons for revert, including the error of subsequent payments, are not covered by this warranty.

The `coverage.routedGuardFailures.bySignature` field shows which [route](../Hence/IR/Auto/ServiceRouteRefusal.lean) is checked after locking (`afterLock`) or after `factory.getExchange` (`afterFactory`) response. The pre-blocking conditions are listed in `coverage.earlyRequirements`. The warranty is valid for a valid call in recording mode without an input lock, when the condition corresponds to the model and the gas is enough to check. If the condition is violated, `Required.routedRefusals` associates DSL's failure with EVM's revert log, gas cost, and observable reads of nested calls.

`coverage.routedGuardFailures.factoryRefusals` lists methods with the `getExchange` call. If there is enough gas on `STATICCALL`, the excess depth, revert or exclusion of the child frame, an empty response, a response shorter than 32 bytes and non-zero senior 96 bits of the first word are checked. If the depth is exceeded, DSL captures a rejected attempt, and EVM does not have a child frame. For a running call with a known outcome, the entire history of reads is checked. The revert of the main frame is checked even if there is a shortage of gas on the `REVERT`.

The `coverage.routedGuardFailures.firstPriceReadRefusals.bySignature` field indicates [first-hand](../Hence/IR/Auto/ServiceFirstRead.lean) after successful route checks. With a fixed input, it is `balanceOf`, with a fixed output, `getEthToTokenOutputPrice`. The same conditions and reasons for failure apply, except for checking the higher bits of the address, since the answer here is `uint256` type. The previous call of the factory, if any, is preserved in the history of observations even if the failure is in depth.

`coverage.routedGuardFailures.secondPriceReadRefusals.bySignature` lists methods that read `balanceOf` after receiving a quote. [Certificate](../Hence/IR/Auto/ServiceQuotedRead.lean) associates these calls with the actual counterparty response, including zero price, and retains embedded observations of both calls. If the gas is enough to the second `STATICCALL`, revert, exception, blank and short answers are checked. The depth remains the same as the first call.

`coverage.routedGuardFailures.priceFailures.bySignature` indicates the [formula](../Hence/DSL/Exchange/Price.lean) of each route. If the gas is enough to call `balanceOf` and all the answers are decoded, [revert](../Hence/IR/Auto/ServicePriceFailure.lean) with zero token reserve, an unacceptable ETH reserve, and a numerator or denominator overflow. For a fixed output, the quote value should be less than the ETH reserve. The check connects the results of both reads with the price calculation and takes into account the gas, even if after the answer it is not enough to `REVERT`.

`coverage.routedGuardFailures.priceLimitFailures.bySignature` lists [limit-checking](../Hence/IR/Auto/ServiceBoundedQuote.lean) after a successful price calculation. `price` stands for the price of the current exchanger, `peerQuote` stands for the answer of another exchanger. In the report, `arg[0]` denotes the first argument ABI, and the decimal number in the expression `peerQuote < 256` sets a constant limit. The certificate matches each test with the DSL, including order, repetitions, and rigorous comparisons. If at least one limit is violated, revert is guaranteed before tokens are written off. The cost of checks is taken from the verified path bytecode.

`coverage.routedGuardFailures.collectionFailures.bySignature` lists routes from [check-out](../Hence/IR/Auto/ServiceCollection.lean). After successfully calculating the price and passing the limits, `transferFrom` arguments, revert or token exclusion, empty or short answer, `false` return, and the first word greater than one are checked. Gas should be enough to `CALL`, the child call should be completed. The certificate saves the history of reads and enclosed calls, checks the blocking and revert of the entire frame, taking into account the gas after the token response.

In `coverage.routedGuardFailures.peerPaymentFailures.bySignature`, [post-call](../Hence/IR/Auto/ServiceCallFailure.lean) is specified for each route. After a successful `transferFrom` with an `true` response, the recipient, the ETH amount, and the calldata are checked. If there is enough gas to `CALL`, the check covers a local failure without starting a child frame, and for a completed call - revert, exclusion and response shorter than 32 bytes. External calls remain in history, including the successful debit of the token. The revert exchange cancels changes to the store, balances, and events of all these calls. The certificate does not state that every reason for revert is achievable.

`coverage.routedGuardFailures.completedReverts` refers to all completed `REVERT` of these routes. For an admitted frame with permissioned recording and free locking, [certificate](../Hence/IR/Auto/ServiceCollection.lean) displays empty revert data and log recovery. For an acceptable state of DSL with the same token addresses and the factory being used, it outputs a transition failure without changing the state. Verification restores the prefix of responses from the input to the method to the point of failure. [Links DSL responses and actions to the full EVM track](../Hence/IR/Auto/ServiceAttempt.lean) Certificate, including nested calls and reentrancy protection. With a local failure before the call starts, there is an attempt in the DSL, and there is no child frame in the EVM track. Adding an unused response makes this transition inadmissible. The place of revert and the actual answers of the children are not required. External contracts are verified at level ABI. Exceptions to the parent frame and the lack of result in the EVM model are not included in this conclusion.

`coverage.storageHistory.classifiedReverts` covers completed `REVERT` with arbitrary inputs to [deployment](../Hence/IR/Auto/ServiceRevertHistory.lean). The Lean Role Table gives 34 selectors (8 reads, 4 local updates, 8 direct exchanges, 8 routes, 2 liquidity methods, and 4 quotes). Empty data is sent to `receive()`. In `calldata = arbitrary`, the classification also covers unknown selectors and data from one to three bytes in length. You need to record the frame in history and share storage keys. A minimum gas budget is not required to classify a completed failure. [Certificate](../Hence/Market/StateHistory.lean) restores the original state of DSL. The mode of defense is determined by the call data without the assumption of successful analysis of the arguments. At the entry lock, the exact response of protection against reentrancy is established. Otherwise, DSL failure, compliance with observed calls, log recovery, and DSL state immutability are confirmed. This includes ABI errors, ETH transfers to a non-payment method, and checks before the lock is installed. For static frames, the warranty also applies at `REVERT`. The exception to the `TSTORE` attempt has a different outcome.

For [liquidity](../Hence/Market/LiquidityRevert.lean), verification continues after contacting a factory or token. For the first replenishment, the failure of the factory, the inappropriate response and the registration of another pool are taken into account. For replenishment and redemption checks are made for the revert to read the reserve, dividing by zero, overflow, restrictions from DSL, the presence of shares and payment reverts. The sequence of DSL effects includes call attempts. The EVM observations contain only the child calls that are running. Failure before launch is accounted for separately.

[General rule for callbacks](../Hence/IR/Auto/ServiceRevertHistory.lean) is valid for all completed frames with arbitrary calldata and gas budget. The `allExitReentry.signatures` field covers all 35 entry points, including `receive()`. The unified `allExitReentry.reentry` policy is also checked if there is a shortage of gas after returning from a child call. Specifically, after pre-recording the shares, [propeller](../Hence/IR/Auto/ServiceLiquidityObservations.lean) checks for lock-in during payments until the transaction is completed. The rule also applies to lock-in, incorrect ABI, and inadmissible payment (`allExitReentry.otherFrames`). `blocked` includes local methods without external calls, direct exchanges, `receive()`, liquidity methods and routes with blocking of nested calls to the pool. `sameEntryLedger` includes quotes. At the time of their `balanceOf` query, an enclosed reading of the pool is allowed. [Quote rule](../Hence/IR/Auto/ServiceQuoteRevert.lean) checks for each child frame and its descendants the static mode and equality of the registry state at the input and output state at entry to the quotation. It's a relative guarantee. It does not confirm that the external token reports a true balance or that, prior to entering the quote, the triggering contract has already completed its changes.

To test on local Anvil, run `python3 -B scripts/test_market_denial.py` after installing [stand-up](../bench/README.md). The test compares tracks, ETH residues and storage roots for the three DSL variants. The test checks all non-empty selector prefixes up to three bytes long. For each method, it selects a selector missing in ABI that falls into the same cell in the transition table and checks for failure before entering any method or `receive()`. Before the lock is installed, cropped arguments, senior bits of the address, excess payment and initial conditions from the source are also checked. It checks the gas cost after the response and failure of the nested `factoryAddress()` before reading the vault for the four factory calls, the eight first price reads and the four repeat reads after the quote. For all four quotations, the test compares the response to the original one after the nested reading of the factory address. The same enclosed request must successfully read the original address and the subsequent failure of the token. For 12 local methods and four quotes, the test reduces the budget to a lack of gas before the last instruction. The quotes check that both nested reads are still successful. Each of the nine direct exchanges is also interrupted after a successful payment. The test correlates the full call tree, including blocking two nested pool reads from the token side. For each DSL variant, 33 liquidity failures are also checked. If there is a shortage of gas after payment, the blocking of five enclosed reads in three scenarios is checked - the first installment, replenishment and repayment of shares. In one case, both works are placed in a word, and the addition of one to the particular leads to overflow. Exceeding depth is checked in Lean.

Both `market --trust native` and `market-slices` accept changes to the swap fee in `Exchange.hence` and the first-deposit minimum in `ExchangeActions.hence`.

For the full Market model the effective minimum must fit a four-byte immediate, from 1 through 4,294,967,295 wei. The guard `msg.value > 255` has the same minimum as `msg.value >= 256`. An independent check requires a positive payment even when the declared bound is zero. The report includes the written comparison, operand and effective minimum under `initialPayment`. For a wider threshold or other supported conditions use `market-slices`, which reports `coverage.initialPayment` and provides partial verification.

The fee is `1 - net / scale`. [Lean](../Hence/DSL/Exchange/Fee.lean) extracts a common pair of coefficients from the four quotes after expanding internal transitions. The compiler supports `256 ≤ net < scale ≤ 65535` so that both operands fit the existing `PUSH2` instructions. It preserves the exact multipliers because they affect overflow checks. Exact-output swaps add one after division, even when the remainder is zero.

To reduce the fee from 0.3% to 0.2%, replace all three `997` multipliers with `998`. Hence rebuilds the price-dependent modules in an isolated workspace. Verification can reuse the local modules and checks the certificate against the supplied bytes. The JSON report records both operands in `swapFee`. The kernel-only `market` profile and `market-factory` retain the original price.

```sh
mkdir -p .work/NewPrice
cp examples/historical/{LiquidityToken,Exchange,ExchangeActions}.hence .work/NewPrice/
sed -i 's/997/998/g' .work/NewPrice/Exchange.hence
hence explain .work/NewPrice --engine market --trust native
hence build .work/NewPrice .work/NewPricePackage --engine market --trust native
hence verify .work/NewPrice .work/NewPricePackage --engine market --trust native
```

The [end-to-end test](test_market_fee.py) checks the ABI, all four quotes, the matching swaps on Cancun and rejection of the original image pair. Run it with `--model` to check a second price with a different deployment cost and certify the two-pool history.

The Lean checks both imported modules and all post-substitution activities. This is important when one formula is used for both public quotes and exchanges. [Regression test](test_hence_market.py) leaves quotes the same and changes the ratio only for exchanges. The certificate is rejected even if you miss the compiler pre-check.

The internal transition can be renamed along with all call locations or transferred from the extension to the base module, if all the necessary entities are available in it. The [Compiler](../Hence/DSL/Service/Rebase.lean) offers a standalone version of the expansion. Lean re-examines the original three files and compares the full programs after the transitions are disclosed. Extension with additional definitions must be within the 16 384 byte limit.

For an experiment with three modified files, copy them to a separate directory.

```sh
mkdir -p .work/Edited
cp examples/historical/{LiquidityToken,Exchange,ExchangeActions}.hence .work/Edited/
sed -i 's/move(/reallocate(/g' .work/Edited/LiquidityToken.hence
sed -i 's/numerator/dividend/g' .work/Edited/Exchange.hence
sed -i 's/inputPrice(/quoteIn(/g' .work/Edited/{Exchange,ExchangeActions}.hence
hence explain .work/Edited --engine market --trust native
hence build .work/Edited .work/Renamed --engine market --trust native
hence verify .work/Edited .work/Renamed --engine market --trust native
sed -i 's/addLiquidity/issueUnits/g' .work/Edited/ExchangeActions.hence
hence explain .work/Edited --engine market-slices
hence build .work/Edited .work/Issued --engine market-slices --trust native
hence verify .work/Edited .work/Issued --engine market-slices --trust native
```

### Checking a specific history of Exchange

The `--history` flag, when assembled or re-checked, adds to `Request.delivered`'s approval a conjunction with [`Market.Replay.Replayed`](../Hence/Market/TotalHistory.lean). Example [Exchange.history.json](../examples/historical/Exchange.history.json) specifies the deployment and five direct requests to the received address. The token in the example always returns the word 60. Such a history verifies the preservation of the state and cancellation of the record at `keep: false`. It does not establish the compliance of the ERC-20 token.

```sh
hence build examples/historical .work/History --engine market-slices --trust native --history examples/historical/Exchange.history.json
hence verify examples/historical .work/History --engine market-slices --trust native --history examples/historical/Exchange.history.json
```

The package contains the previous six files. The history is presented separately at each launch. The `coverage.replayed` report contains SHA-256 of the original JSON, the number of requests and the search limit. In the `trust.additional` list, a native `Candidate.historyAccepted` test must appear for this statement. Without a flag, only the general contract approval is verified.

| Field JSON | Meaning. |
| --- | --- |
| `sender`, `nonce`, `gas` | The address and nonce of the creator to calculate the pool address, the deployment gas. Addresses are given integers. |
| `accounts` | Initial accounts with the `address` field. Optional `balance`, `nonce`, `code`, `storage` are default zero or empty. `storage` format is a list of pairs of key and value. |
| `certifiedTokens` | An optional, non-empty list of installed ERC-20. You need `address` and `creator`. Initial translations and permissions are given by `transfers` and `approvals`. |
| `access` | An optional list of pairs from the address and slots list when creating. The generator accepts only unique addresses and slots within each record. |
| `requests` | Direct calls in order of execution. You need `sender`, `gas`, `data` for each. Bytes `data` and `code` need `0x` prefix. |
| `value`, `readOnly`, `keep` | Query settings with initial values of 0, false, true. With `keep: false`, after a call, the state is restored even with a successful return. |
| `timestamp` | The presence of a field starts a new transaction with a specified time. Without a field, the call continues the current transaction. |
| `requests[].access` | If `timestamp` is available, it sets the initial set of hot addresses and slots in the same format as `access` when it was created. The default set is empty. The frame gas is set separately, without deducting list fees. |
| `fuel` | The search depth limit for each query executed, and when it is exhausted, no history certificate is issued. |

Successful verification allows for reverts and exceptions provided by the model. The input does not contain pre-calculated results, signatures and fees. The selected profile does not prove the properties of all possible external contracts.

#### Checking with ERC-20

```sh
mkdir -p .work
python3 scripts/example_market_token.py --certified-token > .work/token.json
hence build examples/historical .work/MarketToken --engine market-slices --trust native --history .work/token.json
hence verify examples/historical .work/MarketToken --engine market-slices --trust native --history .work/token.json
```

At the start of the example, the pool owns 20 units of ETH and 60 units of the token. In nine requests, the first purchase is canceled by an external call, the second is saved. The quotation for 5 ETH units varies from 11 to 8. The sale without permission then reverts ETH payments. [Regression test](test_example_market_token.py) separates the amounts, events and reasons for revert.

Each element `certifiedTokens` refers to a record in `accounts`. Lean checks the match of the installed code with `Token.code` and [builds an achievable state of DSL](../Hence/IR/Auto/TokenSeed.lean) from the release to the creator. First, translations from the creator are applied in the order of the `transfers` list (fields `to`, `amount`), then allowances from `approvals` (fields `owner`, `spender`, `amount`). Every transition has to be successful. This is proof of the attainability of the initial state. For an already installed token, the history of its actual deployment is not verified.

[TokenHistory certificate](../Hence/Market/TokenHistory.lean) connects the verification of Exchange and tokens to a single execution log. Each token requires at least one input into its storage context. All such inputs are checked, including through intermediaries and within canceled calls. The check covers the initial distribution keys and the keys derived from the calldata of all these frames. For different keys, the difference between physical slots is checked. Other slots can have arbitrary meanings. Using the same code through `DELEGATECALL` with someone else’s storage is not considered an entry into the token storage.

For each token, [Sequence](../Hence/IR/Auto/ServicePeers.lean) binds DSL states from the initial distribution to the end of history. Inside the query, [Flow](../Hence/World/LeafHistory.lean) describes the nested transitions. When a calling contract is revert or the entire request is cancelled, further calls are given the initial state of the appropriate level. [Two-token test](test_market_token_composition.py) even checks the reading of the second token inside the cancelled sale.

For modeling, you can specify `materialize: true` for a separate token. Lean will substitute bytecode itself and calculate slots from the distribution. Write to `accounts` is optional, from it you can set the balance of ETH and nonce (by default 0 and 1). `code` and `storage` fields are prohibited for this address. An example is created by the `python3 scripts/example_market_token.py --materialize` team.

The `coverage.replayed.certifiedTokens` report lists the verified addresses. The `materialized` list contains the addresses for which the source data is modeled. For other addresses, Lean compares the picture with the model. The guarantee applies only to a given sequence of requests. The overall `coverage.externalBehavior` profile retains the `ABI` value for arbitrary external contracts.

## Contracts in Lean

Choose the `--engine fixed` explicitly. The input file must be a local Lean trusted source. His commands are carried out even in the analysis. [Examples](../examples/fixed/README.md) shows simultaneous assignments, events, and automatic invariant preservation verification.

```sh
hence build examples/fixed/Limits.lean .work/Limits --engine fixed
hence verify examples/fixed/Limits.lean .work/Limits --engine fixed --gas
```

In builds with scalar fields and single tables, `Delivery` includes [FixedNetwork.Deployments](../Hence/IR/Auto/Batch/FixedNetwork.lean). When linking roles, this conclusion is added for each such external contract. It is applied to a network with established images, proven origin of the tracked contract from the constructor, and coverage of instructions for all calls reached. An arbitrary sequence of direct requests is submitted to network participants with sufficient funds and without recourse to precompiled contracts. For each instance tracked, DSL history and storage compliance are checked. Alien behavior is limited only by the terms of the interface, until a separate certificate of the external contract is presented.

For tables with a pair of addresses, the compiler adds [PairNetwork.Deployments](../Hence/IR/Auto/Batch/PairNetwork.lean) to the package and to check each role. Address pairs for each instance are taken from all the calls reached, including nested calls and reverts. The `separate` condition requires different storage keys only for different pairs in that set. For local build without locking at the entry, a free lock cell is required. The terms of code installation and call coverage remain clear. The [TestPairNetwork](TestPairNetwork.lean) test shows how address roles change in `approve`, `transferFrom`, and `allowance`.

For the project, `Linked.lean` includes [ProjectSymbolic.Family](../Hence/IR/Auto/Batch/ProjectTemplate.lean) even without recorded transactions. The initial state is empty. First, the providers are deployed in the order of roles, then the client, without intermediate calls. Addresses, arguments, gas, and time of each creation are arbitrary when [Valid](../Hence/IR/Auto/Batch/ProjectSymbolic.lean) conditions are met. The creators are outside the set of expanded contracts, the addresses of the contracts are different and exclude precompiles. Designers must successfully return proven images at zero `value`. `Selects` requires the client’s DSL constructor to select the provider’s addresses in the order specified. From these terms, Lean infers code setup, role binding, and a general history for further queries.

If the project contains `history.replay`, `Linked.lean` additionally appears [ProjectNetwork.Certified](../Hence/IR/Auto/Batch/ProjectCertificate.lean) for each recorded deployment. The test begins with an empty state. Lean executes constructors and early token calls prior to client creation, associates them with role addresses, and outputs code installation. Preliminary `approve` and subsequent nested `transferFrom` use a single permission history for the token address. Before creating a client, the verification conservatively rejects indirect entry into that token through another contract. There are examples in the [TestProjectNetwork](TestProjectNetwork.lean).

From the resulting state, the theorem applies to any sequence of queries for which [admission](../Hence/IR/Auto/ServiceRootInputs.lean) returns `true`. Requests are addressed to project participants, must be funded and executed in a supported EVM model. `separate` checks the keys for a particular sequence. Guarantees apply to the DSL of each role on the overall performance history. The economic properties of the protocol and the exact gas cost on other sequences require separate checks.

For each recorded series, [ProjectNetwork.Replayed](../Hence/IR/Auto/Batch/ProjectReceipts.lean) additionally removes the `admission` and `separate` conditions. Once the client is created, the verification re-runs requests in the general state of the network, matches the result, gas, logs and all enclosed calls with receipts, and checks the storage keys. For these series, assumptions remain about the input environment of [ProjectReplay](../Hence/IR/Auto/Batch/ProjectReplay.lean) transactions, including creation addresses, block time, and blank access lists.

By default, the Fixed constructor checks the exact length of the ABI arguments. The [`--allow-constructor-suffix`](../examples/fixed/README.md#constructor-argument-length) flag on the `build` and `certify` allows additional bytes after all the mandatory arguments. When checking and linking the finished package, the mode is determined automatically and outputs after successful verification.

If a contract has multiple methods with external calls, Lean can test them in parallel. In `Certificate.lean`, they correspond to the theorems `readStepN` for reading and `moveStepN` for state-change calls. The general theorem relates each proof to the method and its portion of the track in the original order. For older packages, `verify` restores the previous proof text locally.

The `--gas` flag displays [gas conditions and limits for local Fixed methods and ERC–20 calls](../examples/fixed/README.md#gas-upper-bound) when assembled and verified. For `prediction` methods, the assessment assumes the model is successfully executed and the tokens are subject to `token.conditions`. For `--engine three-pool-linked --trust native`, the report also contains [Limits for calls involving other contracts](../examples/historical/ThreePool.md).

In Fixed, the `--requests` flag, along with `--gas --trust native`, checks [Independent calls with specified balances and permissions](../examples/fixed/README.md#independent-token-calls) by default. For example, for [Collection](../examples/fixed/Collection.requests.json), both `balance()` requests return 7, although in between the two in the file is `collect(100)`.

```sh
hence build examples/fixed/Collection.lean .work/CollectionForecast \
  --engine fixed --gas --trust native --requests examples/fixed/Collection.requests.json
hence verify examples/fixed/Collection.lean .work/CollectionForecast \
  --engine fixed --gas --trust native --requests examples/fixed/Collection.requests.json
```

For [successively](../examples/fixed/README.md#sequential-token-calls), pass the same `--requests examples/fixed/Collection.sequential.json` commands. In this file, `"sequential": true` saves the state between calls. The second `balance()` returns the 107. The call time should be no less than the time of the constructor and all previous calls. The missed time stamp is zero.

To test all 13 `SharePool` methods on a single deployment, pass `--requests examples/fixed/SharePool.lifecycle.json`. In one series, you can combine local methods and two tokens. `python3 -B scripts/test_forecast_share_pool.py --anvil` additionally checks the prediction against the execution in Cancun.

The `gas.token.requests` lists the exact cost of a client deployment and the budget for each call. At `sequential = true`, the series warranty requires exactly `frame` gas at the input of each call. The limit of the corresponding transaction is `intrinsic + frame`. In independent mode, each call starts with the result of the constructor and the initial state of the `Token.code` tokens. If the conditions of the report are met, any budget from `frame` guarantees success and an accurate response.

In both modes for the budget, the `used` field shows the expense in `frame` exactly, taking into account the transaction and return data. The `children` and `logs` contain nested calls and events. Addresses set the model. CLI does not read the state of the network and does not prove the history of the token deployment.

[Property verification for all calls](../examples/fixed/README.md#properties-for-all-calls) is available via `prove --engine fixed`. For `Buckets.lean`, specify `--constant 'left + right + reserve'`. With `--package`, the `--out` file includes proof for a specific bytecode.

[External call via `readWord`](../examples/fixed/README.md#external-read) uses `STATICCALL`. `assumptions.json` lists the requests and the condition for executing nested calls. [`link`](../examples/fixed/README.md#proven-external-getter) checks this condition on the second Fixed package and links the successful responses to the state of its DSL.

For a chain of reads in one `view`, the first query record is in `staticcalls[i]`, the rest go in order in its `following` field. Each `before` field contains checks and calculations before a specific request. `after` refers to actions after the last response. In [VaultPreview](../examples/fixed/VaultPreview.lean), the second query argument depends on the first answer. If at least one request goes beyond the supported token profile, `--gas` leaves an `unknown` score for that method.

For [confirmation](../examples/fixed/README.md#other-methods-with-confirmation), declare `interface` and use `requireTrue`. The [`link-token`](../examples/fixed/README.md#linking-a-verified-erc-20) command further verifies communication with a specific bytecode ERC-20 and its model under explicitly listed environmental conditions.

To read [balances and permits](../examples/fixed/README.md#reading-allowances-from-a-verified-contract) from a proven indexed storage contract, use `link --peer-engine accounts`. ABI and the connection with the declarations of the getters and actions are checked. For example, you can assemble [Collection](../examples/fixed/Collection.lean) and [Permissions](../examples/fixed/Permissions.lean) and link them with the same command. The `collect` call uses the `transferFrom`. Its result is verified for the pair from the owner and the address of the calling contract, with the agreed presentation of balances and permits. Ownership rights and availability of funds remain the conditions for success.

[Portfolio](../examples/fixed/Portfolio.lean) has two different external contracts. `link-roles` receives one binding for each address field. Specify `--peer` for the verified Fixed contract with local getters and `--token` for the built-in ERC–20 image. Both options can be repeated.

```sh
hence build examples/fixed/Portfolio.lean .work/Portfolio --engine fixed --trust native
hence build examples/fixed/Count.lean .work/Count --engine fixed --trust native
hence link-roles examples/fixed/Portfolio.lean .work/Portfolio \
  --peer counter examples/fixed/Count.lean .work/Count --token token \
  --trust native --out .work/PortfolioLink.lean
python3 -B scripts/test_fixed_roles.py .work/Portfolio .work/Count
```

The list of methods for each field is derived from DSL. Lean checks the full ABI headers and address of each request, including post-response sequels, as well as the immutability of the address fields. When deployed to these addresses, the specified code must be present. Precompilation addresses are excluded. Proof of ghetters and ERC–20 effects requires a correct representation of the external contract condition at the time of the call.

`Timed.BoundRoles` connects calls to subsidiaries to their actual execution, including the subsequent revert of the parent. `Timed.BoundAnswers` associates each successfully read response with the status of the corresponding contract at the client call entry. This applies to methods without changing external calls, even if the client records the result in their repository. Different client and supplier addresses, the code set and the correct presentation of the requested data are assumed. For `Portfolio.index`, the `Count` field value is used, for `Portfolio.cash`, the balance from the ERC–20 model is used.

For transfer chains without intermediate reads in this profile, the `Timed.BoundTokenEffects` certificate associates successful execution with a sequence of transfers from DSL, including addresses, amounts, balances, and permission changes. All possible continuations are checked. Separability of the affected storage slots and initial matching of the balances and permissions of the token model are needed. In `Portfolio`, this condition applies only to `token`. The meter does not need to support ERC-20. The success of all calls and the sufficiency of gas for them are not included in this theorem. In `--trust native` mode, a list of trusted computations is stored next to the proof.

For [Receipts](../examples/fixed/Receipts.lean), one method reads the balance, calls `transferFrom`, and reads the balance again. For a new assembly, `certify --token asset` is enough. The finished package can be linked to the token via `link-roles`. The `link-token` command and the `certify --link-token` parameter are designed for translation chains with only `true` responses.

```sh
hence build examples/fixed/Receipts.lean .work/Receipts --engine fixed --trust native
hence link-roles examples/fixed/Receipts.lean .work/Receipts --token asset --trust native --out .work/ReceiptsLink.lean
```

`Timed.ThreadedRoles` associates sequential observations with actual child calls, and `Timed.TokenThread` transfers balances and allowances between them. Each read sees the state in its step.

`Timed.TokenHistory` covers a sequence of direct calls after successful client creation with assigned role contracts. It is enough to compare the initial state of the tokens with the model once and check the separability of the keys from the set of calls. When a parent call is revert, the next transaction sees the previous balances and permissions. Without binding, the standard package only checks ABI and client behavior when responding to external contracts.

For [double-token exchanger](../examples/fixed/README.md#one-transition-for-both-swap-directions) to `link-roles`, you can add `--product METHOD INPUT OUTPUT FEE SCALE` for each direction. For example, `--product sellX coinX coinY 997 1000` requires that each successful direct `sellX(uint256,uint256)` call with no return values debit the first argument from the user, pay him at least the second, and give the maximum allowable payout on the formula with a factor of 997/1000. The engine verifies this by changes in balances on both token contracts. The rule requires two different `--token` roles, different token addresses. From the success of the exchange, Lean infers that the sender is different from the pool. External contracts must use a certified token code and meet `Timed.TokenHistory`’s conditions.

`--engine project` [collects the pool and its tokens](../examples/fixed/README.md#building-a-pool-and-tokens-with-one-command) profile from [manifesto](../examples/fixed/Market.json). The general theorem links bytecode to source and settlement rules. Between pool operations, you can access tokens directly within the validated permissions area.

The value of `"rules": {"infer": true}` includes [derivation of the rules from the original DSL](../examples/fixed/README.md#inferring-pool-rules). In `explain`, check the output parameters. Successful verification means that each method of the `sequence` group has received a proven rule. The file with independent requirements can still be specified in `checks`.

To verify [single-input](fixed_project_inputs.md), specify the `"history": {"inputs": true, "clientRole": "pool", "file": "requests.json"}` manifesto. Pass the arguments of the designers, addresses, senders, time, gas limits and call data. Lean will calculate results and attachments from bytecode. For this check, given deployment addresses, zero `value` and an empty access list are used. Debit fees from ETH balance sheets and change the nonce are outside the model.

The [`checks`](../examples/fixed/MarketChecks.json) field adds [name-checks](../examples/fixed/README.md#multiple-checks-on-the-same-bytecode). In the project and in `link-roles --peer`, the key area can be set to [listing](../examples/fixed/Market.allowances.json) for `allowance`. In this mode, the joint theorem includes the equality of the list and the keys obtained from the model being tested.

For [pool](../examples/fixed/README.md#pool-and-two-tokens-from-dsl), specify two `--peer FIELD SOURCE PACKAGE` flags in `link-roles`, for [pool](../examples/fixed/README.md#pool-with-external-share-token), add a third. In `--flow-rules FILE`, declare each role a string `token FIELD` and set the rules `product` or `liquidity`. You can add an `distinct`. Verification links queries, responses, and changes in the pool state to token balances in the same successful call. Different asset addresses, established imagery, and verified vendor histories from deployment are required. For liquidity, the conclusion of transfer amounts requires that the depositor be different from the pool.

To claim that any successful deployment will give two roles different addresses, add an `--distinct LEFT RIGHT` flag to `link-roles`. Specify two fields from the already listed `--token`, `--peer` or `--account`. You can check a few pairs. [Example](../examples/fixed/README.md#different-addresses-during-deployment) contains a check in the constructor. The flag itself sets a commitment for the Lean and does not change the program.

For the pool, you can replace the `--flow-rules FILE` with the `--infer-flows` flag. In this mode, [generator](fixed_infer_flows.py) offers a rule for each payment method and compares remote quotes to exchanges in the direction of reserves. Lean compares both tables with groups from the bytecode certificate. If the quote does not have a clear exchange or the prices diverge, the command will end in an error. Both flags cannot be transferred simultaneously. To independently check the bets on the same bytes, use [project with additional requirements file](../examples/fixed/README.md#inferring-pool-rules).

When checking `link-roles --peer` with `--flow-rules` rules, vendors must have balance sheets and permissions. The client can store both tables or only scalar fields. Suppliers do not call other contracts themselves. For each vendor, the verifier recognizes bytecode the usual input or direct input (`--direct-entry` during the build). Both modes can be used in the same history. The client checks the lock is mandatory. The flags `--token`, `--account`, `--product`, and `--funded` are in other modes.

`--flow-rules` is also checked for [mixed-history](../examples/fixed/README.md#direct-token-calls-between-pool-operations). `MixedComplete` takes into account direct token calls between pool operations. For the initial issuance of external shares, `MixedCheckedStock` binds the matching responses of `balanceOf(pool)` and `totalSupply()` to the full pool margin at the call entry. Reverts are also taken into account. The success of each call is not guaranteed.

Specify `--pair-scope CLIENT.json` for the client’s permission keys if they have such a table. `--peer-scope PROVIDERS.json` provides the keys of all vendors for preparation, direct and enclosed calls. Lean checks the separability of cells for these pairs, and the applicability of the theorem to history requires coverage of all affected pairs. Without a file, separability remains a prerequisite. Example [LiquidityInterleave.scope.json](../examples/fixed/LiquidityInterleave.scope.json) includes a separate allowance for direct `transferFrom` by a third-party user.

For [address-balance](../examples/fixed/README.md#balances-by-address), specify `--engine accounts` during the build and inspection. The profile automatically proves that the total output is equal to the sum of the balances after deployment and the entire subsequent history of direct calls.

In the `fixed` profile, you can add scalar fields to the end of the [counter](../examples/fixed/README.md#updating-without-moving-data) record. The names, types and order of the existing fields must be the same. Even replacing `address` with `UInt` with `< 2^160` is rejected. For table entries at [Leave a reserve for new fields](#fixed-upgrades-with-balances). [Example of SharePool update](../examples/fixed/README.md#upgrading-a-pool-with-allowances) shows how to test the invariant of a new version, maintaining balances, allowances, and behaviors of previous methods.

For [Count](../examples/auto/Count.hence), range verification is built into the `state total: uint256` declaration. The `hence build examples/auto/Count.hence .work/Count --engine auto` command checks the transitions, saving invariants and [result of each call](../Hence/IR/Auto/World.lean) for any gas budget already open frame. The `verify` command builds this target from the source and bytes of the package. The `auto` profile includes local operations only. Conditions for external reads are given by [separately](#external-reads).

## A successful path to each Auto method

An administrator can rotate a key only after claiming it. A misspelled guard could prevent every rotation and still describe a contract that faithfully rejects every attempt. Require a successful example for **each** entry when building or verifying an Auto contract.

```sh
hence build examples/auto/Authority.hence .work/Authority --qualify --engine alpha
hence verify examples/auto/Authority.hence .work/Authority --qualify --engine alpha
```

For a local Auto contract, `--qualify` requires the universal delivery proof, a creation budget, per-method frame budgets and a successful path to each entry. It selects `--engine auto --gas --cover`. Use `--cover` alone to check reachability without adding gas obligations. With either option, a successful check prints a [conformance record](../docs/conformance.md#reading-an-auto-conformance-record). Other profiles reject `--qualify`.

The CLI searches for paths and prints an `Entry coverage` JSON record with the approved source and image hashes, its own trust report and a `witness` object. Save that object as `paths.json` to replay the same cases. You can also write your own.

```json
{
  "creator": 65536,
  "constructor": [],
  "paths": {
    "owner":  [["owner", 65536, []]],
    "claim":  [["claim", 65536, []]],
    "rotate": [["claim", 65536, []], ["rotate", 65536, [65537, 1]]]
  }
}
```

```sh
hence verify examples/auto/Authority.hence .work/Authority --qualify --paths paths.json --engine alpha
```

Each row starts from the same fresh deployment. A call contains the method name, caller address and ABI words as unsigned JSON integers. Use 0 or 1 for a Boolean and the high word first for a two-word integer. Keep full precision when editing addresses or large amounts. Constructor words use the same convention. The last call must be the named method. The CLI accepts one path of 1 to 32 calls per entry and a file up to 64 KiB.

Both path discovery and manual paths require the ordinary universal delivery proof and a separate [Lean check](../Hence/IR/Auto/Reach.lean) against the same bytes. Repeat the flag on verification. A package alone makes no claim about successful examples. To use native evaluation add `--trust native` to both commands.

Search prefers positive amounts and tries short setup sequences. A missing path stops a requested check. Search is incomplete, so you can supply a longer path, a different creator or different constructor arguments with `--paths`. A successful example can still transfer zero or leave state unchanged. Use explicit inputs or [model properties](#model-property) for stronger economic requirements.

## Sufficient gas for deployment and Auto calls

With `--gas`, Auto proves a sufficient budget for the constructor and each method. The [fulfillment theorem](../Hence/IR/Auto/Fulfillment.lean) ties those numbers to the result. For every decoded call with the stated budget, the EVM receipt must realize the unique DSL outcome and final state. When the model requires success, the implementation must return the specified value and logs. A typed failure must produce its specified revert data. Static violations remain exceptional even with unlimited gas.

```sh
hence build examples/auto/Reserve.hence .work/ReserveGas --engine auto --gas
hence verify examples/auto/Reserve.hence .work/ReserveGas --engine auto --gas
hence build examples/auto/Grant.hence .work/GrantGas --engine auto --gas
```

A build with `--gas` stores the proof in `AutoProof.lean`. Verification always checks stored bounds. Add `--gas` to print the `Frame gas` JSON. For an existing package without bounds, the verifier generates and checks a supplementary certificate in a temporary directory. The package and its trust report stay unchanged.

* `creation.gas` covers zero-value creation under Cancun, including intrinsic charges, argument data, initcode execution and code deposit. Add 2,400 gas per access-list address and 1,900 per key, counting duplicates. `creation.initSha256` hashes the creation bytes before appending arguments.
* For a [parameterized constructor](../Hence/IR/Auto/ConstructorGas.lean), the sender must fit in 160 bits and the argument suffix must contain exactly `32 * creation.inputs` bytes. The bound covers both acceptance and rejection. For example, 110,284 gas suffices for [Grant](../examples/auto/Grant.hence) with any 64-byte suffix, including two equal addresses or invalid high bits.
* `methods` gives sufficient frame budgets from entry through return or revert, before refunds. `unmatched` covers unknown selectors and malformed arguments. Allow separately for transaction costs and entering the frame.

The [bytecode analyzer](auto_gas.py) proposes bounds. Lean checks each proposal against the approved source, ABI and code images. [WorldReady](../Hence/IR/Auto/World.lean) requires a regular address with the verified code, valid storage words and a state satisfying the invariants. The [creation and history proof](../docs/conformance.md#from-creation-to-the-last-receipt) establishes these conditions for direct calls after installation. To compare against Anvil, run `python3 -B scripts/test_auto_constructor_evm.py`.

## Solver trust

The npm package includes the [pinned solver versions](../requirements-solvers.txt). Installing the CLI does not enable either solver as a proof authority.

For a scalar profile, `auto`, [Invariant contracts for Lean](../examples/fixed/README.md), and [Client with Certified Scalar Contract](#external-reads), you can allow native computations of Lean (`--trust native`) and additionally select one solver (`--trust z3` or `--trust cvc5`). Without the `--trust` parameter, only standard `propext`, `Quot.sound`, and `Classical.choice` can be checked. A separate `--smt` parameter gives the optimizer hints and does not expand the trusted base by itself.

```sh
hence build examples/auto/Matching.hence .work/Matching --engine auto --trust z3
hence verify examples/auto/Matching.hence .work/Matching --engine auto --trust z3
```

In [Matching](../examples/auto/Matching.hence), the two non-negative values in the sum do not exceed 100. The product is not superior to the 2500. When 2500 is replaced by 2499, the case of `50 × 50` refutes invariant. The obligation comes from verifying a specific bytecode. The solver obtains arithmetic presuppositions and the negation of the goal. Only `unsat` gives Lean the right to accept the corresponding named axiom. An `unknown` response, timeout, or solver error does not confirm the goal. Rejection of the request does not preclude separate proof by Lean’s standard tactics.

In this mode, trust the native compiler and Lean compiler. For SMT, we also rely on [formulae](../Hence/Automation/Solver.lean), [check-up](solver_query.py), Python interpreter and the chosen solver. `trust.json` lists additional axioms on which the final theorem `Hence.Request.delivered` depends. For SMT, the requests themselves and their SHA-256 are saved. With `verify`, the setup is re-selected, the proof is restored and executed, and the report is checked against the resulting dependencies. A package cannot allow trust on its behalf.

To test one method in an `fixed` profile, use `--post`. Names without a prefix denote fields at the entry. The `result.x` record sets the field value after a successful call. The names `args.dx` and `args.minY` refer to the parameters of the chosen method. The `uint256` and `address` parameters are supported. When calculating their positions, the previous fixed-length arrays are taken into account. `msg.sender` and `msg.self` are taken from the current call frame. `+`, `-`, `*`, `/`, brackets, `==`, `!=`, `<`, `<=`, `>`, `>=` and `&&` are supported. In `--post`, the division is rounded down. For each `a / b` Lean additionally requires `0 < b`, for each `a - b` requires `b <= a`. These conditions are tested for all successful transitions, even if the expression is multiplied by zero. Intermediate results in a property are not limited to machine word width. The name should definitely choose the method. Unknown name or overload leads to rejection. In the absence of successful transitions, the condition is met trivially. Verification does not establish that there is a successful call.

```sh
hence prove examples/fixed/Buckets.lean --engine fixed \
  --post move 'manager == msg.sender && result.left + args.amount == left && result.right == right + args.amount'
```

For example, the exact quote of [Product](../examples/fixed/Product.lean) and the minimum output can be compared to the change in reserve. In [check of exchange with a fee of 0.3%](test_fixed_certify.py), the quote formula is replaced by `args.dx * 997 * y / (x * 1000 + args.dx * 997)`. Starting `python3 scripts/test_fixed_certify.py --fee` checks both directions and the wrong factor of 998.

```sh
hence prove examples/fixed/Product.lean --engine fixed --trust z3 \
  --post sellX 'y - result.y == args.dx * y / (x + args.dx) && args.minY <= y - result.y'
```

The `certify` command combines build, property validation, and binding to bytecode ERC–20. She checks the general certificate once. For each additional theorem, Lean independently checks the formulation, proof, and axioms used. The command publishes the catalog only if all checks have passed.

To automatically verify all methods, it is enough to specify the token bytecode through `--link-token`. By default, ERC‐20 from this repository is used.

```sh
hence certify examples/fixed/Product.lean .work/ProductTokens \
  --engine fixed --link-token --trust z3 --expected-calls 100
```

In [certificate](../Hence/IR/Auto/Batch/TokenCoverage.lean), `Timed.BoundTokenEffects`, Lean considers each method of the original contract. For `reserveX` and `reserveY`, it proves that there are no changing queries. For `supply`, `sellX`, and `sellY`, it outputs the translation list from the original DSL and checks it for successful bytecode calls. For each affected balance, the equality of `final + debits = initial + credits` is confirmed. The list of balance and permission keys is built automatically. The source state and code of each token must match the model, and the affected keys must occupy different slots for different logical cells. Conditions are given in `Calls.Ready` and `Calls.Separated`. Checking the list of methods does not in itself establish the value of external reads or the economic meaning of translations.

If the method alternates between balance reads and payments, specify one `--token` for each token address field. For example, for [DistinctMarket](../examples/fixed/DistinctMarket.lean), one command checks both sides of the exchange, different token addresses when deployed, and sufficient gas supply.

```sh
hence certify examples/fixed/DistinctMarket.lean .work/MarketChecks \
  --engine fixed --token coinX --token coinY --distinct coinX coinY \
  --product sellX coinX coinY 997 1000 --product sellY coinY coinX 997 1000 \
  --funded --trust native
```

In `package/` gets the usual build of Fixed. An additional `RoleLink.lean` certificate links it to a specific bytecode ERC-20 from the repository. In `--trust native` mode, the `RoleLink.lean.trust.json` file contains the certificate hash and trusted facts of the general theorem. Calls are considered in the order of execution, provided that the corresponding images are installed at the specified addresses, the state of the tokens is imaginable and the affected keys are separated. Substituting a fee in either of the two rules interrupts the review before the directory is published. `--token` and `--link-token` are mutually exclusive.

The [`--funded`](../examples/fixed/README.md#sufficient-gas-for-erc20-calls) flag adds to the `RoleLink.lean` or `TokenLink.lean` a proven sufficient amount of gas at the inlet to the frame. Applicability conditions include correct input, free locking, and successful model prediction. The `link-token` command accepts the same flag for a previously assembled client.

`link-roles --funded` is testing the same budget for multiple `--token` fields. Alternating reads and translations are supported. For `--peer` and `--account`, cost estimates are not yet available. [The two-asset example](../examples/fixed/README.md#sufficient-gas-for-erc20-calls) shows the theorem conditions and Anvil validation.

In addition, you can independently specify the expected order of payments, recipients, and the relationship of amounts to reserves, and these statements help to detect an error in the DSL itself.

For [Product](../examples/fixed/Product.lean), all five conditions are collected in [Product.rules](../examples/fixed/Product.rules). The first run only tests them on the model and produces one rule conjunction theorem. The second checks the same build conditions and links calls to the bytecode of two ERC-20 instances.

```sh
hence prove examples/fixed/Product.lean --engine fixed --trust z3 \
  --rules examples/fixed/Product.rules --out .work/ProductModel.lean

hence certify examples/fixed/Product.lean .work/ProductChecks \
  --engine fixed --trust z3 --link-token --rules examples/fixed/Product.rules
```

The file allows for one common property `constant`, `nonincreasing`, or `nondecreasing` and an arbitrary number of strings `post method condition` and `sends method calls`. Each rule takes up one line. You can leave a comment after `#`. The `prove --rules` is also available with `--package` to test the entire kit on the finished build. Specify one file. When using a file, specify a common property, `post` and `sends` only in it. If at least one rule is not proven, the command ends with an error and does not publish the result.

In the example, it is proved that the increase in the input reserve is equal to the transferred amount, and the decrease in the output reserve reaches the minimum of the user. The `--sends` option checks the exact order of all direct transfers on a successful path. You can not change the recipient, replace the token, add or skip the call. Each call requires a return of the ABI word `true`. Every difference in a transfer argument must be defined on every successful path. For example, `reserve - result.reserve` also proves `result.reserve ≤ reserve`. Division is available only in `--post`, where the denominator must be positive. Along with `--link-token`, each `Sends` proof includes `Timed.TokenOutgoing` for specific client and token bytes. Lean checks the sequence of storage changes and events on the same EVM child calls. Repeated access to one token begins from the state after the previous transfer.

For this output, the token contract must be different from the client, have verified bytes outside the precompile addresses, and start in an achievable state corresponding to its storage. Each request should be included in the stated interface and use the model-covered keys without conflicts. It's [`Calls.Ready` and `Calls.Covered`](../Hence/IR/Auto/Batch/TokenSends.lean)'s terms. From the equality for slots balances, it follows that the translation itself retains the balance. The possibility of exchanging for any gas and the matching of reserves with balances in transfers from the outside remain separate issues.

The `package/` directory is suitable for regular `verify`. Separately, `Property.lean` is stored for the property of all transitions, `Post1.lean` and `Post2.lean` for successful calls of the selected methods in order of the command line, `Sends1.lean` and `Sends2.lean` for token calls and `TokenLink.lean` for token communication. In trusted mode, each file has its own `.trust.json` report. Both `--post` and `--sends` options are available in `prove` without bytecode. `--sends` supports actions from `requireTrue` with `transfer` and `transferFrom` without additional external reads. If you omit `--link-token`, there is no inference about the behavior of the external token. Conditions for external calls are listed in [stock-exchange](../examples/fixed/README.md).

The `certify --rules` command accepts five more types of strings to verify bytecode with external tokens.

| Example of [QuotedMarket.rules](../examples/fixed/QuotedMarket.rules) or [LiquidityMarket.rules](../examples/fixed/LiquidityMarket.rules) | What's being tested |
| --- | --- |
| `token coinX` | The address field is associated with the verified ERC-20. Declare each role as a separate line. |
| `distinct coinX coinY` | With any successful creation, the addresses of these roles are different. |
| `product sellX coinX coinY 997 1000` | For a successful transaction, changes in balances, the minimum user and the maximum allowable payout are checked, followed by the method name, the input and output tokens, the numerator and the denominator of the ratio. |
| `liquidity add addLiquidity coinX coinY shares supply` | For each of the two assets on the successful path, rounding of the contribution up, the maximum user, the order of transfers and the increase in the counter of shares are checked. |
| `funded` | For externally queryed methods, [gas sufficiency at the entry](../examples/fixed/README.md#sufficient-gas-for-erc20-calls) has been proved under the conditions of the theorem. |

Lines `distinct`, `product`, `liquidity`, and `funded` require `token` roles to be declared in the same file. If the roles are specified in the file, the flags `--token`, `--distinct`, `--product`, `--funded` and `--link-token` are excluded. For a file with only model conditions and calls, you can set the token binding in the command line, as in the example of Product. The `prove` command rejects the entire rule file for tokens even with the `--package` flag.

In line `liquidity add|remove METHOD X Y LP SUPPLY`, specify two different asset roles, a share field and a separate meter. In position `LP`, a third role of the token or a local table of the type `shares[msg.sender]` is allowed. The method accepts three `uint256`s without return values. The first argument sets the number of shares, the next two are the limits of X and Y. With `remove`, the rounding of the payout down, its positivity, both lows and the decrease in the counter are checked. [Formulas and limits of verification](../examples/fixed/README.md#adding-and-withdrawing-liquidity) uses the responses of two `balanceOf` and the counter at the input to the method. Communication with physical balances requires a correct representation of the state of the tokens and the separation of keys.

To release [pool-share](../examples/fixed/README.md#internal-pool-shares), use `liquidity seed METHOD X Y shares[msg.sender] SUPPLY`. The method accepts two `uint256`s with no return values. A zero output at the entry, two positive confirmed contributions and accrual of the calling number of shares equal to the first installment are checked.

For the `UInt[address,address]` table, `token`, `distinct`, `product`, `liquidity` and `funded` are available. The `certify --pair-scope REQUESTS.json` command further checks the key splitting on pairs extracted from queries. Without this flag, the separation and coverage of pairs remain the terms of the theorem. For a full re-check, pass the source, result catalog and the same parameters to [verify_pair_bundle.py](verify_pair_bundle.py). An example of both commands is found in [SharePool](../examples/fixed/README.md#transferring-shares-with-an-allowance). If `funded` is specified in the file, the recheck also reproduces the gas table for methods with external calls. When setting roles through `--token`, use `--funded` on both commands.

For `prove`, without reference to the method, select one comparison with the original value of the expression. For example, `--nonincreasing reserve` will check that the reserve is not growing, `--constant 'total()'` will check the retention of the amount, and `--nondecreasing 'x * y'` will check the non-decrease of the product. The expression must be calculated for all states above `UInt`. The `--nonincreasing reserve` test does not require you to select the upper limit of the reserve.

The `prove` and `upgrade` commands take the same `--trust` parameter. In `prove` without `--package`, the proof only applies to DSL transitions. For the `auto` scalar profile, the `--out` file contains a model proof and when the package is explicitly indicated. In this case, the transfer of the property to an arbitrary finite history of calls of this code is further checked. The `upgrade` will test both versions, match the status of existing fields and the ability to use new free slots. Transitions with data movement and implementation replacement rights require separate verification.

If `--out A.lean` is specified and additional trust is allowed, `A.lean.trust.json` with the general theorem dependencies is written next to it. In the absence of `--out`, the report is printed. For input packages, a routine check and a selected trusted profile are supported. The verifier receives the report of each trusted package again before the proof is combined.

```sh
python scripts/test_trust_composition.py --solver cvc5 --only histories
python scripts/test_trust_composition.py --solver z3 --only replacements
```

The tests check the monotony of the maximum square and the transition from the `x + y ≤ 100` limit to `x * y ≤ 2500` with the addition of a zero field. In negative versions, the requirement for a new maximum is removed and the permissible product is reduced to 2499.

### Reproduction of Compiler Verification

The following commands create a separate compiler regression archive. For the published alpha.3 source distribution and its two reference certificates, use the [alpha release procedure](../docs/alpha.md#verify-the-archive).

To reproduce the compiler regression archive, you need Git, GNU tar, sha256sum and an environment with **both** solvers from [requirements-solvers.txt](../requirements-solvers.txt). Run commands from a trusted copy of the project. It is convenient to use a separate empty directory to recheck.

```sh
revision=$(git rev-parse HEAD)
python3 scripts/release.py --revision "$revision" --trusted --compiler-only
name=hence-$(printf %.12s "$revision")-trusted-compiler
unpacked=$(mktemp -d)
tar -xzf ".work/releases/$name.tar.gz" -C "$unpacked"
python3 scripts/verify_release.py "$unpacked/$name" --revision "$revision" --trusted --compiler-only
```

[Builder.](release.py) takes the `git archive` of the selected commit. Uncommitted changes he misses. For local editing, first run `hence.py build` and `verify` on your file. Once committed, the new example will be archived as a source. For its certificate to also be validated and stored at each release, you need to explicitly include an example in [check-in](trust_suite.py). The full [engine_suite.py](engine_suite.py) build list is used separately.

In the short release, the [compiler](compiler_regressions.py) is first launched. Lean checks the constructor with a time frame given relative to the block time and rejects seven byte changes. For [FixedPoint](../examples/rates/FixedPoint.hence), [Wide](../examples/rates/Wide.hence), [Price](../examples/rates/Price.hence) and [Invoice](../examples/rates/Invoice.hence), the generation of arithmetic blocks is checked. To further test their proof and negative examples, run `python3 scripts/compiler_regressions.py --linked`. The short release does not require Anvil and does not measure gas.

| Example | What goes into the certificate check |
| --- | --- |
| [Claim](../examples/auto/Claim.hence) | Normal validation vs. `--trust native`. Comparison of source, ABI, plan, initcode and runtime |
| [Matching](../examples/auto/Matching.hence) | Z3 and cvc5 check for the same queries, bytes, ABI and plan are also checked, 2499 boundary, unauthorized trust mode, and report swapping are rejected. |
| [TwoWay](../examples/auto/curves/TwoWay.hence) | `x * y` non-decrease for the finite histories of this bytecode in strict mode |
| [Peak and Migration](trust_composition.py) | Generated Sources. cvc5 checks for `high * high` non-decrease in model and bytecode calls. Z3 checks for state compatibility when replacing `Bounds`. Included negative examples |
| [CertifiedPeer](trust_peer.py) | `Matching.hence` makes a version with `current` and `room` methods, then `Quotes` client with the reverse order of methods, checks both packages with Z3 and fails when you delete the used fact from the client report. |

The composition of the build is recorded in `artifacts/Trusted/manifest.json`. For the client see `composition.CertifiedPeer` and `CertifiedPeer/linked/trust.json` and `CertifiedPeer/linked/assumptions.json` files in the same folder. The [Independent verification](verify_release.py) repeats the build by trusted revision. The v2 format requires a certificate for the client. There was no such test in the old v1. Version v4 includes `Count-native`, `CountCache-native`, and `composition.FixedLink` co-proof with bytecode hashes, certificates, terms, and a trust report.

In v5, a separate conditional proof `composition.FixedAssumed` for [CountCache](../examples/fixed/CountCache.lean) is added. Once created and supported, `saved ≤ 100` direct call histories, if each successful `uint256` response to a client `count()` request to any address does not exceed 100. This assumption cannot be derived from `FixedLink`. The `increase` method of the [Count](../examples/fixed/Count.lean) contract exceeds 100.

For a separate repeat in a trusted revision, specify `--package` from the unpacked release catalog. In the `artifacts/Trusted/FixedAssumed` folder are `FixedAssumed.lean` and two accompanying files with the suffixes `.assumptions.json` and `.trust.json`. Both contain SHA-256 proof. When fully verified, the archive does not set a boundary or assumptions, they are selected by the audited audit.

```sh
hence prove examples/fixed/CountCache.lean --engine fixed --trust native \
  --bound 'saved <= 100' --assume 'count() <= 100' \
  --package "$unpacked/$name/artifacts/Trusted/CountCache-native" --out .work/FixedAssumed.lean
```

V6 includes `composition.TokenLink` for [Collection](../examples/fixed/Collection.lean) and specific ERC–20. In v7, section `composition.Product` adds [exchanger](../examples/fixed/Product.lean), a non-decreasing test of the reserve product, and two rounding estimates for `sellX` and `sellY`. In v8, both directions are additionally related to the arguments of ABI. The input reserve increases exactly by the amount applied, and the output decreases at least by a predetermined minimum. In v9, the exact addresses, amounts, order of external calls and responses of both parties are additionally checked. In v10, Lean associates these requests with the execution of token child calls, including status and events. In v11, it automatically checks all methods, displays the affected keys and proves the total change in the balance of each affected account. Section `artifacts/Trusted/Product` contains a tested package, six theorems, and separate reports on axioms. The verifier repeats the build from the selected commit and checks all the files. Boundaries refer to successful exchanges in supported histories. To infer token actions, the code, status, and keys of each ERC–20 are required.

Starting with v12, the verifier also requires [Timed.BoundTokenValues](../Hence/IR/Auto/Batch/TokenValues.lean) in the certificates of both clients. For successful direct call of the method without outgoing payments (`NoSends`), the returned words ERC-20 are consistent with the state of the token at the input. `Calls.Ready` is required for the affected keys. The `Calls.Separated` limitation refers to proof of payment. The v11 archives are checked under the same conditions.

In v13, the manifest includes SHA–256 of the `Product.rules` file. The verifier checks each rule against the expected release conditions and the formulation of the corresponding theorem. A separate full assembly check regenerates certificates from a recorded audit.

In v20, the `DistinctMarket` test requires `RoleLink.schedule` and both `frameGas` boundaries in the manifesto. The tester compares signatures, bytes, order of calls and numerical estimates in the final theorem. The review of earlier archives retains the original conditions for their release.

In v21, [LiquidityMarket](../examples/fixed/LiquidityMarket.lean) is further verified with [rules](../examples/fixed/LiquidityMarket.rules) and three external tokens. Section `composition.LiquidityMarket` links bytecode, ABI, and Lean to both sides of the exchange and rounding up when depositing and withdrawing liquidity. The `artifacts/Trusted/LiquidityMarket` directory contains a package, a standalone `RoleLink.lean` file, and its report. Re-assembly uses the `--expected-calls 100`. That's the prediction for the optimizer. The number of calls in history is not limited.

The pool issues pre-released shares from the final stock. Before the first successful `seed`, it needs to hand over the entire issue of the third token. For successful payment, the rounding of the amount of both contributions upwards is proved, for withdrawal - rounding of payments downwards. The rules use token responses and a current share counter. Payment execution statements require compliance with the initial state of the tokens and separation of the keys used. Proof of rounding of one transaction does not establish an economic outcome for future participants.

In v22, you also need a partition `composition.PoolShares` with [rules for local shares](../examples/fixed/PoolShares.rules). Nine methods, two external tokens, and claims of successful `seed`, `addLiquidity`, `removeLiquidity`, `sellX`, and `sellY` transactions are being verified. `frameGas` has seven methods with external requests. The scores of two local reading methods are available via `verify --gas`.

The `--trusted --compiler-only` build has a separate version of the `sharePool` partition. The version is determined by the selected revision of Git. The first version checks the history of 13 methods with external ABI calls. In the second version, the `artifacts/SharePool` catalog also includes the `RoleLink.lean` certificate and its report. [five economic rules](../examples/fixed/SharePool.rules), the code of both tokens and the key sharing for pairs from [57 requests](../bench/results/share_pool_compilers/strict/requests.json) are checked. The third version requires an [warranty](../examples/fixed/README.md#what-a-callback-might-see). In the manifesto, `sharePool.client.callbacks` points to `PairHistory.Callbacks` and `sharePool.callbacks` to `PairHistory.RoleCallbacks` for two certified tokens. The current build uses the `--optimize --expected-calls 100`. In [comparison](../bench/results/share_pool_compilers/README.md), the executable code matches this package. The creation code is different because here the constructor requires the exact length of the arguments. This package does not include proof of gas sufficiency.

The `--compiler-only` flag requires `--trusted` and excludes `--linked` in the release and archive verification commands. For a full research build with five composite packages, use `--trusted --linked`. ThreePool and Market protocols are not included in the short check.

## Model property

```sh
pool=examples/auto/Product.hence
hence prove "$pool" --nondecreasing 'x * y' --out .work/PoolPolicy.lean --engine alpha
hence prove "$pool" --nondecreasing 'x * y' --out .work/PoolPolicy.lean --check --engine alpha
hence build "$pool" .work/Pool --engine alpha
hence prove "$pool" --nondecreasing 'x * y' --out .work/PoolPolicy.lean --check --package .work/Pool --engine alpha
```

The first two commands prove and replay a property of the DSL model alone. The expression can reference scalar fields and definitions. When a constructor takes arguments, the theorem covers transitions after any admissible initialization. Constructor arguments are out of scope in the expression. For example, use `hence prove examples/auto/Initial.hence --nonincreasing held`.

Auto supports `prove --check` for `--constant`, `--nondecreasing`, `--nonincreasing`, `--nondecreasing-ratio`, `--conserves-supply`, `--property` and `--indexed-relation`. Give the original source, property and existing proof path. The checker regenerates the proof locally, compares it byte for byte, then sends only its own reconstruction to Lean. It leaves the files unchanged. Changes to the source, query or generator may require a new proof. For a trusted scalar or ratio proof, repeat the original `--trust` policy and supply the adjacent `.lean.trust.json` report. Replay checks the full list of trusted facts. Ratio proofs accept strict or native replay. Supply model proofs use the strict policy.

The last command lifts that same model proof to a specific implementation. The checker independently reconstructs the package's deployment and runtime obligations, including constructor inputs and ABI, and checks the combined theorem. Repeat `--package` to check that implementation again. A proof saved with `--out` contains only the model part. With `--trust` the report covers the combined theorem, so repeat the original package choice as well.

For a [history](../Hence/IR/Auto/WorldProperty.lean), the theorem compares each pair of consecutive states and also the initial and final states. Calls start in an entered frame from an admissible state. Inputs, senders and gas budgets may vary. Storage and code addresses remain fixed and can differ from each other. The checker also proves that the decoded state at transaction boundaries depends only on persistent storage. See [examples and limits](../examples/auto/README.md).

### Collision-free storage for a binary relation

```sh
token=examples/fixed/Token.hence
hence prove "$token" --indexed-relation limit --capacity 2 --out .work/Rights.lean --engine alpha
hence prove "$token" --indexed-relation limit --capacity 2 --out .work/Rights.lean --check --engine alpha
```

The [model proof](../Hence/IR/Auto/RelationSource.lean) covers initialization and every admitted method transition of the parsed source. The contract must declare one binary relation. A branch may assign or debit one pair, with a result provably below 2^256. Both keys range over all addresses. An owner and spender may coincide.

In this example the first positive allowance for each new spender allocates a permanent ID. After the first two spenders, recording a positive allowance for a third requires more space. All owners can still use either known spender. Revocation leaves the ID allocated. Writing zero for an unknown spender works even at capacity. This is a resource condition of the storage implementation. The DSL still specifies unbounded logical allowances.

The [layout](../Hence/IR/Auto/Relation.lean) combines a 95-bit ID with a 160-bit address. Lean proves separation, exact lookup, the condition for exhausted capacity, and preservation of other pairs and unrelated storage. The default capacity is 2^95 − 2. Smaller positive values let you exercise the same rule with a short history. Replay must use the original capacity and trust policy (strict by default, or `--trust native`). This profile certifies the storage representation only. It accepts no `--package` and makes no claim about emitted bytecode.

### Migrating indexed user rights

An implementation may move `supply` to a different slot or reserve more spender IDs. The upgrade must preserve every balance and every ordered allowance, including revoked, unlimited, and never-used pairs. The following example inserts a zero-initialized word before `supply` and doubles the column limit.

```sh
mkdir -p .work
token=examples/fixed/Token.hence
sed 's/^  state supply:/  state counter: UInt\n  state supply:/' "$token" > .work/Next.hence
set -- "$token" .work/Next.hence --indexed-relation limit --capacity 2 --new-capacity 4 \
  --migration-proxy 0x12f 0x12d 0x12e --migration-code .work/IndexedProxy.hex \
  --out .work/IndexedUpgrade.lean --trust native
hence migrate-indexed "$@"
hence migrate-indexed "$@" --check
```

The [joint certificate](../Hence/IR/Auto/Relation/Migration.lean) checks the literal proxy runtime for `upgrade()`, including the three configured addresses, authorized commit, static calls, insufficient gas, wrong caller, nonzero value and replay. Lean checks compatibility of the published ABI and existing methods and verifies the indexed storage model of each source. With source alone, direct words follow declaration order. When you attach a package, Lean checks its physical slots against those declarations and the actual bytecode. The names must match exactly and the slots must be distinct. For any admissible starting state, a successful migration preserves every decoded value and all permanent IDs, sets the version tag, and establishes the replacement invariant. Any added scalar starts at zero. New methods need their own policy review.

Use one indexed relation, with up to 32 scalar and address words in total and 255 balance banks. Scalars can move or be added. Keep the relation, bank order, address declarations and invariants unchanged. Omit `--new-capacity` to preserve the limit. Increasing it requires zero storage for every newly available column. The migration reads no list of users.

The proxy must start in the certified layout with its version tag clear. A package built with the fixed account-book layout cannot supply this storage. The example above checks both source models and the administrative arm. Strict replay is the default. For native replay, keep the adjacent `.lean.trust.json` report and repeat `--trust native`.

To include the actual application code, attach either or both indexed Auto packages. This example adds a getter to [Limits](../examples/auto/Limits.hence) that takes the same two addresses in the reverse order.

```sh
mkdir -p .work
old=examples/auto/Limits.hence
sed '$d' "$old" > .work/Extended.hence
printf '  external view mirrored(user: Member, peer: Member) = quota(peer, user)\n}\n' >> .work/Extended.hence
hence build "$old" .work/Before --engine auto --trust native
hence build .work/Extended.hence .work/After --engine auto --trust native
set -- "$old" .work/Extended.hence --indexed-relation quota \
  --capacity 39614081257132168796771975166 --package .work/Before --new-package .work/After \
  --migration-create 0x12f 0x12d 128 --migration-init .work/Limits.init.hex \
  --migration-code .work/LimitsProxy.hex \
  --out .work/LimitsUpgrade.lean --trust native
hence migrate-indexed "$@"
hence migrate-indexed "$@" --check
```

Each attached package must match its own source, layout and column limit. The standalone compiler uses 2^95 − 2 columns. With an earlier package this leaves no room to increase the limit. The verifier regenerates the proof of each package independently and binds its literal creation and runtime bytes into the [joint claim](../Hence/IR/Auto/Relation/MigrationRuntime.lean).

With both packages, `--migration-init` generates the proxy creation bytes. The [`Begins` theorem](../Hence/IR/Auto/Relation/MigrationDeploy.lean) runs all three constructors, establishes the initial proxy storage described by the earlier source, and proves that the code for both implementations and the proxy is installed with version zero active. This example uses two argument-free constructors.

The example binds the administrator to `0x12f`. The verifier checks the three CREATE addresses for sender `0x12d` and nonces 128, 129 and 130. The transactions must deploy `Before/creation.hex`, `After/creation.hex` and `Limits.init.hex` in that order. Each destination must be vacant and each transaction must supply zero value and enough gas. The sender's actual account nonce, signatures and ETH settlement belong to the transaction envelope.

For a placement chosen elsewhere, replace `--migration-create` and its arguments with `--migration-proxy ADMIN FIRST SECOND`. Keeping `--migration-init` proves the constructors under the placement assumptions. Omitting it leaves proxy installation and initial storage to the deployer. Repeat the same arguments with `--check` to recheck the exact bytes and proof.

For a token with a constructor argument you can test the same path with balances and allowances. This edit adds a getter and reserves slot zero for `counter`. The compiler now puts `supply` in slot one. Declaring a new field alone can leave the original slot unchanged.

```sh
mkdir -p .work
token=examples/fixed/Token.hence
sed 's/^  state supply:/  state counter: UInt\n  state supply:/
     s/^    supply = initial/    counter = 0\n    supply = initial/
     s/^  external view totalSupply/  external view count() = counter\n  external view totalSupply/' \
  "$token" > .work/Shift.hence
hence build "$token" .work/TokenV1 --engine auto --trust native
hence build .work/Shift.hence .work/TokenV2 --engine auto --trust native
set -- "$token" .work/Shift.hence --indexed-relation limit \
  --capacity 39614081257132168796771975166 --package .work/TokenV1 --new-package .work/TokenV2 \
  --migration-create 0x12f 0x12d 128 --migration-init .work/Token.init.hex \
  --migration-code .work/TokenProxy.hex --out .work/TokenUpgrade.lean --trust native
hence migrate-indexed "$@"
hence migrate-indexed "$@" --check
```

Append ABI-encoded arguments to **each** creation image when deploying. For this token each suffix is one 32-byte big-endian `initial` value. The [parameterized deployment theorem](../Hence/IR/Auto/Relation/MigrationBatchDeploy.lean) covers three independently chosen valid argument tuples, with the constructor guards and sufficient gas for each transaction. Only the third transaction sets the proxy’s initial supply and credits its sender. The proxy runs the earlier constructor once and never reruns the replacement constructor on its own storage.

Both attached packages must use the same constructor profile, either argument-free or parameterized. Indexed migrations currently require direct scalar words and unchanged balance banks. Run `python3 -B scripts/test_indexed_migration.py --batch --anvil` to deploy all three images, then exercise delegated transfers and allowance checks across the upgrade.

For each attached package, successful direct deployment followed by any finite history of entered calls gives a valid indexed state and a clear version tag. From any valid indexed state, calls preserve the reserved region above the table, including a tag already set to one. Gas, calldata and callers may differ at every step. The proof assumes a valid call environment.

With both packages, Lean also proves `Transition`. The old implementation starts from successful creation. After any call history, an authorized, non-static `upgrade()` rolls back below its required gas and commits with sufficient gas. The committed state has the same balances, approvals and IDs. Calls to the new runtime start in this state, without a new constructor. Every subsequent history preserves validity and version one.

For each attached version, [`DelegatesWith`](../Hence/IR/Auto/Relation/MigrationCalls.lean) covers every non-administrative call to the installed proxy. It proves the exact result for the given gas, including depth failure and running out of gas before, during or after `DELEGATECALL`. The index stays valid and the version tag stays fixed. A successful child can still be rolled back by the proxy.

At entry, the frame must execute the proxy code. The selected implementation must be installed at its configured address. Storage must satisfy the active version’s invariant. The child's receipt is checked against the DSL, including malformed input, static writes and a full index.

The [request length table](#authorizing-a-single-migration-through-a-proxy) covers both ABIs, including methods added in the second version. With the corresponding package attached, appending bytes to a complete method request leaves the entire proxy outcome unchanged at the same gas on entry. This includes out-of-gas failures. For example, after the token upgrade the proxy copies just four bytes for `count()` even with a 4096-byte suffix. Callers still pay intrinsic gas for the extra transaction bytes.

With **both** packages, the checker also requires [`Sequences`](../Hence/IR/Auto/Relation/MigrationSeries.lean). From the installed code and valid first epoch, every finite series of direct proxy frames has a receipt at every step. Each invocation can continue the transaction or [start a fresh one](../Hence/World/Series.lean). The same rule covers both constructor profiles. With `--migration-init`, the three successful launches establish the starting conditions. Without it, the installation and initial state are premises.

* A successful ordinary call follows a method in the active DSL with the decoded arguments and return data.
* Only a successful non-static, zero-value `upgrade()` by the configured admin can change the version. It preserves the full decoded state. There can be at most one such change.
* A failure restores the journal at frame entry, including the version and user rights. This holds even if the implementation succeeded and the proxy ran out of gas on return.

The history proof retains the original invariant in both epochs. Use [`Migration.Series.tracked` or `Migration.Series.ordered`](../Hence/IR/Auto/MigrationHistory.lean) for properties proved in both source models. The history starts at frame entry and covers no intervening calls to other targets, transaction fees or ETH transfer by the caller. It does not guarantee a successful call for every gas budget.

If you generated the proxy before the length table was introduced, rerun `migrate-indexed` with fresh `--out` and `--migration-code` paths and a fresh `--migration-init` path if applicable. You can reuse both application packages. Replay rejects the older proxy and proof. A deployed proxy with the old runtime retains its original behavior.

### Indexed Auto bytecode

```sh
source=examples/auto/Limits.hence
hence explain "$source" --engine alpha
hence build "$source" .work/Limits --engine alpha
hence verify "$source" .work/Limits --engine alpha
```

For [Limits](../examples/auto/Limits.hence), Auto emits creation and runtime bytecode with the collision-free layout. A positive write to a new second key reserves one of 2^95 − 2 permanent IDs. If the table is full, that write reverts without changing state. Reads, zero writes and writes to known second keys need no new ID. The capacity belongs to the implementation. The checker pins it independently of the package.

The [certificate](../Hence/IR/Auto/Relation/Runtime.lean) binds both byte strings to the parsed source, including zero initialization, selector dispatch, malformed calldata, static calls, the ABI result, the exact surviving entries and the physical writes. It checks that every successful transition restores the storage invariant. The [World guarantee](../Hence/IR/Auto/Relation/World.lean) starts in an entered frame with the certified code and valid storage. It includes out-of-gas behavior and equality of receipts after appending arbitrary bytes to valid calldata.

The standalone profile accepts one zero-initialized binary relation, up to eight methods and up to seven individual static arguments per method. Methods can read one pair, or assign or debit a uint256 argument or literal and return `true`. A debit can optionally skip the maximum value of the same pair with `if quota(grantor, me) != 2^256 - 1`. An uncovered debit reverts. No debit allocates a new ID, even when both the grant and the debit are zero. A child `STATICCALL` can succeed when the guard skips the only write. Attempting a write causes a static exception.

For [Token](../examples/fixed/Token.hence), the default engine uses the account book. Select Auto explicitly to build the same six methods with the indexed representation.

```sh
token=examples/fixed/Token.hence
hence prove "$token" --constant supply --out .work/Supply.lean --engine alpha
hence build "$token" .work/AutoToken --engine auto --qualify
hence verify "$token" .work/AutoToken --engine auto --qualify
hence prove "$token" --constant supply --out .work/Supply.lean --check --package .work/AutoToken --engine alpha
```

The first command proves that every transition preserves the scalar `supply`. The contract invariant alone would allow a mint that increased both balances and supply. This separate property rules out that transition. The proof imports only the source model and its [relation lemmas](../Hence/DSL/Property/Relation.lean).

The last command checks the same proof against the literal creation and runtime bytes. The [history theorem](../Hence/IR/Auto/Relation/Property.lean) applies to any finite sequence of direct calls from a valid indexed layout, including failed calls. The deployment theorem establishes such a layout after a successful constructor. Indexed packages with a batch constructor also support `--nondecreasing` and `--nonincreasing` on scalar expressions. Use strict replay as shown to reuse a source-only file across deployments. With `--trust native`, the accompanying trust report is specific to the full request.

The [combined certificate](../Hence/IR/Auto/Relation/Mixed.lean) checks the constructor, balances, supply, allowances and event sequence against the original source. The constructor can initialize scalar and entity fields. The relation starts empty. This profile supports field-sum invariants, grants with optional events and debits with a field or scalar write. It checks at most one pair per method. Both indexed profiles support strict checking and `--trust native`. They exclude links, the ordinary `upgrade` command and tuning.

Use `--qualify` to check gas and reachability together. Use `--gas` alone for a creation budget and a bound per method. On this token, the frame budgets are 73,803 for `approve` and 80,341 for `transferFrom`. These are conservative limits for an entered frame before refunds. A new spender can still exhaust the ID space. The [funded outcome theorem](../Hence/IR/Auto/Relation/Funding.lean) identifies that case and requires an empty revert with the original journal. Adding `--gas` when verifying a package built without it leaves the package intact and produces a separate proof.

Both profiles check [every finite series of direct calls](../docs/conformance.md#indexed-storage) from successful installation, including rollbacks. The optional `--cover` check also finds a successful path for every ABI entry. For this token, the path for `transferFrom` starts with an approval by the owner. Save the `witness` field of the `Entry coverage` record as JSON and use `--paths FILE` to replay it against the same source and bytecode. Removing the approval leaves a positive transfer without permission and verification fails.

For example, the compiler may debit the allowance before checking the balance. If the balance is insufficient, the entire call reverts, including that debit. If the owner and recipient coincide, the balance stays constant and a finite allowance still decreases. The [guarded debit](../Hence/IR/Auto/Relation/Join.lean) skips an unlimited allowance. Both paths continue into the same balance and event code. Exhaustion can affect only a positive approval for a previously unseen spender. It never blocks a transfer under an existing allowance.

### Exact backing per share

```sh
vault=examples/auto/ShareLedger.hence
hence prove "$vault" --nondecreasing-ratio assets issued --out .work/Backing.lean --engine alpha
hence build "$vault" .work/Shares --engine alpha
hence prove "$vault" --nondecreasing-ratio assets issued --out .work/Backing.lean --check --package .work/Shares --engine alpha
```

The [claim](../Hence/DSL/Property/Ratio.lean) compares two distinct `UInt` state fields. If the initial pair is `(A, S)` and the final pair is `(B, T)`, every finite history must satisfy both `A * T <= B * S` and `S = 0 → T = 0`. Products are exact. Redeeming the last share is allowed. Once issuance reaches zero, it must stay there. A vault with a separate restart phase needs a different property. This proof concerns the two recorded totals. It does not establish external token settlement, price oracle correctness or a lower bound on each user's payout.

The first command checks the source model alone. The optional `--out` saves that model proof. With `--package`, the checker independently reconstructs the deployment and runtime obligations. It transfers the property to every storage run starting in a valid state and every [World receipt](../Hence/IR/Auto/WorldProperty.lean) with the same storage and code addresses. Reverts preserve the ratio. The current generator supports Auto contracts without constructor arguments, simultaneous credits or debits, floor and ceiling quotes, and methods that leave both totals unchanged. Kernel replay is the default. To use native replay, pass `--trust native` on both proof commands and keep the `.lean.trust.json` report alongside the proof. Native replay accepts either a strict or native package. Strict replay requires a strict package. An unsupported update or a failed arithmetic proof produces no certificate.

## Upgrades without data migration

```sh
hence build examples/auto/Reserve.hence .work/First --engine alpha
hence build examples/auto/ReserveV2.hence .work/Next --layout-from .work/First --engine alpha
hence upgrade examples/auto/Reserve.hence .work/First \
  examples/auto/ReserveV2.hence .work/Next --keep-abi --out .work/Replacement.lean
```

The `--layout-from` tells the generator which physical slots to keep behind the names. `upgrade` rechecks both specifications, ABI and both sets of bytes. It tests [compatibility](../Hence/IR/Auto/Upgrade.lean) on all states satisfying old invariants with zero unoccupied slots. Any field of the previous version should be kept with its value, each new field should read as zero when replaced. All new invariants must be used at the same time. These conditions are also checked for fields calculated from formulas.

Every Auto upgrade also checks [state uniqueness](../Hence/DSL/Determinism.lean) for both source files. For a given starting state, call context and sequence of replies, every method and the constructor must admit at most one final state. This includes constructors with parameters. Uniqueness alone does not guarantee success. The gas and execution certificates establish when a call must succeed.

Each implementation also carries a [calldata suffix proof](../Hence/IR/Auto/Extension.lean) tied to its source and runtime. Given a complete static ABI request and the same frame gas, appending bytes preserves the decoded arguments and the execution receipt under the implementation's entry assumptions. This statement covers calls to the two implementations. Proxy dispatch and migration use their own entry conditions.

The [Compatible.migrateVersion](../Hence/IR/Auto/Version.lean) theorem applies the result after successful creation and any finite call history. The implementation between calls is replaced, the data stays in place. The second version is not started when replaced. This profile does not check the mechanism of changing the code, the authority of the administrator and the presence of service slots proxy.

Without additional flags, you can change the interface. `--keep-abi` requires you to save methods, input and output types, call mode, `indexed` position events, and typed errors. New methods are acceptable. In the example above, the `available()` method still returns `uint256`, but the limit has increased from 10 000 to 20 000.

To preserve the logic of the old methods, use `--keep-behavior`. It includes `--keep-abi`. For [ExtendedReserve](../examples/auto/ExtendedReserve.hence), it passes, for [ReserveV2](../examples/auto/ReserveV2.hence), it indicates the first invariant and methods `available` and `book`.

```sh
hence build examples/auto/ExtendedReserve.hence .work/Extended --layout-from .work/First --engine alpha
hence upgrade examples/auto/Reserve.hence .work/First \
  examples/auto/ExtendedReserve.hence .work/Extended --keep-behavior --out .work/Retained.lean
```

[Behavior retention](../Hence/IR/Auto/Retention.lean) checks the previous invariants, lock policy and method plans. For an old method on a valid replacement state, the same inputs and replies give the same plan. If the new code succeeds, its logical result must satisfy the old specification. State uniqueness rules out choosing another solution to the old equations. Gas costs can change.

Declarations may move within the file. A formula written differently, even if mathematically equivalent, may need a separate proof. A new method can still affect future states.

In the release archive, the `pair.json` file links the migration certificate to the hashes of both manifestos. The `retention` field contains `abi` or `behavior` if the pair is checked accordingly. In the absence of a field, only the compatibility of the state is checked.

## Migrating an Auto storage layout

Build each layout independently and request a migration proof with `--migrate-layout`. Without this flag, `upgrade` requires the old storage words to work in place.

```sh
rate=examples/auto/curves/Rate.hence
hence build "$rate" .work/RatePacked --engine auto --pack
hence build "$rate" .work/RatePlain --engine auto
hence upgrade "$rate" .work/RatePacked "$rate" .work/RatePlain \
  --migrate-layout --keep-behavior --out .work/Unpack.lean
```

[Rate](../examples/auto/curves/Rate.hence) stores both values in word `w` at slot 0. The generated plan writes `w % 2^112` to slot 0 and `w / 2^112 + 1` to slot 1. Both expressions read the original snapshot. Reading slot 0 after overwriting it would lose the number of units. Reversing the packages proves repacking and clears slot 1.

The [certificate](../Hence/IR/Auto/Recode.lean) binds both programs, both layouts, the exact write plan and the retention flags. For every valid old state with unused slots zero, Lean checks word bounds, distinct write targets, preservation of every old logical value including the derived rate, zero initialization of new fields and all new invariants. Existing address banks must stay in place. Writes cannot touch any bank. By default this proves the mathematical transformation between transactions.

### Compiling a migration runtime

Add `--migration-code` to produce EVM runtime bytes and prove that running those exact bytes implements the checked plan.

```sh
hence upgrade "$rate" .work/RatePacked "$rate" .work/RatePlain \
  --migrate-layout --migration-code .work/unpack.hex --keep-behavior --out .work/UnpackCode.lean
```

**Never expose the unguarded runtime as a public upgrade.** Without `--migration-proxy` or `--migration-create`, the hex file contains unguarded code for a frame using the old storage owner's slots. It has no constructor, selector, caller check or replay protection. It will try to migrate on any non-static call with any calldata. A surrounding protocol must authorize the operation, execute it exactly once and atomically switch to the new implementation only on success. This command writes files locally and sends no transaction. The proof assumes unused slots are zero. A proxy with private administrator or implementation slots needs a separate proof of its storage model and control flow.

The compiler reads all source values before writing any target. The [execution certificate](../Hence/IR/Auto/RecodeCode.lean) checks the exact bytes at PC 0, the gas threshold for each entry state, unchanged logs, empty output, the full storage result and satisfaction of the new specification. A static frame or insufficient gas faults and rolls back the frame. The history theorem carries validity from a successful old deployment through any sequence of old calls, the successful migration and any sequence of new calls. Frame gas excludes the cost of entering the frame. The compiler supports scalar moves, packed lanes, two-word values and clearing retired slots. An unguarded runtime requires at least one scalar write. The proxy modes also support switching the version alone. Unproved arithmetic, layout overlap or a moved bank prevent issuance.

#### Storing a previously computed field

The packed [Rate](../examples/auto/curves/Rate.hence) implementation computes `rate` from `budget` and `units` on each read. Suppose the next version stores the quote in slot 2. With a budget of 123 and five units, migration must store 24 there. The new constructor's initial value of zero only applies to a fresh deployment.

This example uses the packed package above. Explicitly initializing the rate in the new version makes Auto allocate a word for it. The two versions retain the same invariant and method bodies.

```sh
sed 's/units = 1 }/units = 1 rate = 0 }/' "$rate" > .work/StoredRate.hence
hence build .work/StoredRate.hence .work/StoredRate --engine auto
hence upgrade "$rate" .work/RatePacked .work/StoredRate.hence .work/StoredRate \
  --migrate-layout --keep-behavior --migration-create 0x12f 0x12d 128 \
  --migration-code .work/Quote.hex --migration-init .work/Quote.init --out .work/Quote.lean
```

Repeat the upgrade command with `--check` to replay the saved certificate. The addresses and starting nonce are local examples. The proxy uses the one-time administrator gate described below.

Auto can lower a checked layout formula over literals, single words and packed lanes into migration bytecode. It supports addition, subtraction, multiplication and integer division within the layout expression grammar. Lean must prove that each subtraction is defined, every divisor is positive and the emitted instructions preserve the exact decoded value. Formulas that require reading both limbs of a wide input remain unsupported. Moving a wide value itself still works.

Run `python3 -B scripts/test_auto_recode.py --linked --anvil` with the benchmark toolchain to replay both directions in a local Cancun node. The test replaces code at the same address to isolate the storage transform. It checks a failed transaction, an ordinary quote and both 112-bit fields at their upper bound.

### Checking a supplied Auto upgrade

Repeat the upgrade command with `--check` and point `--out` at the existing proof. For the unguarded example above, run

```sh
hence upgrade "$rate" .work/RatePacked "$rate" .work/RatePlain \
  --migrate-layout --migration-code .work/unpack.hex --keep-behavior --out .work/UnpackCode.lean --check
```

Use the sources and policy you intend to authorize. For the proxy examples below, include the intended administrator, implementation addresses or sender and nonce, initcode, ordered reader packages and any `--funded` requirement. The checker reads the received runtime, initcode and reader images directly. It reconstructs the Lean certificate locally, compares it byte for byte with the supplied proof and checks it against a separate request. It never imports the supplied proof or rewrites the delivery. Migration hex files must contain lowercase byte pairs with a final newline and no `0x` prefix.

Strict replay rejects a trust sidecar. To accept an explicit policy, repeat `--trust native`, `--trust z3` or `--trust cvc5`. The checker reconstructs the trust report and compares the entire `<proof>.trust.json`, including the proof digest and each additional fact. A successful check covers only the requested upgrade and its stated assumptions. It does not inspect a live deployment.

### Authorizing a single migration through a proxy

Add `--migration-proxy ADMIN FIRST SECOND` to emit a proxy runtime with two fixed implementation addresses. The three arguments are distinct hex addresses. These example addresses are placeholders.

```sh
hence upgrade "$rate" .work/RatePacked "$rate" .work/RatePlain \
  --migrate-layout --migration-code .work/rate-proxy.hex \
  --migration-proxy 0x12f 0x12d 0x12e --keep-behavior --out .work/RateProxy.lean
```

**Runtime only by default.** Without `--migration-init`, the proof starts with valid earlier storage in the proxy, version zero and unused slots zero. Both implementation runtimes must be present at the specified addresses. An implementation constructor initializes its own storage. Other contracts depending on this address need separate validation.

**Calldata and gas.** For an Auto migration proxy, including `--funded` and `--migration-reader`, the compiler chooses one table of static request lengths for both versions. Each entry counts the selector and the wire words. For example, `totalAssets()` needs 4 bytes and `gain(uint256)` needs 36. The proxy copies at most that many bytes and never pads a short request. Both implementations still check the full selector and decode arguments. For a complete method request in the active version, appending arbitrary bytes preserves the entire outcome at equal gas on entry to the proxy. Longer transactions can still cost more intrinsic gas.

The table uses five consecutive bits of the selector. The compiler tries the high and low bits first, then all 26 remaining windows. Two methods can share an entry if they need the same number of bytes. Lean checks the lengths against both source files, including newly added methods. If no supported table fits, compilation stops. The table handles up to seven static input words per method. The scalar relay accepts empty or single-word results and typed errors up to 100 bytes. The length calculation adds 40 gas for the high bits or 46 for a masked index when the copied length stays the same. Regenerate any proxy runtime, initcode and upgrade proof that used full forwarding before running `--check`. You can reuse the implementation packages.

The [protocol theorem](../Hence/IR/Auto/BoundedMigration.lean) applies to entered calls in the EVM world model. The proxy stores its version at slot `2^256 − 1`. The compiler proves both layouts reserve the slot and that changing it cannot change a decoded field, even a computed one.

* Ordinary calls delegate to `FIRST` at version zero and `SECOND` at version one. The implementation executes with the proxy's storage, the original sender and the supplied value. The child result is checked against its DSL. Each outcome preserves the active layout, version and unused slots, including when the parent runs out of gas after the child returns.
* Only `ADMIN` may call `upgrade()` with zero value at version zero. The [migration](../Hence/IR/Auto/MigrationProxy.lean) writes the checked application state and commits version one last, in one frame without external calls. Extra calldata after this selector is ignored. A static call cannot commit. Insufficient gas rolls the frame back, even if all application writes finished before the final version write.
* Every further `upgrade()` fails, including after successful application writes through `SECOND`. The proof uses the new invariants at this point. Neither implementation may use the upgrade selector. The proxy supports typed errors of up to three words plus the selector and rejects incompatible packages.

The [reader and funded profiles](../Hence/IR/Auto/MigrationReader.lean) use the same checked proxy. For example, appending 4096 bytes to a valid `balanceOf(address)` call still sends exactly 36 bytes to the implementation. In a sequence of calls the verifier checks the decoded arguments against the original request and charges for the bounded copy.

### Initializing the proxy from the first contract

Add `--migration-init` to check all three constructors. For static constructor parameters the CLI prints the ABI argument types for each deployment. Append the canonical encoding to each corresponding creation image before submitting it. The two implementations take their own arguments. The proxy runs the first constructor over its own storage and can receive different values.

For example, when both versions have a single `UInt@uint256` parameter, deploying them with 11 and 12 and the proxy with 30 initializes the proxy with 30. The [deployment theorem](../Hence/IR/Auto/StaticDeployment.lean) covers all three argument lists independently, subject to the constructor conditions, gas budgets and fresh addresses. Use a bounded relay with `--migration-proxy` or `--migration-create`. With `--migration-create`, [StaticReaders](../Hence/IR/Auto/StaticReaders.lean) also supports `--migration-reader` when either version has constructor arguments. The reader names the first contract. A replacement may have a different name, provided the selected DSL views agree and the original invariants and address declarations are retained. The guarantee assumes an installed reader and valid proxy state. With both implementations built using `--gas`, add `--funded` to certify a [sufficient budget for each selected reader](../Hence/IR/Auto/StaticReadersGas.lean) before and after the migration. Combining `--funded` with `--keep-behavior` still requires argument-free constructors.

Run `python3 -B scripts/test_static_deployment.py --anvil --funded` to replay two migrations. Moving the field read by `heldNow()` from slot 0 to slot 1 changes the sufficient reader frame budget from 10,129 to 10,130 gas. The test checks both versions on Cancun with a four-byte request and with 4,096 bytes appended. These budgets exclude transaction intrinsic gas.

This example starts from the plain layout. Its constructor must store `units = 1` in slot 1. Deploying empty storage would violate the invariant before the first call.

```sh
hence upgrade "$rate" .work/RatePlain "$rate" .work/RatePacked \
  --migrate-layout --migration-code .work/repack.hex \
  --migration-proxy 0x12f 0x12d 0x12e --migration-init .work/repack.init.hex \
  --keep-behavior --out .work/Repack.lean
```

Use each package's `creation.hex` for its own implementation. Use `repack.init.hex` for the proxy. The certificate binds these three creation images, all three runtime images, the two layouts, the administrator and the implementation addresses. The constructor runs the original initialization plan in proxy storage. A constructor assignment involving `msg.sender` uses the proxy creator, who may differ from the administrator and both implementation creators.

The [deployment theorem](../Hence/IR/Auto/BoundedDeploy.lean) starts with three fresh, distinct addresses outside the precompile range. Given zero value and sufficient gas, it proves that all three launches succeed, that the proxy meets the earlier DSL's initial condition, that unused slots and the version are zero and that the call protocol applies immediately. Access lists can differ between transactions. The command writes files locally. The transaction envelope, fee settlement, address derivation and availability of the chosen addresses are external to this mode.

### Deriving the addresses for three consecutive deployments

Use `--migration-create ADMIN SENDER NONCE` when one sender will deploy both implementations followed by the proxy. The addresses are hexadecimal and the starting nonce is decimal. This example uses a separate administrator.

```sh
hence upgrade "$rate" .work/RatePlain "$rate" .work/RatePacked \
  --migrate-layout --migration-code .work/three.hex \
  --migration-create 0x12f 0x12d 128 --migration-init .work/three.init.hex \
  --keep-behavior --out .work/Three.lean
```

Lean recomputes the three [CREATE addresses](../Hence/EVM/CreateAddress.lean) from the sender and nonces 128, 129 and 130. The certificate binds them to the two implementations and the proxy in that order. The proxy constructor sees the same sender as both implementation constructors. The administrator controls `upgrade()`.

The CLI prints the verified addresses and sends no transactions. The proof assumes the three addresses are vacant, all three transactions carry zero value, access lists are empty and gas is sufficient. The sender is responsible for signatures, fees and the actual nonce sequence. A transaction inserted between deployments changes later addresses and requires a new plan.

Run `python3 -B scripts/test_auto_recode.py --linked --anvil` to check both layouts on a local Cancun node. It tests both directions, a failed final version store, unauthorized and repeated attempts, and the first quote before and after the switch. Independent checks reject a missing constructor store, a changed deployed image, an altered administrator and substitution of the requested initcode. The CREATE test checks the three addresses on a fresh node, preserves a grant to the constructor caller and rejects a substituted nonce.

### Keeping old methods usable through the proxy

[FixedUnits](../examples/auto/FixedUnits.hence) assigns a fixed supply to the creator. [Version two](../examples/auto/FixedUnitsV2.hence) adds a savings target per owner. Every existing balance stays at its original storage key. The new range starts at zero. With no scalar slots to move, the proxy only writes its version, and the same one-shot authorization and rollback rules apply.

```sh
v1=examples/auto/FixedUnits.hence
v2=examples/auto/FixedUnitsV2.hence
hence build "$v1" .work/Units --gas --engine alpha
hence build "$v2" .work/UnitsV2 --gas --layout-from .work/Units --engine alpha
hence upgrade "$v1" .work/Units "$v2" .work/UnitsV2 \
  --migrate-layout --migration-code .work/units.hex --migration-init .work/units.init.hex \
  --migration-create 0x12345 0xabcde 128 --keep-behavior --funded --out .work/Units.lean
```

`--keep-behavior` compares the old methods' DSL plans. Adding `--funded` proves [availability through both proxy paths](../Hence/IR/Auto/MigrationRights.lean) for **every** original method. At an entered proxy frame with valid active storage, the checked proxy and the active implementation installed, take any caller and any ABI-valid request with zero ETH. Whenever the old DSL predicts success on that state and the proxy has sufficient gas, both versions must deliver the specified result for depths up to 1023. The resulting state and event trace satisfy both specifications. At depth 1024, the proxy must revert with empty data and leave the journal unchanged. Insufficient balances are outside the success condition. The ordinary runtime proof checks their error behavior.

For the builds above the certified frame budgets are 7,260 gas for `balanceOf` and 56,221 for `transfer` in both versions. These upper bounds cover any suffix after the complete ABI arguments. The transaction also pays intrinsic gas for every input byte.

For `w = ceil(ABI request bytes / 32)` including the selector and `m = max(w, 4)`, the proxy allowance is `F = 4769 + 46 + 3*w + 3*m + floor(m²/512)`. It reserves 46 gas for the slowest supported lookup. The total quote also covers forwarding under the 63/64 rule and the return path.

The upgrade preserves every logical read, including each owner's balance. Later calls are compared on the **same** logical inputs to the original and active specifications. A new method can still change old fields when its own specification allows it. Review those methods separately. To check specific view clients as well, add the `--migration-reader` options below.

#### Following a proxy across transactions

Apply `Hence.IR.Auto.ProxyRights.histories Hence.AutoUpgrade.verified` to the certificate above. It starts with three vacant CREATE addresses and executes both constructors and the proxy installer at their certified budgets. It covers every finite sequence of frames entered at that proxy, with arbitrary senders, calldata, gas and static flags. An invocation can start a new transaction with fresh access lists and timestamp or continue the current transaction. The model starts at frame entry and excludes unrelated calls between invocations and the caller's ETH transfer.

The [history rules](../Hence/IR/Auto/MigrationHistory.lean) match each receipt to one of three outcomes.

* A failed frame restores its entry journal. This also covers a successful delegate whose proxy then runs out of gas.
* A successful authorized `upgrade()` changes the version once and preserves every logical read.
* A successful ordinary call matches one method in the active DSL, including the delegated ABI arguments, caller, static context, state transition and returned bytes.

The original invariant holds at each boundary, including after added methods such as `setTarget`. The active layout and invariant hold too. After any such prefix, including one ending in failure, `Migration.Series.Next` guarantees success for a sufficiently funded call whenever the original DSL predicts success on the resulting logical state. The caller can use one budget without knowing which implementation is active. Appending this call preserves every earlier receipt. The theorem derives the active code, storage and call depth from CREATE and the prefix.

The CLI's `joint` column takes the larger of the two frame budgets. The `minimum left` column gives a lower bound on gas remaining on success at that budget. For `FixedUnits.transfer` these are 56,221 and 782 gas. At entry gas `G` and proxy cost `F` from the formula above for the ABI request width, the lower bound is `max(0, floor((G − F) / 64) − 20)`. The 63/64 rule reserves gas for the proxy, which then spends 20 gas relaying a successful response. Transaction refunds are excluded.

To prove a property over the whole series, use `Migration.Series.tracked` with a reflexive and transitive relation established for both source models. For a measure that is monotone in both versions, `Migration.Series.ordered` applies directly.

Run `python3 -B scripts/test_auto_rights.py --anvil --controls` to exercise transfers, self-transfers, events, rejection paths and both call depths. The mixed series crosses two transaction boundaries with four failed attempts to upgrade and one activation. The tests append 4096 bytes to calls of a getter introduced in the new version and compare outcomes and remaining gas in both epochs. Another test removes one gas unit from a successful reader call and checks that the proxy fails even though its delegate succeeded. The controls cover a changed transfer with an unchanged ABI, a lower quoted budget and an incomplete certificate.

Run `python3 -B scripts/test_auto_rights.py --anvil --move` for a second case. Both implementations use [Shares](../examples/auto/Shares.hence). The upgrade moves `supply` from slot 0 to slot 4 and clears the original slot. The balance keys stay in place. The test checks the sum of balances after each call and exercises minting up to the maximum word, rejection above it and burns exceeding the caller's balance. The certified budgets for `mint` and `burn` rise by two gas each. The `transfer` budget stays at 54,402.

### Rechecking a reader across an upgrade

`--migration-reader SOURCE PACKAGE` adds one existing certified scalar view router to a `--migration-create` proof. Repeat it for every reader you want to check. In this example [LimitsView](../examples/static/LimitsView.hence) reads `available()` and `remaining(amount)` from [Limits](../examples/static/Limits.hence). The new version changes the return value of `book(amount)`, which neither view calls.

```sh
ref=examples/static/Limits.hence
client=examples/static/LimitsView.hence
mkdir -p .work
sed 's/return held + amount/return amount/' "$ref" >.work/LimitsB.hence
hence build "$ref" .work/LimitsA --engine auto --gas
hence build .work/LimitsB.hence .work/LimitsB --engine auto --gas
hence build "$client" .work/LimitsView --at 0x0200263c30f3ce294566934bf86da4e4bb47b16f --engine alpha \
  --peer "$ref" --peer-package .work/LimitsA
hence upgrade "$ref" .work/LimitsA .work/LimitsB.hence .work/LimitsB \
  --migrate-layout --migration-code .work/relay.hex --migration-init .work/relay.init.hex \
  --migration-create 0x12345 0xabcde 128 --migration-reader "$client" .work/LimitsView \
  --funded --out .work/Readers.lean
```

The reader must target the proxy address derived from the sender and nonce 130. Its original package describes a direct call to the first implementation. That proof alone does not apply to a proxy. The [joint certificate](../Hence/IR/Auto/MigrationReader.lean) binds the supplied reader's source, creation and runtime bytes. It checks the actual `STATICCALL` through the proxy's `DELEGATECALL` before and after the migration. For either active layout, every successful answer must satisfy both the active method and the original method for that state, sender and arguments.

The check requires identical DSL plans for the selected views and retention of original invariants and address declarations. For example, replacing `10000 - held` with `10001 - held` in `available()` fails even with the same ABI. A reader of `remaining(amount)` alone can still pass. Even an algebraically equivalent rewrite of a selected view can fail this check.

Only the supplied readers are covered. Each must use `certified` scalar views. In the example above the theorem assumes the reader, proxy and active implementation runtimes are installed, the proxy state is valid for the active version and transaction-original storage contains 256-bit words. Deploying the reader remains a separate step.

#### Proving that the reader returns a value

Build both implementations with `--gas` and add `--funded` to the upgrade command as shown above. The [availability certificate](../Hence/IR/Auto/MigrationReaderGas.lean) binds a sufficient gas budget for each reader method in both versions. The budget starts at the reader frame. It includes cold access, dispatch, forwarding under the 63/64 rule at both calls and enough retained gas for both returns. A transaction also pays intrinsic gas.

For a valid zero-value request with at least the printed frame gas, the outcome depends on the entered reader depth in the execution model.

| Reader depth | Proved outcome |
| --- | --- |
| Up to 1022 | Whenever the original DSL method returns a value on the active state, the reader returns that exact ABI word. The peer sees the reader as sender. |
| 1023 | The proxy cannot enter the implementation. The reader reverts with empty data. |
| 1024 | The reader cannot enter the proxy. It reverts with empty data. |

For example, with `held = 41`, `remaining(13)` must return 9946 when both calls can enter. The DSL rejects `remaining(10001)`, so the success guarantee does not apply. Omitting `--funded` still checks every successful reply and allows unmetered packages.

Run `python3 -B scripts/test_auto_reader.py --anvil --controls` to move a live balance between slots, call two readers at their certified frame budgets on Cancun, and test depths 1022 through 1024 using Lean’s EVM. The controls reject changes to the target, reader, peer, ABI and proof obligations.

#### Checking mixed calls to the proxy and its readers

When the replacement preserves **all** original methods, combine `--funded` with `--keep-behavior`. Reuse the first implementation and its reader from the previous example. For a minimal run, build a second instance of the original contract. The version that changes `book` would fail this stronger check.

```sh
hence build "$ref" .work/LimitsC --engine auto --gas
hence upgrade "$ref" .work/LimitsA "$ref" .work/LimitsC \
  --migrate-layout --migration-code .work/system.hex --migration-init .work/system.init.hex \
  --migration-create 0x12345 0xabcde 128 --migration-reader "$client" .work/LimitsView \
  --funded --keep-behavior --out .work/System.lean
```

The [system certificate](../Hence/IR/Auto/MigrationClients.lean) now proves installation of each supplied reader. The two implementations and proxy use nonces 128 through 130. The reader uses nonce 131 at `0xf683d6e2fa133e6ecbca5d5d42f65db937d2493b`. Additional readers use consecutive nonces in command-line order. Each creation uses its package's `creation.hex`, zero value, an empty access list and the printed deployment gas. The sender must submit these transactions in order to vacant addresses without intervening changes. Hence does not sign or send them.

Apply `Hence.IR.Auto.ProxyClients.histories Hence.AutoUpgrade.verified` to cover any finite sequence of direct calls to the proxy and the listed readers, in any order. A call can continue the transaction or start a new one. Even with malformed calldata or insufficient gas, a reader preserves the entire ledger and restores the frame depth. Every nested frame it enters is static. A read can still warm accounts and slots. Each successful answer satisfies both the original and active specifications.

For the next eligible call to any listed reader or any original proxy method, the `joint` frame budget covers both versions. If the original DSL predicts success on the resulting logical state, the call must deliver the specified result. This holds even after failures and repeated attempts to upgrade. The guarantee starts at frame entry and excludes unrelated calls between invocations, transaction fees and ETH transfers by the caller.

Run `python3 -B scripts/test_auto_reader.py --history --anvil --controls` to move `held` from slot 0 to slot 4 while retaining `book`, deploy two readers at the quoted gas limits and reject incorrect reader placements. The mixed trace also checks that failed reads leave the next write and read usable.

## Fixed upgrades with balances

In a contract with a single `UInt[address]` table or with an additional `UInt[address, address]` allowance table, you can leave zero cells for new fields in advance. After the last line of `state` before the invariants, add `reserve 2`. In the second version, keep the names, types, and order of all previous fields. Add to the end of `state fee : UInt` and reduce the reserve to `reserve 1`. When the reserve is exhausted, the line can be removed. The [Test Points and Grants](test_fixed_pair_reserve.py) assembles both versions by adding `fee` reading and writing techniques.

In the vault first go scalars, then reserve, then balance. Permissions use separate keys. [Checking the markings](../Hence/IR/Auto/Batch/AddressExtension.lean) requires that each new scalar occupy one backup cell and have a type `UInt`. Lean checks the physical zero of each backup cell in all imaginable states and the immutability of the balance shift. At the time of replacement, `fee` is zero. `fee` can take on other meanings later. Without a pre-announced reserve, you cannot add a scalar to such markup.

`upgrade --engine fixed --keep-behavior` rechecks both packages and the original ABI. For any value of a new field, the projection on the former fields retains the former tables as a whole. With the same input, context and responses from external contracts, the results of old methods, events and failures are checked. With one table, [Timed.AddressMigration](../Hence/IR/Auto/Batch/AddressMigration.lean) gives a continuation from the permissible state of the first version. For two tables, [PairHistory.Upgrade](../Hence/IR/Auto/Batch/PairUpgradeHistory.lean) links the creation, two finite sequences of supported calls, and code swapping between transactions. The second version works with the previous storage without calling the constructor. By default, the code swap mechanism and administrator authority remain outside the scope of this verification.

For two tables, the `--pair-scope requests.json` key adds a check for the physical separation of permission keys. Both decoders handle the entire list. This allows you to take into account, among other things, the keys of methods that appeared in the second version. Histories can refer to any pair from the verified set. Without this key, separation remains the premise of the theorem. Preservation of the mathematical table during migration is proved for all pairs.

### Testing Fixed proxy

For two implementations with both tables, no external calls, and up to one word responses, you can check the version switch to a proxy that transmits normal calls via `DELEGATECALL`. The command below uses one DSL token and two bytecode variants. Replace the Administrator’s address and two implementations with your address. All three should be different and outside the range from 0 to 10.

```sh
token=examples/fixed/Token.lean
hence build "$token" .work/FirstToken --engine fixed --trust native
hence build "$token" .work/SecondToken --engine fixed --trust native \
  --zero-transfer-percent 20 --expected-calls 100
hence upgrade "$token" .work/FirstToken "$token" .work/SecondToken \
  --engine fixed --trust native --keep-behavior \
  --proxy-config 0x0000000000000000000000000000000000000066 \
    0x0000000000000000000000000000000000000068 0x0000000000000000000000000000000000000067 \
  --proxy-init .work/Template.hex --out .work/Template.lean
```

The `--proxy-config ADMIN FIRST SECOND` tests the [proxy](../Hence/IR/Auto/Batch/PairProxyTemplate.lean) for the original constructor without fixed arguments and logs. To bytes from `.work/Template.hex` during deployment, you need to add ABI-coded arguments of the first constructor. It is assumed that two implementation addresses have already installed a verified bytecode.

Instead of `--proxy-config`, you can transfer `--proxy HISTORY.json`. [Format of entry](fixed_proxy.py) includes bytecode, creation parameters, and expected call outcomes. In this mode, the `--proxy-init` displays a full creation input with arguments. Lean executes a log, checks results and splits keys, requires a successful call to both implementations and a saved version change by the administrator. The `creation.nonce` field further includes checking three consecutive `CREATE`s from an empty network. [Test with Anvil](test_fixed_proxy.py) can be run by the `python3 -B scripts/test_fixed_proxy.py --packages .work/FirstToken .work/SecondToken --anvil` command.

Both modes include [theorem](../Hence/IR/Auto/Batch/PairProxyTotal.lean) after successfully creating a proxy with installed implementations. It covers direct proxy calls in individual ETH zero transactions without fees. The permission keys from both ABI must be shared and not overlap with the service slot version of `2^256 − 1`. The `upgrade()` (`0xd55ec697`) selector is reserved in both versions. At this start of calldata, successful recording of a version requires an administrator, permission to write, and sufficient gas. The second update saves the second version. For conventional methods, the execution of proxies and DSL active implementation transitions are checked. Possible reverts and lack of gas.

## Choosing a profile

The [CLI](hence.py) uses [Lean discovery](../Hence/Automation/Discovery.lean) for single-file specifications. Specialized parsers take priority. Use `hence explain SOURCE` to check the proposed selection. For [Token.hence](../examples/fixed/Token.hence) the default is the source account book. Explicit `--engine auto` selects the indexed implementation. These two layouts have [different proof assumptions](../docs/status.md#coverage).

For [multi-file protocols](#multi-file-protocols), select `market`, `market-factory`, `market-slices`, `three-pool` or `three-pool-linked` explicitly. For JSON, choose `project` for a Fixed manifest or `bundle` for a CREATE plan.

| Profile | Example | Scope |
| --- | --- | --- |
| checked | [Square](../examples/checked/Square.hence) | One Arithmetic Expression with Clear Tests of Intermediate Results |
| solver | [Root](../examples/checked/solvers/Root.hence) | Limited iteration of `iterate(v, 64, (v + n / v) / 2)` with each calculation validated |
| prepared | [Reserve](../examples/checked/prepared/Reserve.hence) | Calculation of coefficients and initial value through `let` before limited iteration |
| pipeline | [Quote](../examples/checked/pipeline/Quote.hence) | Several related arithmetic cycles between and after them |
| update | [Clock](../examples/checked/update/Clock.hence) | One method with testable arithmetic, state reading, and possible writing. To fix slots, point [layout](../examples/checked/update/Clock.layout.json) through `--layout` during the build and inspection |
| static | [LimitsView](../examples/static/LimitsView.hence) | One or more external read requests to one address via `STATICCALL` |
| library | [PoolMath](../examples/libraries/PoolMath.hence) | Explicit profile for pure two-input formulas, with a certified runtime and inline fragments |
| placement | [PoolMath](../examples/libraries/README.md#two-clients-of-the-same-formula) | Explicit profile for two clients of a single pricing formula, with optional library byte pinning |
| inventory | [Inventory](../examples/inventory/Inventory.hence) | Named balances, transfers and retention of amounts |
| ledger | [Credits](../examples/ledgers/Credits.hence), [Restricted](../examples/ledgers/Restricted.hence) | Balances, permissions, initial distribution, [argumentation](../examples/ledgers/README.md#restrictions-on-operations) and [event-balance](../examples/ledgers/README.md#what-can-be-restored-by-events) |
| auto | [Reserve](../examples/auto/Reserve.hence), [Claim](../examples/auto/Claim.hence) | Scalar state, entities, [indexed relations](#indexed-auto-bytecode), constraints, typed errors and events. See [automation](../examples/auto/README.md#whats-being-tested). |
| fixed | [Collection](../examples/fixed/Collection.lean) | Trusted Lean sources with local state and external calls. `cei` is an alias. |
| accounts | [Shares](../examples/fixed/Shares.lean) | Lean balance tables with supply conservation. Select this profile explicitly. |
| project | [Pool](../examples/fixed/Pool.json) | A Fixed client and local providers with [joint settlement checks](fixed_project_inputs.md). |
| pool | [FullStable](../examples/pools/projects/FullStable.hence) | A [single-file pool deployment](#single-file-pool-projects) with linked tokens. |
| bundle | [Deployment plan](../Hence/Proof/Bundle/README.md) | Bytecode files and call links listed in JSON |

In the `solver` profile, the first argument serves as an initial approximation. The limit from 1 to 255 steps is set in the source. The fourth argument, `iterate`, sets the permissible absolute change per step. By default, it's 1. In [Band](../examples/checked/solvers/Band.hence) the tolerance is equal to 513, in [Exact](../examples/checked/solvers/Exact.hence) is equal to zero. The `explain` command shows both parameters. If the difference between neighboring values fits into the tolerance, the method returns the new value ahead of time. When the limit is exhausted, the last calculated value is returned. The certificate verifies the implementation of this rule, including the cost of the path actually covered. For statements about the accuracy of the approximation, separate proof is needed.

Use `--engine bundle` for a [deployment plan](../Hence/Proof/Bundle/README.md). Verification requires the original manifest and all referenced files. The certificate checks deployments, gas and any declared call sites.

By default Lean also checks all reachable instructions and call destinations in the linked images, including calls omitted from `links`. The checker follows stack values across branches, loops, self-calls and returns. The `executes` theorem supplies a result for every invocation in any finite sequence starting at plan addresses. Reverts and exceptional halts count as results. Business logic requires separate proofs.

For large control-flow graphs, pass `--trust native` to **both** build and verify to evaluate the runtime coverage predicate natively. The verifier checks the additional axiom and proof digest in `trust.json`. Omitting this option keeps kernel evaluation and the strict package format. If targets cannot be resolved, `"closed": false` requests only deployment and link checks. In that mode the CLI reports the remaining execution assumption and refuses `--trust native`.

```sh
hence explain input.json --engine bundle
hence build input.json .work/Release --engine bundle
hence verify input.json .work/Release --engine bundle
```

`python3 scripts/test_hence.py` is available to check the interface itself. You can limit the launch to one profile, like `python3 scripts/test_hence.py --engine checked`.

To quickly check your profile selection without package generation, use `python3 scripts/test_hence.py --explain-only`.


## External reads

In the `static` profile, the client sends requests via `STATICCALL` to `--at`. Method names and types of arguments specify both the client’s input ABI and the request for an external contract. [Examples](../examples/static/README.md) shows three different reasons for inferring a word.

| Recording in the declaration of method | Guarantee |
| --- | --- |
| `via Limits` | The format of the request and the response processing are checked, and when successful, the first full word is taken. |
| `via Limits assume result = ...` | Inference about meaning is conditional. Application requires that successful answers satisfy the formula. |
| `via Limits certified` | The statement of the result is based on the confirmed source and bytecode of the external contract. |

For a certified [scalar](../examples/static/Limits.hence), the source `--peer` and the corresponding `--peer-package` package are required. [Client](../examples/static/LimitsView.hence) only delivers two reads. `book`'s writing method is not included in its ABI.

```sh
at=0x5fbdb2315678afecb367f032d93f642f64180aa3
peer=examples/static/Limits.hence
client=examples/static/LimitsView.hence
hence build "$peer" .work/Limits --engine auto
hence build "$client" .work/LimitsView --engine static \
  --at "$at" --peer "$peer" --peer-package .work/Limits
hence verify "$client" .work/LimitsView --engine static \
  --at "$at" --peer "$peer" --peer-package .work/Limits
cat .work/LimitsView/assumptions.json
```

The client's delivery theorem requires state uniqueness for the parsed peer and calldata suffix transparency for its exact runtime. This covers the peer's entire ABI, including methods outside the client's view list.

For an `auto` external contract assembled with `--trust`, repeat the same flag and value on both client teams. The verifier will check the dependences of the composite theorem with `trust.json`. [formulae](../examples/static/README.md#use-an-approved-peer-build) profiles `checked` and [library](../examples/static/README.md#several-views-of-the-same-certified-library) have their own rules. There is only a strict check, and the package can be restored according to the approved `--peer`.

The `assumptions.json` file from the `LimitsView` client lists the conditions that **on every call** needs. In particular, the target address must have a confirmed runtime, and its state must correspond to the verified layout and invariants. The client does not verify the hash code on the network. The failure of an external contract, the depth limit and the lack of gas can prevent a successful response.

## Inline and linked prices

Use the same source in both steps. The library exports every formula. Each host exports only the selected method.

```sh
src=examples/libraries/PoolMath.hence
hence build "$src" .work/Math --engine library
hence verify "$src" .work/Math --engine library
for action in build verify
do
  hence "$action" "$src" .work/Ratio --engine placement --method ratio \
    --peer-package .work/Math --sender 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
done
```

`--sender` and `--nonce` (default 0) certify a sequence of three CREATEs. For a library that is already deployed use `--at ADDRESS` instead. In that mode the proof assumes the target contains exactly `library-runtime.hex`. The CLI makes no network request. Omit `--peer-package` in both commands to derive the default library directly from the source.

Both hosts return the same word or revert with empty data for admitted calls with sufficient gas and depth. Persistent state stays unchanged. The linked call has a child trace and can warm the library address. See [the placement example](../examples/libraries/README.md#two-clients-of-the-same-formula) for gas, assumptions and negative tests. These profiles always use strict kernel replay. Their frame and deployment costs are part of the certificate and require no optional flags.

### Prove a formula property

`prove SOURCE --property RULE METHOD` checks the parsed source over every pair of `uint256` inputs, including zero. Use `floor-quotient` to require an empty revert on a zero denominator and the unique floor quotient otherwise. Use `between-inputs` to require success with a result between the two inputs, inclusive. Both rules require every returned value to fit the ABI word.

```sh
src=examples/libraries/PoolMath.hence
hence prove "$src" --property floor-quotient ratio --out .work/RatioRule.lean --engine alpha
hence prove "$src" --property floor-quotient ratio --out .work/RatioRule.lean --engine alpha \
  --check --package .work/Ratio --peer-package .work/Math \
  --sender 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
```

The first command saves a source proof independent of the EVM. The second compares that file with the regenerated proof, verifies the entire placement, and applies the same law to both hosts under the conditions above. Repeat the placement's dependency and deployment options, including `--nonce` when applicable. Supplying `--package` also works without saving a file. See [one proof for both clients](../examples/libraries/README.md#one-proof-for-both-clients) for the exact conditions and limitations.

## Selecting bytecode under load

With methods 1–64, the `fixed` profile can be [pick up dispatcher](../examples/fixed/README.md#dispatch-gas-costs) based on call prediction. With `--expected-calls 100`, the compiler takes into account the cost of deployment and 100 calls, which are equally likely by default. Indicate the frequency of each expected method. In this example, the probability of `sellX` is 60%, `sellY` is 30%, `supply` is 10%.

```sh
hence build examples/fixed/Product.lean .work/Weighted --engine fixed --expected-calls 100   --call-weight sellX=6 --call-weight sellY=3 --call-weight supply=1
hence verify examples/fixed/Product.lean .work/Weighted --engine fixed
```

Without `--expected-calls`, the number of calls equals the sum of the weights. By specifying weights, the missing methods are weighted 0 and remain available in ABI. Frequent selectors are checked first inside each table basket and in a linear list. Only a linear list is used for 1-3 methods. A rare method can go up in price. `certify` takes the same parameters. `verify` restores the order of checks from the final bytecode and checks it without predicting.

With `--mixed-jumps`, a line manager can use `PUSH1` and `PUSH2` in a single table. The compiler recalculates the addresses before stabilization and compares the deployment price with the previous markup. The cost of comparing the selector is the same for both widths. For 4–22 methods, specify `--expected-calls` or `--call-weight` to consider the linear variant. For 23–64 methods, only index tables are available. The flag is suitable for the `build` and `certify` with no shared arithmetic. Normal `verify` and `renew` do not need it. For accurate rebuild through `verify_pair_bundle.py`, repeat the build parameters.

`--compact-pairs` adds to the search the option with a common output for reading balances and allowances. For the project, the `compactPairs` parameter is available in `optimization.providers`. In the [two-series Token](../bench/results/token_compilers/pairs/README.md), the size was reduced by five bytes, the deployment became cheaper on the 1 080 gas, and the 47 calls in total increased in price for the 20 gas. For selection by actual frequencies and verification of project receipts, see [history](../examples/fixed/README.md#profile-selection-and-receipt-verification).

`build` and `certify` commands for `--engine fixed` receive `--optimize`. For the project, the same search is enabled via `"optimization": "auto-latest"`. By default, the compiler minimizes the deployment cost. You can add call prediction via `--expected-calls`, `--call-weight` or `--call-history`. Direct input is available for local permission tables if the verification profile allows. At `--gas`, entry protection is maintained. Manual layout selection flags with `--optimize` are incompatible. With a call history, the compiler also compares options to write unlimited allowance and skip recording. The `verify` command restores selected instructions from bytecode without the optimization prompts.

For `--engine project`, the `"optimization": "auto-cost"` profile selects the minimum `deployment + call count × average routing cost` score among the dispatchers considered. `auto-latest` has the maximum routing price as a priority for the client. Rare calls to the `auto-cost` can go up in price. Both profiles check the selected code according to the same rules.

Example of a file in the `examples/fixed` directory predicting 10 000 calls to the pool and 6 000 to each token

```json
{
  "client": "SharePool.lean",
  "providers": "Token.lean",
  "rules": "SharePool.rules",
  "optimization": "auto-cost",
  "expectedCalls": {"client": 10000, "providers": 6000},
  "history": {"file": "../../bench/results/project_pool/history.jsonl", "clientRole": "pool"}
}
```

The `expectedCalls` field can be omitted or given a number for only one role. The budget is set for a single deployment and keeps the frequency of the methods from history. By default, the number of references to the general image is divided by the number of copies and rounded to the nearest whole with halves up. In this example, without `expectedCalls`, there would be 57 pool calls and 37 calls of each token. Without a history forecast, equal weights and zero calls are used for roles without an explicit budget.

If the contract calls other contracts at the same time and stores the `UInt[address,address]` table, the optimizer also looks for common address and debit checks, shortens the calculation of keys, and combines the completion of operations with the same event format. Entry protection is maintained even in the absence of external calls in the forecast.

```sh
hence build examples/fixed/Token.lean .work/OptimizedToken --engine fixed --optimize --call-history examples/fixed/Token.scope.json --skip-unlimited --gas --trust native
hence verify examples/fixed/Token.lean .work/OptimizedToken --engine fixed --gas --trust native
```

`--skip-unlimited` and `build` and `certify` include an additional branch for translations with indexed event and unlimited allowance over DSL. At `2^256 - 1` allowance, it skips the slot permission entry. Balance checks and the event are saved. For a project with explicit settings, specify `optimization.providers.skipUnlimited` for tokens and `optimization.client.skipUnlimited` for a client with a `UInt[address, address]` table. Options are independent. Deploying and debiting the final allowance can go up in price, so both options are turned off by default.

With `--optimize --call-history` and in the `auto-latest` project with history, the compiler estimates the frequency of unlimited allowances in order of query. For each pair of the owner and recipient of the permit, the deployment address is taken into account. The method is determined by the output transition DSL. In the forecast, the initial permission is considered final, and the correctly encoded permit is considered successful. The reverts and the initial state can change the actual gas cost. These assumptions only affect the choice of code. When checking, both branches must match DSL for any allowances. The `--skip-unlimited` flag forcibly chooses a branched variant.

The `--call-weight` weights set the frequency of the methods. The proportion of unlimited permits and waivers from these weights cannot be determined. When selecting a common debiting unit, the compiler evaluates the additional gas for a successful final allowance translation. For zero transfers from `--skip-unlimited`, the savings estimate includes only reading the allowance, since at MAX the entry has already been skipped. With `verify`, the engine restores both branches bytes and checks them against the same transition. For accurate rebuild through the `verify_pair_bundle.py`, repeat the flag.

`--share-payments` allows you to combine `CALL` code and response checks for payments with different calldata lengths. Selector, arguments and return address remain for each call. When selecting a markup, the compiler takes into account additional transitions and the forecast of the number of calls. To build the project, specify `optimization.client.sharePayments` as in [MarketShared](../examples/fixed/MarketShared.json). When checking the finished bytecode, the engine itself restores the routes. Example for Fixed without shared arithmetic

```bash
hence build examples/fixed/SharePool.lean .work/pool-shared --engine fixed --trust native --expected-calls 50 --mixed-jumps --share-payments
hence verify examples/fixed/SharePool.lean .work/pool-shared --engine fixed --trust native
```

`--zero-transfer-percent 20` can be added to transfer between indexed event balances. This is a forecast of the proportion of zero sums among transfers, from 0 to 100. By default, the fraction is zero. The compiler compares the normal code to a zero-sum variant that immediately records the event and returns the ABI response. Changing the allowance through `approve` remains a complete record, even if the new allowance is zero. For evaluation, it is considered that when a transfer is made for the first time per transaction, one balance key and, for a delegated transfer, one permission key is affected. In package calls, the keys may already be warmed up. Lean verifies selected bytes for any amount, including non-zero, without assumptions about frequencies.

```sh
hence build examples/fixed/Token.lean .work/Token --engine fixed --trust native --expected-calls 100 --zero-transfer-percent 20 --gas
hence verify examples/fixed/Token.lean .work/Token --engine fixed --trust native --gas
```

A local Fixed contract with `UInt[address]` and `UInt[address,address]` tables can remove the lock check at the input. To do this, specify `--direct-entry` at `build` or `certify --pair-scope`. Lean will check for no external calls and prove that once created and every call in a valid history, the lock is free. The regular `verify` recognizes this mode by bytecode. For a full re-check through `verify_pair_bundle.py`, specify the same flags as for certification. By default, the input checks the lock.

A direct-in package can be transferred to `link-roles --peer` as a provider with balance sheets and permissions. The command checks the package and proves from the executable code of the vendor that the provider does not call other contracts. The `PairHistory.FromActivation` Certificate begins with a client deployment. At this point, the temporary vault is cleared. For each subsequent input, the engine displays the freedom to block, taking into account successful calls, reverts and the start of a new transaction. The arbitrary initial state of the temporary repository is not covered by this proof. For the client, `--token`, `--gas`, and `upgrade` keep the standard input.

```sh
hence certify examples/fixed/Token.lean .work/LocalToken --engine fixed --trust native --direct-entry --pair-scope examples/fixed/Token.scope.json
hence verify examples/fixed/Token.lean .work/LocalToken/package --engine fixed --trust native
python3 scripts/verify_pair_bundle.py examples/fixed/Token.lean .work/LocalToken --trust native --direct-entry --pair-scope examples/fixed/Token.scope.json
```

For scalar Auto contracts you can supply a [transaction history](../examples/auto/Redemption.workload.json). This optional benchmark uses the checkout CLI and the pinned Anvil executable in `.work/bench`. From the checkout root, run `export PATH="$PWD/bin:$PATH"` and `python3 bench/toolchain.py` before the commands below. Ordinary builds do not need Anvil.

```sh
hence build examples/auto/Redemption.hence .work/Tuned \
  --engine auto --workload examples/auto/Redemption.workload.json
hence verify examples/auto/Redemption.hence .work/Tuned \
  --engine auto --workload examples/auto/Redemption.workload.json
```

The compiler measures the standard image and alternatives on the local Anvil Cancun. Each alternative starts with the same picture. The result, response data, events, contract balance and stored fields after each transaction are compared. The difference stops the build. The selected image passes the full normal `auto` Lean check, including the creation and processing of incorrect queries. The build publishes the package only after this check. If the proof is not received, the command ends in error.

The neighboring `.work/Tuned.gas.json` report contains each candidate’s prices, order of calls, inputs, observed results, file hashes, and version Anvil. `verify --workload` re-searches, cross-checks the report to byte, checks the match of the package with the winner, and repeats the formal check. After changing the recruitment of candidates, the report must be measured again. For independent verification of a single package, `verify` without `--workload` is sufficient. In this case, the optimizer and Anvil do not start, the cost check is omitted.

At different lengths of arguments, the optimizer can reset the selector with a lack of data and with a non-zero `msg.value`. Lean checks that all methods prohibit ETH and none accepts zero selector. With frequent failures with ETH, it is more profitable to have a separate early check. Both schemes are involved in the search.

On this [loading](../examples/auto/Redemption.workload.json) of the 21 variant, the `fused-early-hot-tail` won. The deployment cost 119 940 gas instead of 142 746. The `valid` call fell from 26 343 to 26 326, and the `limit` and `short` failures went up in price for the 17 and 99 gas. The weighted amount dropped from 10 783 262 to 10 668 934. One sequence of six calls is measured. The weight of the 300 to the `valid` multiplies the price in the report, keeping a one-time change in condition. [Comparison with other compilers](../bench/auto.md#choice-of-transaction-history) uses a separate history of 24 transactions.

There are two options for the [fielding](../examples/auto/packing.md) with clear boundaries. The `build --pack` requires the right pair. `build --auto-pack` compares individual slots and acceptable packaging options on Anvil. Without a load file, it uses standard samples with zeros and ones. To reproduce the search, repeat `--auto-pack` at `verify`. Together, these two flags do not apply. When you renew a contract, save your placement via `--layout-from` and check it with the `upgrade` team.

### Load format

```json
{
  "version": 1,
  "creator": 3,
  "constructor": [{"account": 1}, 314, {"account": 2}],
  "deployWeight": 1,
  "calls": [
    {"name": "denied", "method": "redirect", "sender": 3, "args": [{"account": 4}], "expect": "revert"},
    {"name": "ok", "method": "redirect", "sender": 1, "args": [{"account": 4}], "expect": "success"},
    {"name": "read", "method": "treasury", "weight": 1000},
    {"name": "short", "input": "0x01", "expect": "revert", "output": "0x"}
  ]
}
```

An example is suitable for the [Treasury.hence](../examples/auto/Treasury.hence). The `creator`, `sender` and `account` indexes select one of ten booth addresses from 0 to 9. By default, sender 0. The `constructor` list provides the deployment arguments. The proof of the parameterized constructor still covers arbitrary values of its ABI. To call, specify `method` by name or full signature and the `args` list. Numbers are received in the decimal record and string `0x…`, addresses in the form of 20 bytes or links to the account, logical values through `true` and `false`. It is possible to transfer literal bytes of a request to `input`, including incomplete or unknown selectors. `value` is specified in wei to 10¹⁸. Optional `expect` and `output` require a specific outcome and precise bytes of response. Specify up to 128 transactions in a file of up to 1 MiB.

Each transaction is executed once in order, including zero-weight records. The total is `deployWeight × gas(deploy) + Σ weight[i] × gas(tx[i])`. Integer weights from 0 to 10⁹ are equal to one by default. For different states before repeated calls, they were listed explicitly. The weight to read or refuse multiplies the price on the measured state. The booth uses normal transactions with a limit of 12 million gas, without an access list. The price includes the base transaction cost, data, execution and actual gas returns.

The `auto` checks available compact dispatchers and a chain for smaller interfaces. For an indexed selection, it tries tables matched by selector frequency, header size, and miss price. In compact versions, `hot` means priority of frequent selectors. The `early` variants allow you to endure compatible bounces before a cold read, even if the successful path becomes more expensive. From various executable images, a minimum weighted price is selected. With equality, a smaller runtime wins, then the first option in brute order. These are measurements on a specific history and a limited set of candidates. Global optimality and prices for other histories do not follow from the proof. `--workload` and `--auto-pack` modes are incompatible with `--router`, `--layout-from` and `--smt` hints. The `--trust` Trust Mode is set independently.

With `--workload` on the best measured layout and dispatcher, the compiler further tries `preflight`. This requires at least one failure with an empty answer, a sufficient length of arguments, a non-zero weight, and a zero `value`. If the argument exceeds the constant limit in condition `n ≤ C − balance`, the compiler can check `n ≤ C` before reading the storage. The initial condition remains. For a strict inequality with a positive `C`, the limit is `C − 1`. In the same block, you can transfer the test of the divisibility of the argument to a positive constant before reading. Transfer is limited to initial blank-fail checks, to typed errors and write attempts. Additional code can increase the cost of deployment and successful call. The decision depends on the total weighted price, and the proof of choice covers entries beyond history.

If a deployment has a positive weight, the compiler looks for the same storage-write blocks from different methods. The `-tail` variant leaves one instance of the block. The rest of the paths enter it via `PUSH1` and `JUMP`. For the transition and `JUMPDEST` they pay another 12 gas, for the passage without crossing the same mark another 1 gas. If a non-zero value is checked before the transition and the failure has a separate encoder of the typed error, the compiler tries to go to the record immediately on a positive result. At zero, it continues to execute in the error block. This removes the `ISZERO` and the second junction. Search is limited to compact dispatchers from runtime to 256 bytes. He tries one group with the most byte savings from the current winner. The original version continues to participate in the comparison. Lean checks the common block with the actual stack and conditions of each incoming path.

At `--workload`, the `grouped` variant checks the minimum calldata length once for a group of methods. The priority of frequent calls is within the group. For non-zero selectors, when moving to a group with longer arguments, the compiler also tries to reset the selector when the input length is insufficient. This saves two bytes and eight gases at the threshold passed. If there is a zero selector, this option is excluded. On each path, the entire four-byte selector is checked. For a non-zero-last-byte-selector argument-free method, this is already enough, since EVM complements short queries with zeros. If the last byte is zero, the compiler separately checks the length of the four bytes. This includes the `0x00000000` selector. Tests of the higher bits `address` and `bool` remain in the body of the method.

The selection of candidates depends on the size of the code and the number of methods. `grouped` requires 1 to 8 methods and up to 7 static arguments. Transition addresses should be placed in bytes, and the upper limit of the dispatch price should be no more than 235 gas. When searching for inappropriate options are skipped. To check one such controller, use `build --engine auto --router grouped` without `--workload`. The `python3 scripts/test_auto_grouped.py --linked` command checks for different arsities, incorrect length, zero selectors, deviation of the changed bytecode, and selection of an indexed table with 24 methods.

[Imports from a comparative stand](../bench/auto.md#choice-of-transaction-history) allows you to repeat the search on ready-made transactions. To test the mechanism itself, run `python3 scripts/test_auto_workload.py --linked`.

## Verification of examples before release

[Building scenario](engine_suite.py) specifies the source list, package names, testable theorems, and pairs for migration. The `python3 scripts/engine_suite.py` command collects each package in a separate time directory and repeats the Lean kernel check. If `.work` already has a package of the same name, its files should match with the new build. [Export](release.py) checks the verification log against the hashes of these files and checks the source in the package. For example, changing the limit to `Restricted.hence` when ABI is unchanged excludes the old `LedgerRestricted` from the new build before the package is recreated.

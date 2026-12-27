# Evidence for the legacy profiles

This is the beta plan as it stood before the [Core engine](Core.md), kept for its measurements, baselines and reproduction commands. The current plan is [BETA.md](../BETA.md). The text below is unchanged except for link paths. Its results apply to the revisions it names and to the Auto, Fixed, Market and ThreePool profiles only.

Two commands changed later. The `stable` suite is now `stable-baseline`, `stable-view`, `stable-fees` and `stable-curve`. Parts of `cancun` moved to `cancun-market` and `cancun-programs`, and the third holdout pair to `holdouts-third`.

## Beta plan before Core

**Proposed acceptance test.** Give an engineer the installed CLI and a new DeFi specification. They can change the economics, build the contract, prove a property of the model and independently verify the exact deployment. They need no compiler patch, contract-specific generator, hand-written Lean proof of the implementation or knowledge of internal profiles.

This plan applies the [release requirements](../TASK.md) and the [release theorem](../ARCHITECTURE.md#proofs) to a documented subset of Cancun. The beta is for developers evaluating Hence. It carries no claim of an independent production audit or equivalence to historical deployments.

**Build status.** [Alpha.3](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/alpha.md) freezes the current compiler and verifier for evaluation. The [engineering notes](../ALPHA.3.md) map the changes to tests and known limits. Beta requires all current checks to pass on the same candidate.

The eight suites configured at clean revision `c3d15769` passed together. The [reconciled summary](../bench/results/beta_c3d15769.json) records the npm archive SHA-256 and all eight report digests. This baseline used the first two pairs of independent specifications and previously recorded gas measurements. The current checks also require the third pair, fresh gas execution, a separate linked certificate suite and replay of edits to both historical models. Later source and verifier changes require another complete run.

## First milestone — change the economics of a pool

At `eabb38cf`, the [Stable preflight](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/PoolSource.lean) compares the parsed model to a fixed declaration. The [image generator](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/pool_project.py) receives the links for Stable. The original [FullStable.hence](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/pools/projects/FullStable.hence) passed preflight. Only one of six independent edits passed. This measures source acceptance only.

| Edit to the original | Preflight at `eabb38cf` | Required observation after a fresh beta build |
|---|---|---|
| Rename `scale` to `unitScale` | Accepted | Same ABI and behavior |
| Rename entity `Coin` to `Asset` everywhere | Schema rejected | Same ABI and behavior |
| Add `external view providerAddress() = provider` | Model mismatch | Exactly one new getter with the correct value |
| Change the fee denominator from 2500 to 2000 | Model mismatch | A trade with a different net payout |
| Change the admin divisor from 2 to 3 | Model mismatch | A trade with a different admin accrual |
| Change curve coefficients from 5999 and 6000 to 2999 and 3000 | Model mismatch | A different payout for an imbalanced pool |

Reproduce the first economic change from a built checkout at the baseline revision. The first line of output is `ok`. The second reports a mismatch in all six swaps.

```sh
source_file=examples/pools/projects/FullStable.hence
variant=$(mktemp)
sed 's/fee \* 2500/fee * 2000/' "$source_file" > "$variant"
lake env lean --run scripts/PoolSource.lean Stable 257 30 40 50 "$source_file" "$variant"
rm "$variant"
```

Use the fee edit as a regression case. Keep rejecting the old package when paired with the edited source. Derive the fee expression from the new source, compile it, prove `fee * k <= dy < (fee + 1) * k` for a positive denominator `k` and check actual transfers. Apply the same rule to a second pool. Extend to all six cases and one combined change. Require independent verification of every new package against its approved source. A change to a local name may reuse the same bytecode.

### Measured Stable result

On clean revision `7efadc82`, all eight variants passed each of the six stages in `python3 -B scripts/beta_pools.py --full`. These stages cover parsing, preflight, image generation, certification, independent verification of a relocated package and execution on Anvil. Both renames left the runtime unchanged. With an input of 1,000,011,000,000,000,000 in `swapAB`, the following amounts are in base units of the output coin.

| Source | Paid to trader | Admin accrual |
|---|---:|---:|
| Original | 999,610 | 200 |
| Fee divisor 2000 | 999,510 | 250 |
| Admin divisor 3 | 999,610 | 133 |
| Curve 2999 / 3000 | 999,609 | 200 |
| All six changes | 999,509 | 166 |

Proof generation took 5,056 seconds in aggregate and independent verification took 4,778 seconds on a shared machine. These totals cover eight packages. They identify a build-time cost to track. This test exercises the ten-method Stable model. The separate historical 3pool gate remains open.

### Independent specifications

An offline installation of the dev archive at `b7719caa` (SHA-256 `9b1a4bbc94462ade2e649d2c9e1610d77da417b69cc821df442c4fe62ba3c52f`) accepted both [second-round projects](../tests/auto/holdout-2/README.md) without a compiler change. Each ran through `explain`, source-only `prove`, `build --qualify`, package relocation, `verify --qualify` and `prove --check --package` in kernel mode. The certificates apply to finite direct frames after installation at fixed addresses. Creation and funded outcomes have explicit gas premises.

| Project | Methods reached | Creation / runtime bytes | Anvil deploy gas | Property carried to bytecode |
|---|---:|---:|---:|---|
| ExitVault | 8/8 | 611 / 578 | 244,769 | Backing per share cannot decrease while shares remain positive. Zero supply is terminal. |
| RevolvingMarket | 12/12 | 845 / 827 | 254,063 | The sum of idle funds, standby funds and principal stays constant. |

The [first pair](../tests/auto/holdout-1/README.md) exposed an automation failure on StagedVault. Both property checks passed after the fix, including transfer to the original packages. Across all four projects [Anvil](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_auto_holdouts.py) checked six deployments, 50 successes, 41 expected reverts, 1,478 getter results and 30 invalid addresses. Rerun the [installed CLI regression](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/npm/holdouts.sh) on future builds. These are now known cases. The release gate still needs unseen projects after the last compiler change.

The [third pair](../tests/auto/holdout-3/README.md) was frozen after packaging `3de372ba` (archive SHA-256 `796e56bc3b9618722f85435564f6a6c51659ec31a21e0319fec23bdbf42ba7c2`). Both projects passed the installed CLI sequence above, including strict replay of the properties on the relocated packages, without changes to the compiler. Each used supplied paths to witness successful entry. The universal results apply to finite admitted executions with fixed code and storage addresses. The third pair adds seven deployments, 29 successes, 28 expected reverts and 165 getter checks on Cancun Anvil.

| Project | Methods reached | Creation / runtime bytes | Anvil deploy gas | Property carried to bytecode |
|---|---:|---:|---:|---|
| GrainReserve | 4/4 | 526 / 499 | 227,609 | Sacks per slip cannot decrease while supply is positive. Zero supply is terminal. |
| BondDesk | 6/6 | 661 / 638 | 235,435 | Liquid credits plus outstanding principal stay constant, including on reverts. |

The `holdouts` job reruns all three pairs. Use `bash npm/holdouts.sh --third` to repeat only the last pair. Once used for regression testing, a pair can no longer test generalization to unseen projects.

### Historical protocol checks

The historical generators implement a narrower set of changes than Auto. These results cover the supplied models and their deployed dependencies. They do not establish equivalence to every historical deployment.

| Model | Check | Observed result |
|---|---|---|
| Market | [Five creations and both pools](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/Exchange.md), reference rate 997/1000 | 168 further requests, 190 child calls, 8,162,608 gas including creation |
| Market | [Rebuild at 768/1024](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_market_fee.py) with the same transaction inputs | 173 transactions, 190 child calls, 8,162,416 gas |
| ThreePool | [Reference linked model](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/ThreePool.md) with LP and three coins | 64 transactions, 47 child calls, 6,117,185 gas |
| ThreePool | [Two deadline changes, event and getter](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/ThreePoolActions.hence) | 41/41 successful entries, 78 transactions, 47 child calls, 6,528,103 gas. Runtime 8,776 bytes |
| ThreePool | [Eight-decimal pair](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/ThreePoolUnits.hence) on a different workload | 41 transactions, 45 child calls, 5,683,079 gas. Runtime shrank from 8,553 to 8,532 bytes |
| ThreePool | [Retain one basis point of the normalized reserve difference](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/ThreePoolOutput.hence) before fees | 41 transactions including 7 reverts, 45 child calls, 5,691,608 gas. Runtime 8,567 bytes, up 14 bytes from the reference |

The [sale price test](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_market_sale_limit.py) changes the minimum ETH and maximum token comparisons independently in the Market DSL. Four combinations across four methods passed 48 paid Anvil calls, including equality. Each strict comparison added one runtime byte. The unchanged model reproduced the original bytes. The `--model` run built and verified both strict bounds using the native policy, then rejected the original runtime under the edited source. This exercise covers the direct token sale family. It does not establish completion of routed swaps.

An admitted Market history has an execution in request order. [ServiceRoots.Prefixes](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/ServicePrefixes.lean) also describes the ledger and first obstruction for arbitrary lists. [JointHistory](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/JournalPrefix.lean) ties pool, LP and token results to a common execution in ThreePool. The universal results allow an explicit collision witness for distinct storage keys. A concrete `--requests` check verifies the required separation for that sequence. Keep these scopes separate in release claims.

After a covered Market prefix, [Next.Sequences](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/NextSeries.lean) checks calls across pools for all 34 methods and ETH reception. [Next.Mixed](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/NextSeries.lean) also admits direct calls to other planned contracts. Accepted forecasts agree with the interpreter on the journal and final ledger. Nested calls and top-level peer calls use the interpreter. A declined pool forecast remains a decline. The [network regression](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_service_network.py) checks 160 pool predictions and eight peer calls in one continuous sequence. See [conditions and outcomes](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/hence.md#predict-several-market-calls).

[Next.checkNext](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/NextProgress.lean) selects a sufficient check for the next receipt after a covered prefix. Lean checks that the groups partition all 34 installed selectors. The lock takes priority over empty calldata, which takes priority over selector lookup. A receipt can report a revert or an exception. A failed check leaves the outcome open.

In the mixed history, the combined check admitted all 160 pool calls, including two empty inputs. Of these, 74 succeeded and 86 failed. The remaining eight calls targeted other contracts. The combined check covers a local call and a quote missed by the narrower tests. This result establishes receipt and settlement determinacy under the stated conditions. Pricing and payout properties have separate premises.

[Deployed.schedule](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/NetworkDelivery.lean) starts from deployment. If [checkSchedule](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/NextSeries.lean) accepts, the list executes and each forecast agrees with the actual receipt and settlement. All 168 requests passed together. For a joint audit, `Deployed.covered` uses `checkCovered` to check the last request's participants as well. Both take requests as input. The checks may execute entire frames, including reverted children.

* [Prices](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/QuoteProgress.lean) use the installed token reserve and the credited ETH balance. After a covered prefix, a matching request that passes the entry and funding checks needs at most 7,549 frame gas for either a price or a revert. This covers both directions and both exactness modes.
* [Direct swaps](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/TransferProgress.lean) check the potential child calls of eight swaps and ETH reception. The mixed history passed this test for all 39 requests, including all 11 successes. The [empty-input check](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/World/CodeEmpty.lean) proves that a payment to the registry must stop before its dynamic call, regardless of the amount. The rollback regression includes a successful ETH payment followed by a failed token collection. The sender pays only for gas.
* [ETH purchases](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/PurchaseProgress.lean) predict the amount sold, amount bought and return data for both exact-input and exact-output requests. The checker ties this to both token balances and separates ETH refunds from gas settlement. A rejected trade must restore contract storage. The mixed history passed all 21 checks, including empty calldata, seven transfers, fourteen reverts and two refunds of 12,345 wei each. The success check requires a sender distinct from the pool. A positive refund requires a sender without code outside the precompile range.
* [Token sales](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/SaleProgress.lean) predict both exact-input and exact-output trades, including payment to a separate recipient. All 18 checks passed. Four trades succeeded, twelve reverted before payment and two reverted during settlement. A covered failure restores persistent storage and all ETH balances apart from gas. The sale checker verifies child execution, requires a code-free recipient outside the precompile range for a successful payout and checks for an actual child revert on a late failure.
* [Routed swaps](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/NextRoute.lean) can use a checked continuation after a dynamic call. All 33 route requests passed the check, including eight successful trades. Changing the destination pool code or reducing the replay limit to one rejected each of those eight forecasts. The check replayed 14,142 of 15,546 EVM steps across the 33 requests. It can require an entire frame.
* [Static route admission](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/RouteInputProgress.lean) covers all eight entry types at any frame gas budget. Both schedule checks use [checkStep](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/NextSeries.lean) by default. It resolves the route against the current registry and installed code, then checks peer state. For exact output it also checks the price query and the source pool's gate on a possible ETH refund. All 17 exact-input and 16 exact-output requests passed admission without executing the parent. Eight traded and 25 reverted. Admission guarantees a receipt, which can also record an exception. If the static check fails, `checkNextWith` falls back to replay. Advancing the state for the next request can still require frame execution.
* [Route pricing](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/RouteOrderProgress.lean) predicts the intermediate ETH amount, both token amounts and ABI result independently of available gas. The [route regression](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_market_route_orders.py) matched eight fills and 25 reverts. Four of these reverts undid a successful token collection. The checker declined all 23 insufficient-gas controls.
* [Liquidity changes](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/LiquidityProgress.lean) check the token and, on withdrawal, the ETH recipient. For a first deposit the [fixed-input check](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/World/CodeFixed.lean) can certify a pure registry lookup for every child gas budget. The [settlement check](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/ShareProgress.lean) independently predicts LP units, token and ETH amounts and ordered child calls. All 18 predictions passed, including five at zero supply. Seven changes succeeded and eleven reverted. The negative tests distinguish insufficient token balance from a child running out of gas. See [first deposits and rollback](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/hence.md#check-a-market-deposit-or-withdrawal).

[FactoryHistory.SupportsStart](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/FactoryHistory.lean) and the required input check establish that the factory can start without any trades. [FactoryHistory.Supports](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/FactoryHistory.lean) passes the settled ledger through token and factory deployment and a successful series of pool registrations. From there the caller can choose a fresh participant set and request sequence. Local workloads admit free and paid requests by preflight. A mixed workload passing `checkCovered` yields the completed journal, each pool's DSL history and the tracked token cells. The proof covers initial LP balances and allowances over all keys. Registration precedes trading. The input checks are sufficient and may reject executable workloads.

The [factory journal](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/FactoryJournal.lean) binds that theorem to one set of deployment and request inputs. The [full workload](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_factory_requests.py) uses two tokens, a factory, two registrations and 166 subsequent requests. Both `setup` hits come from successful child calls. Replacing the ETH payment with the named swap keeps the trading outcomes but removes `receive` coverage. Lean must reject a coverage claim for the modified workload. A finite journal leaves the universal progress requirement open.

The [fee experiment](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/Factory.md#change-the-swap-fee) rebuilt both pools and the factory from a change to the quote multiplier. On the same eight requests the first routed trade switched from a revert to a payment of 199,200,203,992,177 units. The second paid 199,199,010,789,305. Verification of the relocated package reproduced the report. Run `python3 -B scripts/test_factory_requests.py --edit` to check both quotes and reject the stale source.

The [live factory test](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_market_factory_history.py) instantiates this theorem with a Cancun Anvil workload at zero gas price. It creates two pools, checks ten transactions and exercises five live registry reads. The two first deposits and three routed orders include a slippage revert. A stale address map or a nonzero high bit in a lookup fails the order check. [Deployment](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_factory_start.py) and [series](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_factory_series.py) controls also exercise invalid launches, four publications, duplicate tokens, occupied addresses and insufficient funding.

[ThreePool's shared source](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/ThreePool/Public.hence) declares all 38 methods and 11 events in ABI order. The compiler checks vector dimensions, indexed reads and event payloads. Deposits and both multi-coin exits use typed calls into the [liquidity library](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/ThreePool/Liquidity.lean). Those math functions remain Lean definitions. Moving the actions and events into the shared file preserved all 8,734 creation bytes and 8,553 runtime bytes.

The [public source test](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_pool_public.py) runs the same edit through the CLI with just two DSL files in an external directory. The supplied methods and the extension share a namespace. The example also moves a getter between files and rejects a duplicate. Run `python3 -B scripts/test_pool_public.py --linked` to build and independently verify the 40-method package. The CLI reproduced all 14 files of the checkout build and rejected a change to a deadline condition even though the ABI stayed the same. This path still uses the installed pool libraries and their assumptions.

At `8c975a52` the [rebuild test](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_three_pool_rebuild.py) changed the LP fee factor from `3/8` to `301/800`, renamed a method and event, added a getter, a fee postponement action and its event, and reversed the method order. The result had 40 methods, 12 events, 8,883 creation bytes and 8,702 runtime bytes. Independent verification reproduced the same Lean proof file (SHA-256 `143e06a2b65da34c3e70e2cc67176c6d8a48b2123efec076b65e227443866e5f`) and rejected the original bytecode paired with the modified source. This test uses six native checks and retains the linked proof's state and peer premises.

```sh
python3 -B scripts/test_three_pool_rebuild.py --rename --reverse --extend --native-images --recheck
```

[Launch.Supports](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/ThreePool/Launch.lean) binds both admission rules and the next-call guarantees for the entire method list to any accepted five-constructor installation. The verifier also checks that the supplied installation passes, independently of all trades. The [constructor tests](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/tests/ThreePoolLaunch.lean) vary the addresses, creation order, funding and linking. Deployment addresses remain inputs. Funding, participant separation and the scope of the LP query rule still matter after launch.

[Participants.closedDecoded](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/JournalClosed.lean) covers direct requests starting at activation with no LP handoff. Its input check admitted 58 paid requests from three senders. Reducing any sender's reserve by one wei blocked admission. Malformed dynamic arguments and calls below the certified decoder cost yield receipts before any child call. A well-formed writer that can reach an arbitrary issuer still requires a stronger premise. See [both admission checks](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/hence.md#threepool-histories).

For the linked ThreePool model, [four gas tables](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/hence.md#threepool-histories) cover all 38 methods. [MoveFrames](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/ThreePool/MoveFrames.lean) checks the ABI partition. [NextLocal](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/JournalLocal.lean) certifies all 27 local methods at every frame gas limit, including address-width failures and out-of-gas exceptions.

For the remaining 11 methods, a journal certificate must derive the outcome of the next admitted call from the DSL, request and logical state after any covered direct prefix. The verifier checks both [read schedules](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/ThreePool/ReadSuccess.lean) and [transfer schedules](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/ThreePool/MoveBudgets.lean). The five read paths require five additional gas on denial. The six transfer paths use one bound for either outcome. Coin reads need the pool address in the checked participant book. Transfers need both pool and sender. LP supply reads require no additional key.

With sufficient frame gas, the proof fixes the return or revert bytes. On success the pool's declared slots match the encoded DSL result and all other pool slots retain their entry values. A denial restores the credited state before fees, including any transfers that had already succeeded. [StrictReads](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/Fixed/StrictReads.lean) and [StrictCalls](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/Fixed/StrictCalls.lean) check child requests and continuations. The read rule infers a fixed order and number of queries on successful branches. Refusals may end the sequence early.

[Paid replay](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/tests/ThreePoolForecast.lean) compares all 11 paths with the Cancun interpreter. Separate tests exercise [read budgets](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/tests/ThreePoolReadOOG.lean), [transfer budgets](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/tests/ThreePoolMoveOOG.lean) and [denials](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_three_pool_budget.py), including a failed LP burn after three successful payments. These guarantees apply to the installed coin and LP models. Arbitrary third-party implementations and callbacks remain outside this result.

[All methods](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/ThreePool/Settlement.lean) quantifies over the DSL method list and checks the union of the four forecast tables in Lean. Each admitted call has a receipt and settlement at any frame gas limit. Rejections restore the credited world before fees. The sender and pool must belong to the checked book. The same rule compiled for 38 and 40 methods. This result leaves the conditions on installation, participants and peer behavior in place.

[Atomic settlement](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/JournalRollback.lean) is part of each projected network history. For every completed, admitted request after deployment and registration, the verifier checks rollback across the whole call tree. A failed outer call undoes even successful child payments. The sender pays for gas and every other modeled ETH balance stays unchanged. Sender liveness at transaction opening is retained. The theorem excludes nonce processing and fee recipients. Unsupported executions yield no certificate. The [Cancun check](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_value_replay.py) compared 179 failed requests across four histories with Anvil, including 90 with a successful child.

### Replaying network histories

On a warm Linux checkout of `e5b6eabd` the same Curve package with 59 requests and 38 entries took 229 seconds to verify with the default Lean evaluator and 183 seconds with the local native modules. This is one pair of runs on a shared machine. Both evaluators produced identical reports, including the proof digest and trust inventory, on Curve and on the 168-request Market history. The [linked replay test](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_hence_replay.py) compares the build report to a verification with acceleration disabled. See [trust modes](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/trust.md) for the scope of the optimization.

## Work in dependency order

| Step | Deliverable | Exit test |
|---|---|---|
| 0. Capture the baseline | Freeze the language subset, protocol entry lists, properties, test inputs, trust policies and supported fork. Record the six edits above in the [pool tests](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/tests/PoolSource.lean). | Publish separate counts for parsing, building, proof generation, independent replay and execution. A failure remains in the denominator. |
| 1. Make the source authoritative | Lower `.hence` declarations to one typed model. Reuse [Auto](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/auto/README.md) and [Fixed](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/fixed.md) rules for balances, allowances, events, errors and calls. Derive ABI and proof obligations from that model. | Build a six-method [ERC-20](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Token.lean) from one `.hence` file. Check aliases, self-transfers, zero amounts, unlimited allowance and failure precedence. Changing names or declaration order never selects a different safety policy. |
| 2. Generate implementations and proofs together | Extend the [IR](../Hence/IR/Auto) with reusable checked rules for arithmetic, state, control flow and interactions. Select a rule by its proven preconditions. Compose proofs from PC 0 through every exit. | Pass the Stable edits, including all six directions, and reuse the same rules in a new share vault. No per-contract Lean implementation proof or branch keyed to an example name. |
| 3. Compose systems | Bring [external calls](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/reentrancy-guide.md), [libraries](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/libraries/README.md), [callback phases](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/flash-policy.md) and [upgrades](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/hence.md#upgrades-without-data-migration) into the same source and certificate path. | Pass the network, library substitution and migration checks below. Replacing a dependency must invalidate affected proofs. |
| 4. Prove protocol properties | Run `hence prove` on the source alone. Transfer the result to implementations that satisfy the same premises and preserve the observations used in the proof. | Prove supply conservation, vault rounding and the [Stable round-trip property](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/no-arbitrage.md). Reuse each property across two implementations. A changed economic rule must trigger rechecking. |
| 5. Qualify the release | Freeze the compiler and verifier. Run both protocol suites, unseen contracts, negative controls and gas comparisons using the candidate package. | All mandatory rows below pass from a clean installation. Publish the exact tested archive, evidence and known limitations. |

Start the independent verifier and CI in step 0. Work on model properties once step 1 fixes the semantics. Reuse the existing certified token links in step 2 while step 3 generalizes their handling. Track performance throughout. Keep at least 80% of engineering effort on the compiler and autoprover. Use at most 20% for manual proofs to isolate failures. Each such failure becomes a minimal regression and a general engine task.

### Developer workflow

Ship one documented path from an empty project to an independently verified package. Make the ABI, implicit checks, allowed writes, inferred arithmetic widths and callback policy visible through `hence explain`. For each unsupported construct or failed proof, distinguish an invalid specification, an implementation mismatch and an unresolved obligation. Show the smallest available counterexample when one is confirmed. Test the workflow with an engineer who has never used Lean. They should be able to change a fee, diagnose an impossible payout and verify the corrected package using only the public documentation.

### Compiler and autoprover

* Keep `UInt` unbounded in the model. Check subtraction, division, import boundaries and zero initialization. Infer word widths and use wide intermediate arithmetic when needed. Reject an unrepresentable required result at build time if no valid implementation exists. Never add a business restriction to make code generation easier.
* Solve simultaneous updates with aliasing. For `= ?` establish existence and uniqueness unless the specification explicitly permits choice. For `min ?` and `max ?` prove feasibility and optimality, including empty sets, boundary values and termination of generated searches. Support affine systems, scaled products and the documented [curve family](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/language.md#local-choices-and-curves) first.
* Reuse proven block summaries. Send residual obligations to Lean native, Z3 or cvc5 under the selected [trust policy](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/auto_trust.py). Only `unsat` for the exact negated obligation under its premises discharges it via SMT. Check that required entry cases are satisfiable. Preserve a failing goal, source span, assumptions and reproduction command for engineers and agents.
* Cache by semantic dependencies, including imported definitions, layout, external code, fork and trust policy. Recheck the final binding to literal source and bytes on every verification. Compare cold builds and single-method edits for time, peak memory and obligations replayed.
* Keep optimization outside the trusted checker. Compare dispatch layouts, stack schedules, shared blocks, inlining and storage packing on the same deployment and call workload. Verify the winning bytes again after final layout. Preserve a verified baseline if a faster candidate fails verification.

### Risks to test early

* **Storage layout.** The [indexed layout](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/conformance.md#indexed-storage) checks collision-free lookup, insertion and explicit capacity exhaustion over arbitrary finite direct histories. The six-method token uses permanent IDs for up to 2^95 − 2 spenders. Both indexed profiles check deployment and per-method gas budgets with `--qualify`. Classify storage assumptions for linked peers. An assumption that distinct keys always land in distinct slots leaves a conditional result.
* **Curve arithmetic.** Before migrating the full pool, benchmark a single generated swap with wide products and extreme reserve ratios. Check the search bound, maximal payout and worst-case gas. If the search is too expensive, try a faster estimate with a proven correction step. Keep the same payout specification.
* **Cross-contract execution.** Before adding every protocol entry, verify one two-pool swap through the factory and two tokens, including rollback after the second transfer fails. Use it to measure how many proof obligations are shared when a second route is added.

### One acceptance rule for every beta build

Extend the [independent target construction](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/verify_auto.py) and [conformance checks](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/conformance.md). Reconstruct the theorem from the approved source, pinned imports, deployment configuration and candidate bytes. The proof producer cannot select a weaker goal. Record each obligation as **proved**, **conditional** with its exact premises, or **open**. Keep the trust mode separate. A trace replay counts as evidence for that trace only.

1. Check constructor arguments, initialization, exact installed runtime, all ABI entries, typed errors and logs. Reject selector collisions and undeclared entries. Only explicit receivers and fallbacks may handle otherwise unmatched inputs. Check malformed inputs and suffix independence for complete static requests at equal frame gas.
2. Cover all allowed callers, inputs, gas budgets and finite call histories. Require a defined EVM result, rollback on failure and mandatory success under sufficient achievable resources and specified peer behavior. Unsupported execution, always reverting and vacuous preconditions must fail acceptance.
3. Prove that undeclared logical fields and unrelated packed bits are preserved. Account for storage key separation. Check observable state at each external call, including reverted subtrees. Transient guards may deny entry and must not alter the business result of an admitted ordinary call.
4. Verify the source, ABI, initcode, runtime, layout, dependencies and trust report independently. Reject tampering even after recomputing the manifest. Include wrong rounding, a hidden write, a missing guard, a weakened theorem, an extra axiom and a stale peer certificate. Solver timeouts, errors and `unknown` leave the obligation open.

For local Auto contracts use [`--qualify`](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/hence.md#a-successful-path-to-each-auto-method) in both build and independent verification. Save the [conformance record](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/conformance.md#reading-an-auto-conformance-record), including the gas premises. Record the entry witnesses or supply them with `--paths`. Each path starts with the same deployment and ends in a successful invocation of its target. This checks reachability for one input per method. The universal obligations above still apply.

For the historical pools, [`--cover`](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/hence.md#check-that-a-journal-reaches-every-pool-entry) adds a Lean obligation for each ABI entry on the selected journal. Count kept successful calls only, including nested ones with successful ancestors. Run `python3 -B scripts/test_protocol_cover.py --linked` to compare the recorded and fresh sequences and reject missing or rolled-back witnesses. Require 35 entries over the two Market deployments and 38 on ThreePool. Market also requires [InputAudit](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/InputBook.lean) on that same sequence. Every predicted step must settle and the LP and token cells must be covered by participants derived from the deployment and requests. Universal progress and the storage assumptions remain separate release checks.

ThreePool requires [input admission](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/JournalInputAudit.lean) for that same journal. The certificate derives participants from the selected inputs and checks the decoded reader or LP handoff policy before applying the prefix rules. Both the recorded and fresh 59-request runs cover all 38 entries. Discarding the only kept price observation or retaining only reverted quotes leaves 37 entries and fails the coverage check.

The native Market, Market slices and linked ThreePool deliveries require [suffix independence](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/conformance.md#trailing-calldata) on every complete static request. This covers 34 named Market methods and all 38 pool methods at equal frame gas. For [modified Market sources](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/ServiceTail.lean) the verifier derives widths from each parsed endpoint and checks the bound target in the actual dispatcher. Market's remaining entry, `receive()`, has empty calldata. The [graph tests](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/tests/TailGraph.lean) exercise loops, shared return paths, omitted successors and a one-byte overread. This proof alone does not establish the expected behavior on short input.

The [beta statement inventory](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/trusted/README.md#statement-and-abi-review)
checks 103 delivery and property profiles plus source-only issuance. Three
pool deployment profiles use a separate inventory. A passing inventory
check establishes which theorem was checked and which modules its statement
uses. It gives no credit for an unproved execution path.

### Composition tests

| Area | Required evidence |
|---|---|
| External dependencies | Run the same client with ABI only, an explicit behavioral assumption and verified peer bytes. ABI alone cannot prove delivery of funds. List relied-on assumptions per claim. Verify deployment and reachable state for the certified case. |
| Reentrancy | Prove coherent publication or absence of a return path before eliding a guard. Otherwise block conflicting reads and writes. Exercise direct, indirect, self and static callbacks, a stable getter, and rollback of a successful first payment after a failed second one. Check shared invariants on a [linked network](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/network.md). |
| Flash loan | Only the named caller and handler may enter during the declared phase. Check wrong callers, nested loans, unrelated views, partial repayment, final settlement and unlock on all exits. |
| Libraries | Compile one pricing function inline and as a separate contract. Prove preservation of the specified values, errors and state in both hosts. Account separately for gas and observable calls. |
| Upgrades | Check an additive upgrade and a migration that changes representation. For every reachable old state, prove the migration is defined, preserves balances and rights, satisfies the new invariants and matches actual proxy execution. Cover authorization, repeated attempts, rollback, reserved slots and revalidation of dependent contracts. |

## Release decision

The following are proposed blocking checks. Publish a result for each row, with the source revision, inputs, artifact hashes, proof roots, assumptions and replay command.

| Check | Pass condition |
|---|---|
| Generality | Six individual Stable edits and the combined edit pass. After freezing the engine, a separate author supplies two unseen projects within the declared feature set, a share vault and a collateralized lending market. Both build and verify unchanged with the installed CLI. A compiler fix starts a new candidate and requires fresh unseen cases. |
| Protocol coverage | Verify [Uniswap V1](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/Exchange.md) with 34 named methods, receipt of ETH, factory and two pools, and [Curve 3pool](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/ThreePool.md) with 38 methods, LP token and three assets. Cover deployment, direct and nested calls, liquidity, pricing, administrative paths where present, failures and histories. Require the general source path and complete bytecode proofs against the approved Hence models. The ten-method Stable example is a separate test. |
| Proof quality | No open mandatory goal. Apply the [full verification criterion](../ARCHITECTURE.md#release) to both protocol suites. Discharge hypotheses about external behavior, key separation and installation, or report the affected result as conditional and block the full verification claim. Publish the exact model boundaries. |
| Performance | Freeze workloads and compiler flags before measurement. Match receipts and logical effects first. Report byte size, deploy gas, successful and reverted calls separately against alpha, solc, Solar and Lithe. Require lower deployment and aggregate call gas than each competitor on the agreed token and pool workloads. Publish every loss. Start with [zero transfers and standalone token cost](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/gas.md#token-transfers). |
| Distribution | Run [compiler regressions](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/compiler_regressions.py), [engine replay](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/engine_suite.py), EVM differential tests and [npm installation tests](../npm/test.sh) in CI. Extend the [trust inventory](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/trusted/README.md) to every beta root. From clean Linux x86-64, run `explain`, `build`, `verify`, `prove` and `upgrade` on the tested archive. Check the documented examples and compare the published package digest. |

Keep the [alpha replay](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/untrusted/replay_alpha.py) as a regression. Publish a migration guide for alpha users, a supported-feature table, troubleshooting examples and the trusted and untrusted source split. Defer broader fork support, unrestricted Lean imports and elimination of solver trust until the general compiler and verifier pass these checks.

## Continuous checks

The legacy workflow ran five jobs on pull requests and pushes to main. A manual candidate run added `stable`, `gas`, `protocols`, `holdouts` and `properties`. The last three shared an npm archive. A final job checked all ten reports. See the [current release procedure](../BETA.md) for local checks.

Reproduce a job in a clean Linux x86-64 checkout with Elan, Python 3.12 and the solver wheels from `requirements-solvers.txt`. The npm jobs need Node.js 22 and use the bundled solvers. The Cancun job installs the pinned Anvil and solc binaries and verifies their digests.

| Local command | What a passing job establishes |
| --- | --- |
| `python3 -B untrusted/beta_ci.py compiler` | Compiler regressions, the selected statement inventory, preflight for eight Stable sources and replay of the frozen alpha examples |
| `python3 -B untrusted/beta_ci.py linked` | Storage effects, relocated LP proofs, a proxy migration, routed orders, the Market network, both historical coverage checks and a 40-method ThreePool rebuild |
| `python3 -B untrusted/beta_ci.py engine` | Fresh example packages, replay, the product property and upgrade checks in the engine suite |
| `python3 -B untrusted/beta_ci.py cancun` | Frame and deployment gas on Anvil, arithmetic, source tokens, history-based optimization, edited Market bounds, library placement, flash loans and nested calls |
| `python3 -B untrusted/beta_ci.py archive` | Local npm pack, offline global installation outside the checkout and CLI tests against the same archive |

Inspect `dist/checks/<suite>.json` and the adjacent logs for the commit, working-tree status, stage commands, exit codes and SHA-256 digests. A job can pass while optional unittest cases are skipped. Inspect the logs for those counts. The archive digest covers the file before and after installation. CI retains the archive alongside its report. Require clean, matching revisions for release evidence.

The `compiler` job [replays alpha packages](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/untrusted/replay_alpha.py) with `--compat`. The `cancun` job checks [dependent rounded fields](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_affine_chain.py) in compact and pinned layouts, [inline and linked pricing](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_placement.py), [flash loan source translation](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_flash_source.py) and the [callback policy](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_land_flash.py). A [publication check](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_publication.py) compares self-calls and static reads with the state a caller may observe. The flash settlement result relies on the supplied client or the stated borrower behavior.

The `linked` job records eight commands in `dist/checks/linked.json`. [Storage writes](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_storage_suffix.py) include aliased and branched updates. [LP relocation](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_storage_paths.py) requires `--recheck` to replay the proofs. [Migration](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_bounded_upgrade.py) moves fields and rechecks a reader. [Routed orders](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_market_route_orders.py) and [network checks](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_service_network.py) exercise receipts, funding and rollback. The two [coverage runs](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_protocol_cover.py) require `--linked` to reverify selected journals and reject missing entries. The compiler job checks these journal inputs and coverage counts without building the linked packages. The npm job below checks the installed archive on the recorded journals.

Two jobs also rebuild an edited protocol, independently verify it and reject the original creation and runtime bytes paired with the new DSL. The `linked` job runs the [40-method ThreePool edit](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_three_pool_rebuild.py) with `--rename --reverse --extend --native-images --recheck`. The `cancun` job tests the [ETH input limit](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_market_input_limit.py) and all four combinations of [token sale limits](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_market_sale_limit.py) on Anvil. Only the variant with both sale limits strict gets the additional Market certificate and stale bytecode check (`--anvil --model`). Each job logs the package hashes and certificate digest for its edited model.

Run the [full developer suite](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/development.md#how-to-change-the-engine) separately to include Fixed peer and account variants, indexed and table migrations, property replay with linked implementations and optional Anvil scenarios. Release qualification still requires the full Stable matrix (`python3 -B scripts/beta_pools.py --full`), both historical suites and the remaining checks above.

After the archive job, run `python3 -B untrusted/beta_ci.py protocols` locally in the same clean checkout. This additional check requires the recorded archive digest. It installs that archive outside the checkout, builds both historical systems from the bundled examples, moves their packages and verifies them again. It checks the gas totals, the selected certificate type, the hashes of all delivered files and the five extra Market responses. It also checks a separate journal with live factory creation and requires the selected certificate and coverage of all 35 exchange entries after moving the package. Its result is recorded in `dist/checks/protocols.json`.

The [indexed token regression](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_relation_mixed.py) reuses a scalar source proof on a batch deployment with a renamed allowance and unconditional debit. The [transfer theorem](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Relation/Property.lean) covers arbitrary finite direct call sequences starting in a sound indexed layout. Changing an authorization to increase an issuance counter passes the nondecreasing check and fails the constancy check.

The [property replay job](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/untrusted/property_pairs.py) builds two different runtimes for each of Token, ShareLedger and Stable. It checks one unchanged source proof against both packages. Each pair also has four rejection tests covering a stale proof, an edited specification, exchanged creation images and a changed runtime. An implementation can change code layout without changing the economic model.

### Reconcile a candidate

Run the five jobs above on one clean commit. Keep the installed CLI checks together in the checkout that ran `archive`. Use fresh output directories for Stable (`.work/beta-full`) and gas (`.work/beta-gas`). The gas job checks the published inputs, verifies the pinned toolchain, rebuilds the token and four pool packages and replays the Cancun comparisons. It requires the new token receipts, pool measurements and evidence manifest to match the frozen data. The evidence includes the hashes of the Lean proofs and their native trust reports. A previous report that only checked saved measurements cannot qualify a new candidate.

```sh
python3 -B untrusted/beta_ci.py protocols
python3 -B untrusted/beta_ci.py holdouts
python3 -B untrusted/beta_ci.py properties
python3 -B untrusted/beta_ci.py stable
python3 -B untrusted/beta_ci.py gas
python3 -B untrusted/beta_ci.py summary
```

For jobs in separate checkouts, pass the ten JSON paths after `summary`. Keep each log beside its JSON file and the tested npm archive one directory above the corresponding reports. The command requires the current clean revision at both ends of each run, the complete stage commands, successful exits, matching log digests and a single archive digest for all four npm checks. It outputs the commit, archive identity and report digests. A missing or duplicate suite fails the check.

This is a consistency check for local test evidence. It cannot authenticate the runner, certify an untested path, turn the existing holdouts into unseen challenges or replace independent bytecode verification.

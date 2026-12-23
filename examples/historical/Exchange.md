# Exchange Uniswap V1

[Specification](Exchange.hence) inherits [share-taking](LiquidityToken.hence). Names, ticker, and accuracy depend on the token address setting. So the generator can recover them from one slot. `token.balanceOf(self)` call gets reserve through `STATICCALL`. Response, failure, and lack of gas enter the model.

[Expansion](ExchangeActions.hence) adds liquidity management, exchanges, calls to another exchanger, and `receive`.

[Profile `market-factory`](Factory.md) adds a fourth source, [Factory.hence](Factory.hence). The factory creates Exchange, calls `setup(token)`, registers the address, and the first time it injects liquidity, the exchanger checks that record through `getExchange(token)`.

[Exporter Lean](../../Hence/IR/Auto/MarketSurface.lean) outputs signatures, selectors, and minimum calldata sizes from DSL. For four quotations, the direction and method of calculation are determined throughout the body of the method. The generator recognizes the initial formulas with the `997/1000` fee. For eight direct exchanges, eight exchanges through the second pool, and two fractional operations, the compiler deduces the role of method from types and operations in the body. You can change their names and order of declarations. The order of branches for 34 methods is given by roles. Verification with the historical ABI is performed at `--check`. Measurement tables are not involved in generation. In the compilation series, the shared cache stores only Keccak's full canonical signatures.

## Changing the swap fee

Change the common factor in the price formulas. For example, a pool that retains 0.2% of the input uses `998/1000`. Keep the same integers in every direction. The four quotes, direct swaps and both hops through another pool must agree.

```sh
mkdir -p .work/NewPrice
cp examples/historical/{LiquidityToken,Exchange,ExchangeActions}.hence .work/NewPrice/
sed -i 's/997/998/g' .work/NewPrice/Exchange.hence
hence explain .work/NewPrice --engine market --trust native
hence build .work/NewPrice .work/NewPricePackage --engine market --trust native
hence verify .work/NewPrice .work/NewPricePackage --engine market --trust native
```

[Market.ModelDelivery](../../Hence/Market/Equivalent.lean) checks the approved sources and both byte sequences. Its assumptions about entry, storage keys and supported calls are the same as for the original market. `--trust native` allows Lean's native evaluator. The kernel-only profile and the factory still use the original price.

The current implementation needs `256 ≤ net < scale ≤ 65535`. This keeps both multipliers in two bytes. Zero bytes in a multiplier affect the CREATE transaction cost. The [Cancun regression](../../scripts/test_market_fee.py) uses `--model` to test that boundary with `768/1024`, replay a two-pool history and reject substitution of the original code for the new price.

## Changing the first deposit

In the empty-pool branch of `addLiquidity`, the guard `msg.value >= 1000000000` sets a minimum in wei. Try a strict lower bound.

```sh
mkdir -p .work/NewFloor
cp examples/historical/{LiquidityToken,Exchange,ExchangeActions}.hence .work/NewFloor/
sed -i 's/msg.value >= 1000000000/msg.value > 255/' .work/NewFloor/ExchangeActions.hence
hence build .work/NewFloor .work/NewFloorPackage --engine market --trust native
hence verify .work/NewFloor .work/NewFloorPackage --engine market --trust native
```

The report records `initialPayment` as `{"comparison":">","amount":255,"effectiveMinimum":256}`. The model preserves the written comparison. The proof checks that the bytecode compares against 256 wei, before either the registry lookup or token transfer. The separate requirement `msg.value > 0` applies to all deposits, so even `msg.value >= 0` gives a minimum of one wei.

The complete Market profile reserves four bytes for the effective minimum, from 1 through 4,294,967,295 wei. Its branch offsets stay fixed, and CREATE gas accounts for the actual zero bytes. A fee edit and a deposit edit can be combined. For a larger threshold fitting an EVM word, `market-slices` uses a variable-width PUSH and provides partial verification. The kernel-only Market and the factory use the original threshold.

For a replay, generate receipts with the same minimum in wei as the report. The recorder accepts minima from one wei through five ETH so the scenario can fund both pools.

```sh
python3 -B bench/v1_market_history.py --package .work/NewFloorPackage --minimum-initial 256 --output .work/NewFloorHistory
hence verify .work/NewFloor .work/NewFloorPackage --engine market --trust native --replay .work/NewFloorHistory
```

The original below-minimum probe sends 999,999,999 wei. At the new minimum of 256 wei that amount would seed the pool. The recorder therefore sends 255 wei in transaction 38. All other transaction inputs are unchanged. The historical V1 replay keeps its original probe, so `--compare` rejects the mismatched inputs.

## Changing the minimum payout comparison

In a copy of [ExchangeActions.hence](ExchangeActions.hence), change `require tokens >= minTokens` in `ethInput` to `require tokens > minTokens`. Run `hence build` and `hence verify` with `--engine market --trust native`. The report records `ethInputPayout` as `">"` or `">="`.

Both exact-input ETH buyers and `receive()` share this check. A payment buying exactly one token unit now fails on empty calldata. A two-pool exact-input trade also reverts when the second pool quotes exactly the requested minimum. The exact-output methods keep their original comparison. All three entry points must agree for the complete Market profile.

Run `python3 -B scripts/test_market_input_limit.py --anvil` to check both comparisons around equality, including rollback across two pools. Add `--model` to rebuild and verify a complete package and reject the old images.

## Changing the token sale bounds

The buyer can set a minimum ETH payout or a maximum token cost. Edit either rule, or both, in the two direct transitions of a copy of [ExchangeActions.hence](ExchangeActions.hence).

| Transition | Default | Exclude equality |
|---|---|---|
| `tokenInput` | `require eth >= minEth` | `require eth > minEth` |
| `tokenOutput` | `require sold <= maxTokens` | `require sold < maxTokens` |

With reserves of one billion units on each side, three tokens buy two wei. A strict minimum of two wei rejects that sale. For a purchase of two wei, a strict maximum of three tokens also rejects the trade. Both rules apply to the swap and transfer variants. The routed transitions have separate bounds. Keep the two direct entry points for each transition consistent in the full Market profile.

Run `hence build` and `hence verify` with `--engine market --trust native`. Read `tokenSaleBounds.minEth` and `tokenSaleBounds.maxTokens` in each report. Each strict bound adds one byte to the runtime and three gas to the comparison. The verifier checks the new branch locations, deployment charge and return paths against the linked bytes.

Run `python3 -B scripts/test_market_sale_limit.py --anvil` to exercise all four combinations at, above and below the quoted price. Add `--model` for the package check with both bounds strict and a replay with stale images.

## All 34 Methods and ETH Reception

[Market.delivery](../../Hence/Market/Delivery.lean) links the exact text of three files to the creation and execution code. [Market.runtime](../../Hence/Market/Runtime.lean) looks at an arbitrary frame from the first opcode, including empty data, invalid requests, static call and already installed lock. The [Market.lifetime](../../Hence/Market/Runtime.lean) starts with the successful CREATE and gives the [history](../../Hence/Market/History.lean) any finite length with an invariants stake. An external frame can roll back even a successful nested call.

For the [exchanges and liquidity](../../Hence/Market/Settlement.lean), the arguments, the sequence of external queries and responses, the result, pool events and the state of its storage are checked. [Separate rules](../../Hence/Market/Baseline.lean) describes quotes and local methods. With a shortage of gas, an exceptional exit is possible. Matching the result does not in itself guarantee successful completion with a specific gas budget.

The terms and conditions include execution at the owner's address outside precompilations, installed bytes, correctly credited ETH, key sharing and coverage of the positions used. Pool storage is linked between calls. The rest of the world can change. The theorem allows the model to go beyond the boundaries of an unsupported external call. It does not prove the properties of an arbitrary third-party token or the entire state of the network.

```sh
python3 -B backend/market.py --check
python3 -B scripts/verify_market.py examples/historical .work/Market --export
python3 -B scripts/verify_market.py examples/historical .work/Market
python3 -B bench/v1_market.py --check
```

For export, specify a new directory. When checking, use a trusted copy of the tools and independently selected source code. Generator code and Lean modules from the delivery are not launched.

To check [storytelling](../../bench/results/v1-market/replay/README.md) and gas cost for both implementations, use the same package directory and the new certificate path.

```sh
python3 -B scripts/verify_market_history.py examples/historical .work/Market \
  bench/results/v1-market/replay .work/MarketTrace.lean --compare
```

Lean verifies both series of 173 transactions, including the creation of two pools, two tokens and a ledger, 190 nested calls, and the ETH residues of eight participants in each series. To compare the change in the sender's balance, the gas fee is taken into account. After five 167 deployments, the matching calls stand for 6 103 077 gas at Market and 6 492 775 at V1. 42 and 43 transactions are more expensive than Market. The last 173 request contains only the `balanceOf` selector. Market rejects it, and V1 reads the zero address balance. Both results are included in the certificate. The gas cost is compared to the first difference. Without the `--compare`, only the Market series is checked. Verification relies on `native_decide` and sets the result for selected transactions.

[Comparison with published Exchange](../../bench/results/v1-market/README.md) uses two pools, a ledger and two tokens. Execution size is 3 190 bytes versus 12 440, deployment costs 742 708 gas versus 2 734 471. Of the 161 comparable transaction, 159 is cheaper, including all 76 successful. Two liquidity denials are more expensive. Four cases with different decoding semantics are made separately. The historic fallback could have taken an unknown selector as a purchase. In Market, you need an empty calldata to log in.

### Checking unused allowances

```sh
src=examples/historical
data=bench/results/v1-market/replay
hence build "$src" .work/V1Book --engine market-slices --trust native --replay "$data"
hence verify "$src" .work/V1Book --engine market-slices --trust native --replay "$data"
```

Pass `--engine market` to both commands to check the full Market model with the same participant guarantee. The [Lean rule](../../Hence/Market/Book.lean) fixes the participants once per deployment. This replay has nine addresses including zero. Each pool has 81 possible LP allowance pairs. Each ERC-20 has 90 tracked cells, including nine balances. A spender can enter this set through calldata alone. The number of partners in the supplied replay does not limit how many later transactions the theorem covers.

For every history admitted by `Book.check`, both pool projections and both token histories use this same set. The checker considers entered calls under reverted parents as well. It validates the original workload as a witness and never accepts a storage conflict as an alternative conclusion. It does not establish separation for addresses outside the set or prove progress for all inputs. To extend this fixed set, add the new addresses to the opening balances and regenerate the replay. For a separate sequence on the same deployment, use the input-only option below.

### Checking a new transaction sequence

What if Carol approves Dave after both pools have traded, but neither address appears in the original trace? Both profiles also prove [a result for arbitrary admitted requests](../../Hence/Market/Histories.lean). For a funded deployment, the inputs are just the requests. No one supplies Carol's expected result or the final state.

The theorem guarantees execution, including the possibility of a revert. It checks the actual LP and token keys used in this sequence. Separate keys give a model audit on the shared journal. Any failure of separation requires two different keys with the same storage slot. See the [input and funding conditions](../../scripts/hence.md#which-histories-does-the-certificate-cover).

The full `market` certificate also covers a sequence that stops partway through. [ServiceRoots.Prefixes](../../Hence/IR/Auto/ServicePrefixes.lean) applies the same guarantees up to the first request outside the deployment, a sender or funding failure, or an unsupported execution that reaches a precompile. Earlier fees and refunds affect this decision. If the second transaction reverts and the third is unfunded, the certified prefix includes the revert. The CLI rejects the whole `--requests` file and identifies index 2.

For one concrete sequence, `--engine market` can discharge the separation checks for a new participant set. Add `--requests examples/historical/Exchange.requests.json` to either full-model command above. The [five calls](Exchange.requests.json) start at the five deployments. The spender appears only in calldata. A discarded approval produces a candidate event but leaves the prior allowance intact. See [inputs, outputs and fee settlement](../../scripts/hence.md#run-a-different-sequence-on-the-same-market-images).

### Re-examination of expansion changes

[Generator](../../scripts/market_replay.py) reads `ExchangeActions.hence` with imported base. [Deployment verification](../../Hence/IR/Auto/ServiceInstall.lean) connects bytes of creation with the installed code and empty storage. It covers any gas budget, value and access list. For a reference with a zero value and an empty list, you need 742 708 gas. When a non-empty list is added its cost. A non-zero value leads to a failure.

[General certificate](../../Hence/IR/Auto/ServiceReplay.lean) associates all names from DSL, including inherited ones, with selectors and addresses in the new image. For any calldata, lock, select one of 34 branches, `receive` or fail are checked.

The [Verification of vault history](../../Hence/Market/StateHistory.lean) is a mandatory target for both generators for the same image and set of methods. It starts with an empty post-deployment storage and covers any finite sequence of completed direct calls. For each call, Lean outputs the role selection from the calldata, checks the DSL state invariant, and links it to the storage. After a successful exchange, quotation or reading, all permanent slots pools are saved. When changing the shares of [check-in](../../Hence/Market/LiquidityPost.lean) with a real response of the registry or token and a payment receipt. If you refuse, the journal is restored. If the external frame has dropped a successful call, the result is checked and the next step uses the state before it.

The [General rule](../../Hence/IR/Auto/ServiceStateHistory.lean) only transmits the owner’s permanent slots between the steps. Address, code, and storage must be agreed upon at the input, and the payment balance must be placed in the word. [key-separation](../../Hence/LP/Layout.lean) permissions are required for the affected pairs. The model allows changes in external balances between steps and does not infer the fact of enrollment from the token’s response. Verification assumes the result of execution of each frame in the supported model EVM. In the report, this property is called `coverage.storageHistory`. A full classification of the reasons for the failure and sufficient gas budgets for all calls remain open.

[Certificate of entry](../../Hence/IR/Auto/ServiceAdmission.lean) checks for all 34 methods the minimum calldata length and the tolerance of non-zero `msg.value`. Extra bytes are allowed at the end. The `addLiquidity` compiler combines time control with length check. Lean verifies the condition with the first `require` of DSL and checks for both transition outcomes.

[Decoding certificate](../../Hence/IR/Auto/ServiceDecoder.lean) associates the bytecode of each of 34 inputs with types from DSL. 18 addresses methods check that the senior 96 bits are zero. If there are additional conditions between the address checks, the generator compares them with the beginning of the method in DSL. Transferring the condition through an external call is prohibited.

The `invalidCall` theorem in a generated file covers the entire call of a conventional contract if the DSL decoder rejects the calldata. For any state and budget of gas, the result would be an empty `REVERT` or an exception to a shortage of gas. In both cases, the initial state is preserved and there are no observations. Empty data is processed by `receive`. The theorem applies to code installed at an execution address outside of precompiles.

[Eight local getters](../../Hence/Market/GetterReplay.lean) is checked until the result `World.Execution.run`. For `totalSupply`, `balanceOf`, `allowance`, `factoryAddress`, `tokenAddress`, `name`, `symbol`, and `decimals`, the answer to DSL has been proved to be consistent with any gas budget, taking into account the gas shortage. The theorem assumes an installed code outside of precompiles, an open input, a correct query, a conceivable valid state, and coverage of the readable keys.

[Four Local Changes](../../Hence/Market/UpdateReplay.lean) is checked from the method input to the execution result, taking into account the cost of checking the lock. For `transfer`, `transferFrom`, and `approve`, the linker substitutes the actual instructions addresses into the general LP token certificate. For [setup](../../Hence/Market/SetupReplay.lean), both reads, zero asset address, two entries, and completion are checked. The terms include the same condition and call assumptions, as well as the separation of keys used. `LocalEffectAt` describes success with status update and log, revert and exception when writing in a static call.

[Four Quote Routes](../../Hence/IR/Auto/ServiceQuotes.lean) is derived from the disassembled methods. For each route, [certificate](../../Hence/IR/Auto/ServiceQuery.lean) connects `World.Execution.run` to `receipt` at any gas budget. The installed code outside precompiles, selector matching, token address in slot 0, and a representational ETH balance are assumed. Blocking, short argument, non-zero `msg.value` and zero sum exclude a request to the token.

To calculate the price, the real `STATICCALL token.balanceOf(self)` is checked. The first 32-byte word is used for success, even if there is other data behind it. A token failure or short response results in a revert with sufficient gas. The inspection takes into account the gas shortage at each stage. If the model does not support the execution of a child call, the result remains uncertain (`none`). Proof does not guarantee that the token has reported a true balance.

[Verification of direct exchanges](../../Hence/IR/Auto/ServiceTrades.lean) compares eight methods by type, condition, recipient, and post-reserve actions. Names and displacements can change. Methods with a common formula can set different deadlines and minimums. The compiler puts the intersection of conditions in the common block before the first external call. Other conditions are checked only by the methods where they are specified. For each method, Lean checks for branching between the length check and lock capture. Violation of the condition leads to a general revert. If successful, the recipient’s address remains on the stack, and for the purchase of tokens for a given amount of ETH, there is also a minimum output. For `receive`, the recipient is the calling address, the minimum is one.

The eight direct and eight routed trade methods also accept literal bounds on unsigned ABI arguments or `msg.value` before pricing. For example, a pool can require a minimum order and cap its size in `tokenInput`.

```hence
require deadline >= block.timestamp && sold >= 5 && sold < 99 && minEth > 0
```

The compiler can lower `sold < 99` to rejection when `sold > 98`. If the same phase also requires `sold > 0`, that condition follows from `sold >= 5` and adds no instructions. Lean checks every original inequality against the emitted bytecode. A check before `findExchange(asset)` must reject before calling the registry. Moving the same check into the transition after the lookup changes the observable calls and requires a different certificate.

The supported comparisons are `<`, `<=`, `>` and `>=` against a constant that fits one EVM word, such as `msg.value >= 2 && msg.value < 2^80`. The price input must still be provably positive. The empty-calldata path has a separate specification. To change only the named ETH inputs, keep the transition used by `receive()` unchanged. This rule does not extend to arbitrary arithmetic, typed errors or liquidity entry conditions.

[Reading the reserve](../../Hence/IR/Auto/ServiceReserve.lean) associates these points with a lock record, a token call, and a return address. During an external surveillance call, reentrancy is protected provided that the same verified code is installed at the address of the storage owner. The condition is essential in delegation. [General theorem](../../Hence/IR/Auto/ServiceInteraction.lean) outputs execution from entering the EVM frame to calling a token or a failure for an arbitrary gas budget.

[Price parameters](../../Hence/IR/Auto/ServicePriceInputs.lean) recovers after a successful token response. With a sufficient word width for the balance, the coverage of the incoming payment, the absence of ETH in the sale of tokens and a positive amount, the order of reserves, the calculation and address of the continuation or revert are checked. [Limits](../../Hence/IR/Auto/ServicePriceLimits.lean) is checked on all four payment lines before the payment or denial stack is prepared. When buying the exact amount for ETH, the excess is returned to the caller, which may differ from the token recipient. [Verification of payment](../../Hence/IR/Auto/ServicePayout.lean) associates the return of ETH with a token call, including the processing of bounces. To reverse [checks the ETH shipment](../../Hence/IR/Auto/ServicePayEth.lean) and then write off tokens through `transferFrom`. Both branches use a single ERC-20 response handler.

Each direct exchange may separately allow or reject a transaction at a marginal price. `tokens >= minTokens` and `tokens > minTokens` or the same comparisons for `eth` and `minEth` are acceptable for precise input. For the exact output, you can require `sold < maxTokens` instead of `sold <= maxTokens`. When paying for ETH, checking `require sold < msg.value` before `let refund` requires a positive return. To set a different policy for `Swap` and `Transfer`, make the modified check into a separate transition and call it from the desired method. For `receive`, the choice is independent, the minimum output is one.

[Generator](../../scripts/market_price_limits.py) maintains a general price calculation. When the checks are different, bytecode distinguishes the methods by the ABI selector, and `receive` recognizes by the blank data. [Testing in Lean](../../Hence/IR/Auto/ServiceTradeHistory.lean) associates this choice with the original method and separately checks the `receive` branch. [Anvil test](../../scripts/test_market_boundaries.py) compares the two variants of the contract with equality and on both sides of the border. He also verifies that the case did not come to the payment and the only external call was `balanceOf`.

The [Exchange through another pool](../../Hence/IR/Auto/ServiceRoutes.lean) has eight inputs. For each, addresses on the stack are checked, locking is installed, and you go to the factory or directly to the pool address checks. A separate check takes arbitrary pool address and memory after a call. It proves branching before starting to calculate the price or revert. [The Factory Call](../../Hence/IR/Auto/ServiceFind.lean) is checked with both return addresses. At a precise output, [query](../../Hence/IR/Auto/ServicePeerQuote.lean) is associated with a subsequent reading of the reserve. [Calculation of price](../../Hence/IR/Auto/ServiceRoutedPrice.lean) uses the same arithmetic functions as quotes. It takes into account the zero reserve and allows for a zero response of the neighboring pool. After calculation, the price limits specified in DSL, the amount of debit and the continuation address are checked.

The method can set its own price limits, for example `sold < maxTokens` when transferred to the recipient and `sold <= maxTokens` when exchanged for itself. [Compiler](../../backend/market.py) groups the same checks. If you need different checks after the general calculation, it uses the original selector. [Certificate generator](../../scripts/market_routes.py) checks in Lean each transition from the calculation of the price to the corresponding method limitations. If the restrictions are the same, there is no additional choice in bytecode.

When exchanged through another pool, you can add a constant threshold to the user limit, such as `eth >= minEth && eth >= 2`. When the shares are redeemed, both results can be limited to the expression `eth >= 256 && tokens < 258`. The constant must be placed in `uint256`. Within a single block of checks, the compiler selects the most stringent limit on each result and parameter. So, `tokens < 258 && tokens <= 260` is reduced to `tokens <= 257`. Comparison with the user’s argument is maintained separately. Lean reads the boundaries of bytecode and checks for the matching of success and failure conditions with all the original limitations. [Repayment test](../../scripts/test_market_lp_limits.py) checks the values from 255 to 258 and if it fails, it makes sure that the pool has only read the reserve.

[Debit of tokens](../../Hence/IR/Auto/ServiceCharge.lean) associates the `transferFrom` call with a continuation on the saved stack. Only a successful call with an `true` response and sufficient remaining gas transfers control to the next operation. [Payment to the neighbouring pool](../../Hence/IR/Auto/ServicePeerPayment.lean) is tested in both directions. The proof takes into account a revert, an incomplete response and an unsupported nested call. [Completion of purchase](../../Hence/IR/Auto/ServiceCompletion.lean) connects the event parameters to DSL and checks for the release of the lock and return of the result.

The [Checked.dispatch](../../Hence/IR/Auto/ServiceDispatch.lean) field maps the role table to a complete list of inputs from DSL by name, canonical signature, and types. For an arbitrary calldata, it highlights a decoder failure, an empty call, or a single role with arguments and a path from an open dispatcher to the address of that role. If the data is incorrect, `entry.rollback` is responsible for the revert. If the selector matches, the conditions of the method itself can still lead to failure.

[Checked.safety](../../Hence/IR/Auto/ServiceRefusal.lean) associates the failure of an incorrect ABI or non-zero payment into a non-payment method with an empty DSL error. For any amount of gas, the execution gives an empty revert or an exception in case of a lack of gas. After the failure, the state and the journal match with the state at entry to the frame. For a busy lock, the revert was separately checked before reading the selector. [The revert rule](../../Hence/IR/Auto/Rollback.lean) also covers completed child resources. It requires that the execution model returns the result. This rule alone does not establish the reason for revert and does not cover unsupported instructions.

[Checked.earlyFailures](../../Hence/IR/Auto/ServiceEarly.lean) verifies the failure if the initial requirements are violated. For each signature, the verifier takes a list from the same certificate that proved the path in bytecode. It checks for each requirement in the source body before the first effect action, conditional action, branch selection, or typed error. Therefore, joint checks and reshuffles are allowed. Violation of any such requirement results in an empty DSL error. On the EVM side, reverts, no external calls and gas-adjusted results are checked. The list of requirements for each method is available in JSON in the coverage.earlyRequirements field.

For four quotations, [Checked.quotes.observed](../../Hence/IR/Auto/ServiceReserveResult.lean) recovers the external request, response, and value from the successful execution. With the agreed addresses and balances, executing the DSL method with this answer yields the same result. The `Checked.reserve.resume` field for direct exchanges associates reading the reserve under lock with continuing with the same token response.

In [general](../../Hence/Market/Replay.lean), each ABI method gets exactly one role. All parts use one source code, one bytecode image, and agreed transition addresses. ETH reception is checked separately. A report with the `market-linked-slices` validation area lists the dependencies on native Lean computing. For eight direct exchanges and ETH receptions, the `Checked.swap` field associates the input with the [post-calculation](../../Hence/IR/Auto/ServiceSettlement.lean) response. It is assumed that the choice of the method by selector or empty data, a verified image at the address of the owner of the state outside the precompiles, the address of the token in slot 0 and a imaginable balance with the credited payment. The cost of entry is determined by the existence of a common amount of gas for a given route. The responses of external contracts are taken from the execution model. An unsupported nested call leaves an `none` result. For accepted input, [Agrees](../../Hence/IR/Auto/ServiceTradeEntry.lean) matches price, limits, and payout choices with the DSL model for any reserve and response list.

For eight direct exchanges and `receive`, `Checked.swap` also contains [rule of revert after reserve request](../../Hence/IR/Auto/ServiceTradeRefusal.lean). When entering a free pool in the recording mode and the token call completed, the rule checks for an unsuitable answer, arithmetic error and limit violation. It connects the original action to the same child frame, calculates the cost of failure and proves the revert of the parent frame. [Test on local EVM](../../scripts/test_market_denial.py) compares the failure site, the `balanceOf` call, and the storage roots on three source code variants.

For every successful direct exchange, [Certificate.deliver](../../Hence/IR/Auto/ServiceTradeResult.lean) uses the same `balanceOf` response that the code calculated the price. Lean matches the calls and actual responses of the child frames with `Trade.priced` and checks the event, the return bytes, the immutability of the pool storage at the payout stage and the removal of the lock. [Reduced.execute](../../Hence/IR/Auto/ServiceTradeHistory.lean) then links the same responses, calls, and results to `Program.admits` for the action translated from the source. The terms include a valid initial state, zero service fields, and matching the token address. Payment procedure is checked for return of delivery. A request to a token with an `true` response by itself does not guarantee the transfer of funds. It needs the properties of the token implementation.

On a successful direct exchange, [propeller](../../Hence/IR/Auto/ServiceSuccess.lean) recovers from EVM’s launch the actual reserve reading under lock. The word from the token response is used both in the price formula and in the continuation with the same call result. For eight routes through the second pool, [Checked.routedPricing](../../Hence/IR/Auto/ServiceRouteReserve.lean) links the price to orderly observations, including turning to the factory and quoting a nearby exchange when they are needed. There are no economic guarantees for the responses of external contracts themselves.

For eight exchanges through the second pool, the `Checked.routedSwap` field links input, [pooling](../../Hence/IR/Auto/ServiceRouteResolution.lean), price, [pooling](../../Hence/IR/Auto/ServiceRouteSettlement.lean), and execution result. To search through the factory, its address in the corresponding slot is additionally required. One cost function is used for all calls of a given route. The [`Checked.routedSource`](../../Hence/IR/Auto/ServiceRouteSource.lean) field reconstructs the corresponding method, arguments, and price operands from the source text. For successful tests, [rule](../../Hence/IR/Auto/ServiceRoutePrefix.lean) reduces the DSL method to a continuation of the calculation with a blank history or with a single response of the factory. The compiler proves the admissibility of argument indexes in each route checks. [Relationship to execution](../../Hence/IR/Auto/ServiceRouteHistory.lean) checks the address of the factory, the parameters and the result of the actual static query before calculating the price. Enclosed calls are included in the same observation.

For each successful route, [`Checked.routedResult`](../../Hence/Market/Replay.lean) additionally checks [starting-up](../../Hence/IR/Auto/ServiceRouteModel.lean) through `Program.admits`. From one execution are taken the response of the factory when searching, the quotation of the second pool at a given output, the balance of the token and the answers to both payments. Price restrictions, order of calls, event, returned bytes, unblocking and pool status are checked. An acceptable initial state of DSL with the same token addresses is required when searching for a factory. For a counterparty with one ABI, the response to the call is checked. The transfer of money by the counterparty requires additional guarantees. The proof covers a successful call, and the overall verification of the bounces and call sequences of the modified contract remains open.

[Adding and withdrawing liquidity inputs](../../Hence/IR/Auto/ServiceLiquidityEntry.lean) is checked to one of the three locking points. The generator extracts from the code branch checks and takes into account the warming up of readable slots. The [`Checked.lpResolution`](../../Hence/IR/Auto/ServiceLiquidityResolution.lean) field associates the input to the method with the continuation on a particular execution frame. It takes into account the lack of gas, static call and busy lock.

For [first-issue shares](../../Hence/IR/Auto/ServiceFirstIssue.lean), the `Checked.firstIssue` field covers execution from lock capture to response. It includes a request to the registry, a record of the offer and balance, a call to the token and two events. [`Checked.liquidityRun.execution`](../../Hence/IR/Auto/ServiceLiquidityExecution.lean) relates both external methods to the result of the first release, replenishment or withdrawal from the start of execution. The statement refers to a single call. It assumes the permissible state of DSL, its presentation in the store, the match of the code and selector, a imaginable balance taking into account the incoming payment. The success of external calls is not expected.

For a running pool, [share-check](../../Hence/IR/Auto/ServiceProportion.lean) associates the reserve request and two return points with a common proportion code. It checks the order of the operands, rounding, overflow of intermediates, and the transition to DSL restrictions or rejection. When added, it is required that the balance of the contract cover the incoming payment. In [reissue](../../Hence/IR/Auto/ServiceMoreIssue.lean), the `moreIssue` field connects the reading of the reserve with the calculation, limitations, recording, and result of the payment. Before calling the token, the conformance of the new balance and the model proposal is checked, provided that the initial state is correct and the storage is presented. The behavior of a token is determined by the execution of its code. From the token collection point, [share-check](../../Hence/IR/Auto/ServiceReceipt.lean) connects the token response to two events and a return. When removed, the [`redemption`](../../Hence/IR/Auto/ServiceRedemption.lean) field associates lock capture with reading the reserve, checking the minimums, the owner's share balance, and two payouts. Debit of shares becomes final only after successful completion. The [payout](../../Hence/IR/Auto/ServiceLiquidityPay.lean) attachment begins with the sending of ETH and includes the transfer of tokens, both log entries, the unblocking and the return of two amounts. For each of these regions, the input conditions specified in the theorems apply. For modified texts, this is a partial test. The full result of the `Market.delivery` above refers to the reference build.

For a direct successful call to an already created pool, [`Checked.liquidityRun.success`](../../Hence/IR/Auto/ServiceLiquidityHistory.lean) links the input to the actual reserve request, lock and response of the token. The amount received is transferred to the calculation of the issue or redemption in the same execution. Then, payments, events, removal of the block and the status of the shares are checked. At the first release, instead of reading the reserve, a separate rule is used to request the registry.

For an already created pool, [Checked.lpResult](../../Hence/IR/Auto/ServiceLPResult.lean) provides rules for `add` and `remove`. From the confirmed response to the reserve reading and the successful calculation, they derive the amounts, restrictions from DSL, payments and two events in issue, and the retention of invariant shares. The application of these rules requires a relationship between the state of the storage and the model.

For `--output`, choose a new name. Next to `Settlement.lean`, `Settlement.lean.trust.json` will appear with the dependencies of the final theorem, including the statements verified through `native_decide`.

```sh
python3 -B scripts/market_replay.py examples/historical/ExchangeActions.hence --output .work/Settlement.lean
python3 -B scripts/test_market_replay.py
python3 -B scripts/test_market_routes.py
python3 -B scripts/test_market_trades.py
python3 -B scripts/test_market_trade.py --anvil
python3 -B scripts/test_market_word_bounds.py --anvil
python3 -B scripts/test_market_boundaries.py --anvil
python3 -B scripts/test_market_trade_entry.py
python3 -B scripts/test_market_first_issue.py
python3 -B scripts/test_market_price_inputs.py
python3 -B scripts/test_market_price_limits.py
python3 -B scripts/test_market_lp_limits.py --anvil
```

### Verification of the modified assembly by independent source

[Checker](../../scripts/verify_market_entry.py) accepts a catalog with three sources. The `LiquidityToken.hence` and `Exchange.hence` base is fixed. In the `ExchangeActions.hence` extension, you can change the supported terms, names, and order of methods. The new directory will have these three files, `abi.json`, `creation.hex` and `runtime.hex`. Re-checking compares them with the specified source and local rebuild.

```sh
mkdir -p .work
python3 -B scripts/verify_market_entry.py examples/historical .work/Entry --export > .work/build.json
python3 -B scripts/verify_market_entry.py examples/historical .work/Entry > .work/recheck.json
cmp .work/build.json .work/recheck.json
```

Both runs regenerate the proof locally. The `Expected` module specifies the target on specific bytes and builds the ABI according to the specification. The `Certificate` and `Request` modules link the proof to it. All three are tested with `--trust=0` and retested with `leanchecker`. The JSON report contains the verification area, file hashes, cost of creation, and a list of trusted statements. Comparison with rebuild reveals discrepancies even outside the formally inspected areas, but does not prove the correctness of these areas. A separate `verify_market.py` command is used to fully verify the reference assembly.

To see the coverage of a particular build, run `jq '.coverage' .work/recheck.json`. Signatures in `checkedFields` are read from the role table used in `Request.delivered`. The verifier checks them against ABI from an independent specification, including the types of arguments. [Boundaries of statements](../../scripts/hence.md#multi-file-protocols) is listed separately from the list of methods.

## Separate image with 16 methods

There's no pool replenishment, no share redemption, no exchanges. When you create, the share output is zero. Non-zero-output performances can be analyzed from an arbitrary imaginable initial state.

* [Exchange.runtime](../../Hence/Exchange/Runtime.lean) starts with a specific code and input frame. Each sequence of bytes allows for a single classification or failure. The call value, length and canonical representation of addresses are checked. Tail after static arguments is acceptable.
* [Exchange.Matches.progress](../../Hence/Exchange/Retention.lean) gives the next step or indicates an unavailable external read execution. [Known.available](../../Hence/Exchange/Progress.lean) excludes the second branch for a normal address without a code and for a specific verified ERC-20 with an achievable state and a corresponding balance cell. Then `Matches.total` gives the result for any gas, including the exception for lack of gas.
* [Exchange.lifetime](../../Hence/Exchange/History.lean) associates creation with any end-record of supported executions. Each pair of states is checked and invariants are saved. With the revert of the caller frame, the previous state is retained. The theorem takes into account repeated entries into history with other ETH balances, surroundings, and a set of heated keys.

In `Recorded`, the owner’s current storage is transferred between the frames. Prerequisites describe the code address outside of precompilations, byte matching, word balance, and separation of physical keys for the plurality of allowances used. An arbitrary external contract can push execution beyond the boundaries of the implemented EVM semantics. In this case, `none` cannot be considered a revert. The theorem does not establish the history of the rest of the world from a single history of Exchange.

### Verification of modified quotations

[Certificate generator](../../scripts/quote_replay.py) works with the source file on 16 methods. He re-receives the ABI table and the proof of paths to the general reserve request. [Target Lean](../../Hence/IR/Auto/QuoteReplay.lean) links source, selectors, minimum argument sizes, and actual code. Branches of unknown selector, non-zero ETH, short request and zero sum for quotations are checked. For the `balanceOf(self)` request and the response processing unit, instructions, reserve order and transitions to verified price formulas are checked. `native_decide` is being used.

This separate verification of changes does not prove the behavior of the subsidiary contract or the complete history of the modified exchanger. For reference bytes, use `Exchange.lifetime`. [Test](../../scripts/test_market_surface.py) changes the order of declarations and the assignment of four names. It also requires a revert if the source, external call selector or price formula address does not match.

```sh
python3 -B scripts/quote_replay.py examples/historical/Exchange.hence --output .work/Quoted.lean
python3 -B scripts/test_market_surface.py --linked
python3 -B scripts/test_market_segments.py --linked
```

### Reproduction for 16 methods

```sh
lake build Hence.Exchange.History
python3 -B backend/exchange.py --check
python3 -B bench/v1_exchange.py --check
```

[Measurements and differences from Vyper](../../bench/results/v1-exchange/README.md) separates compatible transactions from decoder checks. In a series with non-zero lobes, the stand sets the state directly. The price of deploying contracts of different functionality does not characterize the compiler’s winnings.

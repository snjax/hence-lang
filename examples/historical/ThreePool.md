# Curve 3pool

[Public.hence](../../Hence/DSL/ThreePool/Public.hence) defines the 38 entry points and 11 events in ABI order. Fourteen views read fields and seven call typed library functions. The 17 actions cover trading, liquidity, fees, ownership, amplification and emergency controls. Extra methods declared in `ThreePool.hence` follow the shared methods. The [elaborator](../../Hence/DSL/ThreePool/Contract.lean) checks event argument types, vector dimensions and the allowed calls for each action.

To change the pool, copy its two DSL files into an empty directory. For example, change the LP fee factor from `3/8` to `301/800` and rename the fee getter. Run these commands from the checkout. With an npm installation, run `hence examples` first and copy the files from `examples/historical/three-pool` instead.

```sh
mkdir MyPool
sed 's/view fee()/view feeRate()/' Hence/DSL/ThreePool/Public.hence > MyPool/Public.hence
sed 's/fee \* 3 \/ 8/fee * 301 \/ 800/' Hence/DSL/ThreePool/ThreePool.hence > MyPool/ThreePool.hence
hence explain MyPool --engine three-pool-linked
hence build MyPool Delivery --engine three-pool-linked --trust native
hence verify MyPool Delivery --engine three-pool-linked --trust native
```

Check that `feeRate` appears in the method list and `lpRate` uses the new fraction. Verification binds the selected source to the delivered bytes. The linked model assumes the stated assets, LP code and storage representation. The historical receipts apply to the original pool.

A declaration determines the signature, argument checks and return type. The [constructor](../../Hence/DSL/ThreePool/State.lean) initializes the reserves and pending changes to zero.

The [swap math](../../Hence/DSL/ThreePool/Math.lean) and [liquidity rules](../../Hence/DSL/ThreePool/Liquidity.lean) specify where to check bounds and round integer quotients. For the third asset, a deposit credits the measured change in the token balance. Proportional withdrawals remain available while the pool is paused.

The shared swap distinguishes the requested deposit from the amount the pool receives.

```text
external exchange(i: Int@int128, j: Int@int128, dx: UInt, minimum: UInt) {
  require killed == false
  require i != j
  let amp = currentAmp()
  let received = collect(i, dx)
  let (dy, admin) = price(amp, i, j, received)
  require dy >= minimum else "Exchange resulted in fewer coins than expected"
  balances[i] += received
  balances[j] = balances[j] - dy - admin
  pay(j, dy)
  emit TokenExchange(msg.sender, i, dx, j, dy)
}
```

For example, if a trader sends 100 units of the third coin and the pool receives 99, the price and reserve increase use 99. The event records the requested 100. A decrease in the measured balance fails checked subtraction.

The [indexed action parser](../../Hence/DSL/Fixed/IndexedAction.lean) checks the two signed indices against the size of the declared reserve array. Each right-hand side reads the reserves at entry. Two writes to the same array require a prior guard proving that their keys differ. A repeated key or a missing guard is a source error. The action can call only the typed operations of the imported model. The shared model also uses this rule for `remove_liquidity_one_coin`, where it deducts both the payout and the admin share from one reserve.

Use `require dy >= minimum` to accept a payout equal to the minimum. With `require dy > minimum`, a payout of 100 succeeds at a minimum of 99 and reverts at 100 with the declared error. Choose the comparison independently for `exchange` and `remove_liquidity_one_coin`. The compiler compares the final payout directly. For a strict bound at the largest `uint256` value, this preserves the declared error without computing `minimum + 1`.

### Offer both swap limits

To keep the original swap and add a second one, copy the `exchange` declaration in `Public.hence` and change these two lines in the copy.

```diff
- external exchange(i: Int@int128, j: Int@int128, dx: UInt, minimum: UInt) {
+ external exchange_strict(i: Int@int128, j: Int@int128, minimum: UInt, dx: UInt) {
-   require dy >= minimum else "Exchange resulted in fewer coins than expected"
+   require dy > minimum else "Strict output limit"
```

For an input of 120 and an exact payout of 100, `exchange(0, 1, 120, 100)` succeeds. From the same starting state, `exchange_strict(0, 1, 100, 120)` reverts and `exchange_strict(0, 1, 99, 120)` succeeds. Each method uses the same pricing and payment helpers. Its selector, argument order, limit and error come from its own declaration.

The [two-swap test](../../scripts/test_three_pool_exchanges.py) adds the second method, checks both methods in Lean and rejects a missing or reordered bytecode trace. Run `python3 -B scripts/test_three_pool_exchanges.py --linked --anvil` to include the linked proof and exercise both methods in all six directions on the pinned Cancun node.

## Withdraw a share of every reserve

A holder of 10 out of 100 shares can withdraw 10, 20 and 30 units from reserves of 105, 200 and 301. Each payout rounds down independently. Asking for 11 units of the first coin reverts the entire withdrawal.

```text
external remove_liquidity(shares: UInt, minima: UInt[3]) {
  let supply = totalSupply()
  let amounts = each i in coins {
    let n = mulDiv(balances[i], shares, supply)
    require n >= minima[i] else "Withdrawal resulted in fewer coins than expected"
    require n <= balances[i]
    pay(i, n)
    return n
  }
  let remaining = balances - amounts
  redeem(shares)
  let total = supply - shares
  balances = remaining
  emit RemoveLiquidity(msg.sender, amounts, zeros, total)
}
```

`each` traverses the fixed set of coins and collects one checked amount per coin. The resulting vector determines the reserve changes and the event payload. A failed payment or burn rolls back the earlier payments. The compiler rejects a vector expression whose expansion would exceed 2,048 continuations.

## Estimate a deposit

For a deposit estimate, the caller supplies the three asset amounts and a flag that selects a deposit or withdrawal.

```text
external view calc_token_amount(amounts: UInt[3], deposit: bool) = liquidityQuote(amounts, deposit)
```

The ABI signature is `calc_token_amount(uint256[3],bool)`. The array is one argument, so the call to `liquidityQuote` takes two arguments. The three amounts occupy the first three words after the selector. The flag occupies the fourth. Changing the array length or swapping the arguments fails the library signature check. The same syntax supports one fixed dimension on `UInt@uint256`, `Int@int128`, `address` and `bool`.

The public module specializes one library function for two ABI entries.

```text
external view get_dy(i: Int@int128, j: Int@int128, dx: UInt) = quote(i, j, dx, false)
external view get_dy_underlying(i: Int@int128, j: Int@int128, dx: UInt) = quote(i, j, dx, true)
```

Both accept exactly three arguments. The last Boolean in each expression selects the conversion rule at compile time. The [pricing library](../../Hence/DSL/ThreePool/Assets.lean) decodes the signed indices, checks the coin bounds and reads the current amplification factor using the frame timestamp. Negative indices, indices above 2 and equal indices revert. The compiler checks the parameter types and order before applying the constants. The verifier binds both definitions to the approved module bytes. This import is part of the shared model. User extensions currently expose only the fields and transitions documented below.

The pool model declares three assets. These two lines expose each asset address and its reserve.

```text
external view coins(i: UInt) = coins[i]
external view balances(i: UInt) = balances[i]
```

Each getter accepts a single `uint256` index. The model supplies the bounds and the result type. Indices 0 through 2 return an `address` or a `uint256`, respectively. Larger indices revert. To add an alias with an explicit ABI type, write `external view reserve(k: UInt@uint256) = balances[k]` in the importing contract. This exposes a read of the same state without adding storage.

## Withdraw or donate the surplus

`adminBalance(i)` reads the token balance of the pool and subtracts the recorded reserve. The subtraction is checked. A deficit cannot silently turn into a zero fee.

```text
external withdraw_admin_fees() {
  require msg.sender == owner
  for i in coins {
    let amount = adminBalance(i)
    if amount > 0 { pay(i, amount) }
  }
}

external donate_admin_fees() {
  require msg.sender == owner
  for i in coins { balances[i] = funds(i) }
}
```

The index follows the declared order of the collection, starting at zero. A withdrawal sends each positive difference to the caller and keeps the recorded reserves unchanged. A donation reads all three token balances and replaces the reserves together. It can also record a deficit. A failed read or payment reverts the entire operation, including earlier payments.

The module explicitly supplies the indexed reads, payments and writable columns. The compiler rejects a different index in a payment, a mismatched column length or a write to the asset addresses. A project importing the pool only gets the indexed getters. These two bounded forms do not enable arbitrary loops or external calls.

## Schedule and apply a change

The shared module specifies both stages of a fee change.

```text
external commit_new_fee(rate: UInt, admin: UInt) {
  require msg.sender == owner && feeDeadline == 0
  require rate <= maxFee && admin <= maxAdminFee
  let deadline = block.timestamp + adminDelay
  feeDeadline = deadline
  futureFee = rate
  futureAdminFee = admin
  emit CommitNewFee(deadline, rate, admin)
}

external apply_new_fee() {
  require msg.sender == owner && feeDeadline > 0 && feeDeadline <= block.timestamp
  feeDeadline = 0
  fee = futureFee
  adminFee = futureAdminFee
  emit NewFee(futureFee, futureAdminFee)
}
```

The owner can queue one proposal at a time. Both limits are inclusive. If the deadline overflows, the call reverts without changing any field or emitting a log. The owner can apply the proposal at the exact deadline or later. Clearing the deadline prevents a second application.

All assignments and event arguments read the state at entry. The compiler can rearrange checks if it preserves the complete outcome, including revert data and logs. The same rules apply to ownership changes. Only the current owner can activate the pending owner.

The shared module can write the pending and active values. The importing project can read these fields, cancel or extend deadlines and set the pause flag. Importing the module gives no additional write access.

## Change the fee or expose a field

The [fee rule](ThreePool.hence) applies to deposits and imbalanced withdrawals. You can also add views to the same file. This [example](ThreePoolViews.hence) keeps the base rate and exposes three more fields.

```text
contract ThreePool {
  checked lpRate(fee: UInt) = fee * 3 / 8
  external view deadline() = killDeadline
  external view lp() = token
  external view paused() = killed
}
```

```sh
src=examples/historical/ThreePoolViews.hence
hence explain "$src" --engine three-pool-linked
hence build "$src" .work/Views --engine three-pool-linked --trust native
hence verify "$src" .work/Views --engine three-pool-linked --trust native
```

The 41-method ABI now includes `deadline() → uint256`, `lp() → address` and `paused() → bool`. Each reads the selected field. For instance, `deadline()` returns the deployment timestamp plus 60 days. The getter declarations contain no slot numbers. The compiler derives the reads from the layout. The verifier checks the entire ordered method list against the approved source, including each getter body.

## Pause and resume

The shared module defines the two pause controls.

```text
external kill_me() {
  require msg.sender == owner
  require block.timestamp < killDeadline
  killed = true
}

external unkill_me() {
  require msg.sender == owner
  killed = false
}
```

The owner can pause the pool strictly before the deadline and resume it at any time. Each call changes only the pause bit and emits no events. A custom action takes no arguments, checks the sender against an address field and assigns a boolean literal to `killed`. The optional time check compares `block.timestamp` with a `UInt` field using `<`. Choosing a different authority or deadline changes the pool's access policy.

## Cancel a pending proposal

The imported pool already provides both cancellations. Here is the fee cancellation from [Public.hence](../../Hence/DSL/ThreePool/Public.hence).

```text
external revert_new_parameters() {
  require msg.sender == owner
  feeDeadline = 0
}
```

Only the owner can cancel. A successful call clears the deadline, even if it was already zero. It leaves the proposed fee and the ownership deadline unchanged. The ABI exposes no arguments. The sender comes from the current call.

A new action in your pool file can use this form with a fresh method name. Compare the sender with an address field and assign zero to either `feeDeadline` or `ownerDeadline`. Exposing a getter never grants permission to write its field. For a postponement use the guarded increment below.

Every package contains the shared `Public.hence` and the selected `ThreePool.hence`. The verifier checks the declarations and their bodies against the exact source bytes. Changing the shared module requires a local rebuild. Custom actions can be added directly to `ThreePool.hence`.

## Postpone a pending proposal

[ThreePoolActions.hence](ThreePoolActions.hence) adds two writes and a getter to the original 38 methods. The owner can postpone a fee change or a transfer of ownership. Only the second operation limits the extension to one day per call.

```text
external defer_owner(extra: UInt) {
  require msg.sender == owner
  require ownerDeadline > 0
  require extra > 0
  require extra <= 86400
  ownerDeadline += extra
}
```

All expressions refer to the state on entry. The other method uses `emit FeePostponed(feeDeadline + delay, delay)` to put the resulting deadline in an indexed topic and the increment in the data. A reverted call keeps the previous state and emits nothing. For instance, a deadline of 100 and a delay of 60 produce the topic 160 and data 60. The pool rejects activation at 100 and allows it at 160.

The extension accepts one positive checked increment of `feeDeadline` or `ownerDeadline` guarded by a sender comparison to an address field and an active proposal. Choose the address field carefully. The example explicitly requires the current owner. A literal upper bound and one event with the above argument order are optional. A getter does not grant write access. The historic model stores deadlines in one word, so an increment beyond the largest representable deadline reverts. The certificate checks the guard, resulting state and event along with the ABI.

```sh
src=examples/historical/ThreePoolActions.hence
hence build "$src" .work/Actions --engine three-pool-linked --trust native
python3 -B scripts/test_three_pool_views.py .work/Actions --actions --history .work/ActionsHistory
hence verify "$src" .work/Actions --engine three-pool-linked --trust native --replay .work/ActionsHistory --cover
```

The middle command needs the checkout and pinned Anvil. It deploys the pool and its four dependencies, exercises each entry point and checks the deadlines, unauthorized callers, overflow, event encoding and rollback. The final command verifies coverage for that journal. Coverage by itself makes no claim about other call sequences.

## Change the fee denominator

[ThreePoolCharge.hence](ThreePoolCharge.hence) halves the effective swap rate and the admin fraction for the same stored fee values. The optional second rule sets the units for both.

```text
contract ThreePool {
  checked lpRate(fee: UInt) = fee * 3 / 8
  checked charge(amount: UInt, rate: UInt) = amount * rate / 20000000000
}
```

The default divisor is 10,000,000,000. The two arguments can appear in either order in the product. The divisor must be a positive checked constant expression. The verifier checks the order of operations, including multiplication overflow. Moving division ahead of multiplication changes rounding and fails validation.

Each quote applies `charge` after conversion to output coin units. An exchange applies it before conversion and then computes the admin share of that fee. For example, on a fresh balanced pool with 500,000 of each coin, a trade of 1,000 of coin 0 plus 11 base units into coin 1 quotes 999,799,001 and pays 999,799,000 base units. The admin receives a claim on 49,999. The same rule also prices liquidity imbalances after `lpRate` selects the rate.

```sh
src=examples/historical/ThreePoolCharge.hence
hence build "$src" .work/Charge --engine three-pool-linked --trust native
hence verify "$src" .work/Charge --engine three-pool-linked --trust native
python3 -B scripts/test_three_pool_views.py --charge .work/Charge
```

The checkout test uses the pinned Anvil node and benchmark constructor values. It checks both quotes, the minimum payout, rollback, actual token transfers, reserves and admin accrual in all six directions.

## Round fees up

[ThreePoolCeil.hence](ThreePoolCeil.hence) keeps the same denominator and rounds every charge up, including the admin share and the charge on liquidity imbalances.

```hence
contract ThreePool {
  checked lpRate(fee: UInt) = fee * 3 / 8
  checked charge(amount: UInt, rate: UInt) = (amount * rate + 19999999999) / 20000000000
}
```

For a divisor `d`, the compiler accepts a constant offset from `0` through `d - 1`. This keeps the charge on a zero amount at zero. An offset of `d / 2` rounds to nearest with ties up. An offset of `d - 1` rounds up. At rate 4,000,000 the example charges one unit on 5,000 and two units on 5,001. Both multiplication and addition revert on overflow. A zero offset emits the original floor division with no extra instructions.

```sh
src=examples/historical/ThreePoolCeil.hence
hence build "$src" .work/Ceil --engine three-pool-linked --trust native
hence verify "$src" .work/Ceil --engine three-pool-linked --trust native
python3 -B scripts/test_three_pool_views.py --ceil .work/Ceil
```

## Change the swap rounding rule

In the original pool, each swap leaves one unit of normalized reserves in the pool. [ThreePoolOutput.hence](ThreePoolOutput.hence) retains one basis point of the reserve difference, rounded up.

```hence
contract ThreePool {
  checked lpRate(fee: UInt) = fee * 3 / 8
  checked swapOutput(delta: UInt) = delta - (delta + 9999) / 10000
}
```

Here `delta` is the normalized output reserve before the trade minus the reserve returned by the solver. A difference of 10,000 pays 9,999 before fees. A difference of 10,001 still pays 9,999. Both quotes and settlement apply the same rule before conversion or fees. They retain the historical order of those last two operations. Single-coin withdrawals use a separate formula.

Write `swapOutput` after `lpRate` and the optional `charge`. It can return its argument or subtract a checked expression from it. Divisors must fold to positive constants. This profile uses checked arithmetic. If the addition overflows or the subtraction underflows, evaluation fails. The verifier binds the rule to the supplied source bytes and checks that the resulting function agrees on both defined and undefined inputs and never pays more than the difference. This bound alone does not establish fair pricing.

```sh
src=examples/historical/ThreePoolOutput.hence
hence build "$src" .work/Adjusted --engine three-pool-linked --trust native
python3 -B scripts/test_three_pool_views.py --output .work/Adjusted --history .work/OutputHistory
hence verify "$src" .work/Adjusted --engine three-pool-linked --trust native --replay .work/OutputHistory
```

On a checkout with the pinned Anvil, the test computes the deduction independently by ceiling division. It checks that both quotes and the payment differ from the original rule in all six directions, that raising the minimum by one causes rollback, and that balances and admin fees match the model.

## Change reserve units

[ThreePoolUnits.hence](ThreePoolUnits.hence) sets both secondary assets to eight decimal places. Coin 0 always has 18. The pool holds and pays native units. For the invariant it multiplies coins 1 and 2 by `10^(18 - pairedDecimals)`. An eight-decimal token amount of 100,000,000 therefore contributes the same normalized reserve as 10¹⁸ units of coin 0.

```text
contract ThreePool {
  const pairedDecimals = 8

  checked lpRate(fee: UInt) = fee * 3 / 8
}
```

The default is 6. Lean accepts a checked constant expression from 0 through 18 and binds the reserve multipliers to the approved source. This is a denomination assumption about the assets. The pool never reads an ERC-20 metadata string or calls `decimals()` to infer it. Assigning the wrong denomination changes the economics.

```sh
src=examples/historical/ThreePoolUnits.hence
hence build "$src" .work/Eight --engine three-pool-linked --trust native
python3 -B scripts/test_three_pool_views.py --units .work/Eight --history .work/Trades
hence verify "$src" .work/Eight --engine three-pool-linked --trust native --replay .work/Trades
```

Use fresh output paths in a checkout with the pinned Anvil. The test checks the initial LP price, both quote methods, actual receipts and rollback on every route, then redeems LP shares separately for each asset. Each successful swap accepts a minimum of one base unit. A bad conversion can pass both quote checks yet pay only a fraction of the quoted amount. The test measures wallet and pool deltas against an independent calculation.

The last command binds the five deployments and those transactions to the verified model. For the fee example, use `--charge` in place of `--units` with the corresponding source and package. A recorded history covers the calls in that history.

## Set limits on proposals

In [ThreePoolPolicy.hence](ThreePoolPolicy.hence) the owner can propose a swap fee up to 0.03% and an admin share up to 70% of the fee. The owner must wait two days before applying a fee change or transferring ownership.

```text
contract ThreePool {
  const maxFee = 3000000
  const maxAdminFee = 7000000000
  const adminDelay = 2 * 86400

  checked lpRate(fee: UInt) = fee * 3 / 8
}
```

Both caps are inclusive numerators over the divisor in `charge` (10⁻¹⁰ units by default). When lowering the divisor, also lower any cap that would exceed it. They apply to `commit_new_fee`. The constructor takes its initial fees independently, so an existing rate may exceed a new cap. The first valid application time is the proposal timestamp plus `adminDelay` seconds. Omitting a constant keeps its default.

| Constant | Default | Accepted values |
| --- | ---: | --- |
| `maxFee` | 5,000,000,000 | 0 through the divisor |
| `maxAdminFee` | 10,000,000,000 | 0 through the divisor |
| `adminDelay` | 259,200 | Positive checked integer |

```sh
src=examples/historical/ThreePoolPolicy.hence
hence explain "$src" --engine three-pool-linked
hence build "$src" .work/Policy --engine three-pool-linked --trust native
hence verify "$src" .work/Policy --engine three-pool-linked --trust native
python3 -B scripts/test_three_pool_views.py --policy .work/Policy
```

The last command uses the checkout and pinned Anvil. It tries both caps plus one, queues both caps exactly, then tests both actions one second before their deadlines and at the deadlines. The ABI stays at 38 methods. Lean parses the approved bytes again and checks all three parameters against the model used in the bytecode proof.

The file extends a local model. It accepts the optional denomination and three proposal constants, the required `lpRate` rule, an optional `charge` rule, up to 16 event declarations and up to 16 additional methods on [declared scalar fields](../../Hence/DSL/ThreePool/Contract.lean). Adding a new kind of swap or an arbitrary computed view still requires extending the compiler. See the [CLI guide](../../scripts/hence.md#verification-of-formulas-and-external-contracts) for the formula grammar.

## What the certificate covers

Start with the five constructors. [Launch.Supports](../../Hence/ThreePool/Launch.lean) checks both the submitted launch and a rule for any installation that passes the same checks. You can deploy the three coins in a different order. The pool constructor determines which address plays each role. Lean checks each peer image, its initial state and any specified creation fees. Addresses are supplied as inputs. The [launch tests](../../tests/ThreePoolLaunch.lean) include a different coin creator, duplicate targets, a mismatched LP address and insufficient gas funding.

The [journal certificate](../../Hence/IR/Auto/Batch/JournalWhole.lean) connects deployment, calls and the final state of all five contracts for the selected requests. After the issuer handoff, `AfterSetup` gives joint execution or identifies distinct keys that share a slot. The [address book certificate](../../Hence/IR/Auto/Batch/JournalBook.lean) checks every ordered pair in a finite set in advance. It rules out the collision alternative for histories within that set, including previously unused pairs. See the [coverage conditions](../../scripts/hence.md) for the exact restrictions on calls, payments and gas.

`ThreePool.lifetime` automatically follows [`Batch.Isolation`](../../Hence/IR/Auto/Batch/Isolation.lean) for `ThreePool.init`, `ThreePool.code` and headers of all pool methods. After successful creation of precompilations in each executed model series of direct calls, reentrancy is blocked when recording. External reads without blocking see the state at the method input and allow only static nested calls. The same goes for the backlog of calls. This conclusion does not require assumptions about the behavior of the coins. The ability to perform the entire series is checked separately.

This example uses [specialized generator](../../backend/three_pool.py) for a full table of 38 methods and reused IR checks. The `hence.py build --engine auto` command compiles scalar contracts and does not collect the entire pool from its description. The short `--trusted --compiler-only` release doesn't test this image. To check the coverage of methods and the relationship of the model to the layout, you can run [team-block](#reproduction) without starting Anvil.

Formulas for iterations [D](../checked/solvers/Invariant.hence) and [y](../checked/solvers/Reserve.hence) are compiled from the source pool. The compiler selects the order of stack operations. Lean re-examines both sources, checks the formulas, accuracy and limit of the number of iterations, and checks the cycle code to the actual addresses in the image. Preparation of coefficients and calls of cycles still depend on the pool generator.

For the 14 normal reads and eight local actions, the compiler receives a plan from [DSL](../../Hence/DSL/ThreePool/Contract.lean) and [layout](../../Hence/ThreePool/Storage.lean). For example, when a postponed change of fee, the same period serves as an entry in the repository and the topic of the event. [Planner](../../backend/fixed_updates.py) leaves the calculated time on the stack. Fee boundaries, latency, slots, and event data are set in Lean. The `python3 -B scripts/test_fixed_updates.py` command compares the resulting code and autoprover hints with the verified image.

For the `A`, `ramp_A`, and `stop_ramp_A`, [compiler](../../Hence/IR/Auto/InferKernel.lean) maps arguments of a common function, check, record, and event. [Generator](../../backend/fixed_kernel.py) combines the symmetrical constraints on the ratio only when the factors match. The implementation of the interpolation itself and its certificate are so far specific to the pool. The `python3 -B scripts/test_fixed_kernel.py --linked` command checks the transfer to the modified methods.

For `admin_balances`, `donate_admin_fees` and `withdraw_admin_fees` see [series-line](../../Hence/IR/Auto/InferSeries.lean). The plan takes into account the rights checks and the reading of external balances. The third method derives contingent payments based on the difference between the balance of the asset and the reserve. The `python3 -B scripts/test_fixed_payouts.py --linked` command is testing another two-asset option. Transfer slots and order requests check `python3 -B scripts/test_fixed_series.py --linked`.

For each 38 method, the execution plan is derived from DSL. For example, [introduction](../../Hence/IR/Auto/InferDeposit.lean) and [deduction](../../Hence/IR/Auto/InferImbalance.lean) use [parsing](../../Hence/IR/Auto/InferProduct.lean). [Planner](../../backend/fixed_liquidity.py) takes into account the initial emission, fees and rounding order. All [Requested for a single Lean launch](../../backend/fixed.py) plans. When you change the dependencies of Lake or the query text, the results are calculated again.

[getters](../../Hence/IR/Auto/InferReads.lean) is defined by a match to a field or a continuous range of storage fields in a symbolic state. The [Local changes](../../Hence/IR/Auto/InferUpdates.lean) compiler looks for everything. For each successful parsing, he chooses to check the record, the record with the event, or the calculation with the arithmetic check. The latter option is also suitable for actions without an event. Method indices and verification modes are taken from a single list of plans.

For the rest of the 16 methods, [compiler](../../Hence/ThreePool/Storage.lean) tries to disassemble each suitable body on symbolic arguments. For example, [coinage](../../Hence/IR/Auto/InferIndexedPair.lean) combines, if ABI fields match, an index check and an expression that calculates both sums. Then checks what value the request returns and what the action does after the calculation. If two pairs come up, the compiler reports their indexes. When manually selected through `selecting`, the selected bodies undergo the same analysis.

The order and names of the methods are not given by their groups. The generator retains a list of supported forms of calculations, binding mathematical functions, placement of temporary data and general subroutines of the pool. The search engine only offers a plan. A skip or double-choice method blocks the build of a common certificate.

The [Table of transitions](../../Hence/ThreePool/Table.lean) is checked against the [selectors](../../Hence/ThreePool/Selectors.lean) of the current ABI. The [Separate test](../../scripts/TestPoolABI.lean) checks for signature matching with the historical contract. The intentional renaming of the method changes the result of this test and requires the dispatcher to recheck the new DSL.

[General certificate](../../Hence/ThreePool/All.lean) collects [automatically](../../Hence/IR/Auto/Collect.lean) from types of proof. Lean checks that the groups of methods form a permutation of all the indexes of the original DSL. [Coverage verification](../../Hence/IR/Auto/Coverage.lean) excludes omissions, duplicates and superfluous indexes. For each request, `dispatch` gives an accurate result when a busy lock, an unknown selector, an insufficient length, or a non-zero payment. In other cases, he chooses the only method and his certificate. The decoding of individual fields, including `bool` and `int128`, is verified within the method. Limitations on recourse to external contracts and presentation of status depend on the group chosen.

* [14 Getter Certificate](../../Hence/ThreePool/Reads.lean) binds 12 scalar fields and two arrays to DSL methods. The `Represents` premise relates the slots values to the logical state and limitations of ABI. For any gas budget, the execution from PC 0 to the appropriate selector is checked, including an active lock read ban, calldata length, non-zero value, both index check branches, and no records and logs.
* The [Four administrative actions](../../Hence/ThreePool/Writes.lean) is verified by the `replay_writes [storage,commit]` command. This is the cancellation of the change of parameters and the owner, the suspension and resumption of exchanges. From the finished runtime [lifter](../../backend/lift.py) extracts transitions. Lean compares them to the original bytes and proves that all the branches of DSL match. Success defines the entire 21 word [layout](../../Hence/ThreePool/Bindings.lean) and retains arbitrary meanings beyond it. If you refuse, the journal is restored.
* [Application of Deferred Fee and Change of Owner](../../Hence/ThreePool/Events.lean) further checks the issuer’s exact address, topics, and data for each event. The initial state requires `Fits` and `queued`. The second condition limits previously recorded 256 fees to bits, the owner's 160 address to bits. A call through `STATICCALL` on the write path ends with an exception when you try to set a lock. `DELEGATECALL` uses the contractor's storage.
* [Proposal of a new fee and owner](../../Hence/ThreePool/Proposals.lean) checks `commit_new_fee` and `commit_transfer_ownership`, including address width, term overflow, failure and log. Autoprover takes the boundaries of stored numbers from the proven property of `Ready.words`. This allows you to check the addition of two values, even when one is read from the store and the other came from the calldata. The precondition for the general certificate has not changed.
* The [Reading, Planning and Stopping Change A](../../Hence/ThreePool/Kernels.lean) uses a general subroutine certificate in the same way. The `ampWords` condition limits the four parameters of the store to the size of a word. The return to the actual address of the continuation and the revert of the calculation are checked. In `ramp_A`, both branches use one testable multiplication after rearrangement of the operands. [Autoprover](../../Hence/IR/Auto/Calculations.lean) first computes the symbolic stack and records, then simplifies the transition of DSL in the conditions of each branch. In particular, a failure before a clean function is called is permissible if both of its outcomes in DSL lead to the same failure.
* [Two quotes.](../../Hence/ThreePool/Prices.lean) is checked from runtime entry. For the `get_dy` and `get_dy_underlying`, one `replay_views` tactic deals with arbitrary calldata words. [Conditions of communication with DSL](../../Hence/ThreePool/QuoteBindings.lean) covers non-canonical arguments and early failure on the higher bits of the sum. [Internal computing](../../Hence/ThreePool/Quotes.lean) is associated with the formula on all pairs of different valid indices. The order of integer divisions and overflow checks is fixed.
* [External reads](../../Hence/ThreePool/Remote.lean) for `admin_balances` and `donate_admin_fees` are verified for token calls, errors, and locks. Correctness of the economic sense of the token response requires a separate counterparty specification.
* [Virtual price](../../Hence/ThreePool/Virtual.lean) associates the calculation of D with the reading of the sentence of LP tokens. [General tactics](../../Hence/IR/Auto/Remote/Replay.lean) matches the order of rounding, overflowing, and failure when dividing by zero with DSL.
* [Estimation of the number of LP tokens](../../Hence/ThreePool/Estimate.lean) covers both `deposit` meanings and the failure for any other word. [Tactics.](../../Hence/IR/Auto/Remote/Arithmetic.lean) first calculates the stack and memory, then checks each arithmetic condition in the context of the previous ones. Both calculations D, rounding and `totalSupply` call are checked.
* [Withdrawal of the fees](../../Hence/ThreePool/Sequence.lean) is tested for a sequence of three reads and three translations. Autoprover takes into account the order of calls, answers with an empty result or a logical value and revert the entire operation when a failure occurs. The behavior of tokens outside of ABI is not established by this.
* [Proportional withdrawal of liquidity](../../Hence/ThreePool/Remove.lean) associates bytecode with the calculation of three reserves, minimum amounts, coin transfers, LP burn call and event. General tactics check the order of external calls and reasons for failure, including the exact text of the error in case of shortage. `removeWords` limits addresses and reserves to ABI.
* The [Exchange.](../../Hence/ThreePool/Exchange.lean) is validated for all six directions. The autoprover checks the exchange with the model by stages, including reading the balance, accepting the token, calculating fees, minimum output, payment and event. For matching and invalid [fail-check](../../Hence/ThreePool/TradeDenied.lean) indices. The certificate requires correct layout, lock mechanism and `tradeWords` [check-up](../../Hence/ThreePool/Trade.lean) limitations.
* [Calculation and withdrawal of one coin](../../Hence/ThreePool/SingleExit.lean) uses one set of rules for calculating D and two solutions for y. The autoprover handles each valid index, individual failure branch, and LP external contract responses. For recording additionally checked the stop pool, minimum payout, burning shares, the transfer of coins and the event.
* [Decoding](../../Hence/DSL/Fixed/Core.lean) retains the meaning of the canonical `int128`. At a short array length, one comparison of an unsigned word with length is enough to test the index.
* The [Transition](../../Hence/DSL/Fixed/Trace.lean), when the lock is installed, rejects all requests, including reads. The model distinguishes between revert, static call failure and incomplete execution certificate.
* The [Tokens](../../Hence/DSL/ThreePool/Composition.lean) supports two modes. It is possible to present an exact sequence of external responses or additionally verify it by the states of CurveLP tokens. With the correct initial states and the address of the calling pool, both directions for the six called methods are proven. Verification preserves the invariants and order of events. In history, only changes in completed operations are recorded.
* The [computational blocks D and y](../../Hence/ThreePool/Math/World.lean) has separate execution theorems for any gas budget, and image verification requires verification of bytes, stack boundaries, and valid junction addresses.

Execution certificates from PC 0 cover all 38 basic image methods under the conditions specified in the theorems. Conditional translations have also been checked for [deduction](../../Hence/ThreePool/Imbalance.lean). For [liquidity](../../Hence/ThreePool/Deposit.lean), initial replenishment and operation with non-zero LP release are checked. [General tactics](../../Hence/IR/Auto/Remote/Sequence/Receipt.lean) requires that the continuations match after the token is called and the zero transfer is missed.

## Call placement and sequences

The [ThreePool.lifetime Certificate](../../Hence/ThreePool/Lifetime.lean) connects both programs to the model. The [Withdrawal of the plan](../../Hence/IR/Auto/Batch/Infer.lean) offers slots and constructor checks. The autoprover checks the plan on arbitrary inputs on DSL and separately checks it with bytecode. When successfully created at the new address, the exact bytes of the installed code, all 21 state word and zeros outside the layout are known.

For any direct call sequence supported by the execution model (`series … = some …`), Lean infers saving the conditions of all methods. A new transaction receives block time and access lists from its surroundings. Success connects results, events, and records to the transition of DSL. If you refuse, the condition reverts. [StrictStep](../../Hence/IR/Auto/StrictHistory.lean) retains the cause of `REVERT` and the exact error data. At the end of the sequence, the lock is free and the unoccupied slots are still zero.

[ThreePool.totalWithPeers](../../Hence/ThreePool/External.lean) deduces `series … = some …` from the condition to the code of three coins and the LP token. [Verification of methods](../../Hence/ThreePool/Peers.lean) specifies that addresses are stored after creation, and requests can only go to those addresses. [Deployment verification](../../Hence/IR/Auto/Remote/Local/Deployment.lean) takes into account the final code map after installing the pool itself. For specified bytes, [validator](../../Hence/IR/Auto/Remote/Local/Sound.lean) checks supported execution paths and stacks. You can reuse the previously verified catalog.

[ThreePool.totalWithInterfaces](../../Hence/ThreePool/External.lean) allows you to test only those methods that are available from the pool. Autoprover passes all the continuations of calls, including with an incorrect answer. The [Example of bytes ERC-20 and CurveLP](../../scripts/TestLocalMethods.lean) tests six signatures on both images. The `set_name` metadata update calls `issuer.owner()` and is not part of the pool request set. This example uses `native_decide` to verify bytes. The theorem itself is tested by the kernel.

[Test with ERC-20](../../scripts/TestLocalImages.lean) confirms the boundary of this guarantee. Any execution produces results in the model, including reverts on the missing `mint` or `burn` method. To verify the success of such an LP token, it is necessary to prove compliance with its own specification. Checking the catalog does not in itself give this guarantee.

For joint pool certificate and external images, you can specify `--link-peers`. Only pool files remain in the package directory.

```sh
python3 -B scripts/verify_three_pool.py Hence/DSL/ThreePool .work/ThreePool \
  --export --link-peers .work/PoolLinks.lean
```

To re-check an existing package, remove `--export` and select a new result name. `--lp` and `--coin` allow you to transfer independently received files from runtime to hex. By default, `backend/curve_lp.runtime.hex` and `backend/token.runtime.hex` are used. They must match images from local certificates. The three addresses of the base coins use the same code, each coin has its own fortune. This profile does not reproduce different implementations of historical coins.

To check [specific history of Cancun](../../bench/results/three_pool/README.md) on the already assembled package run

```sh
python3 -B scripts/verify_three_pool.py Hence/DSL/ThreePool .work/ThreePool \
  --replay bench/results/three_pool --link-peers .work/PoolTrace.lean --native-images
```

Lean executes 64 transactions and 47 nested calls. The total 6 117 185 gas includes five deployments and four preparatory calls. All 38 pool methods have been successfully executed at least once. Of the four failures, one occurs after `transferFrom` is successful in 17. The check compares receipts and the entire 21 scalar pool state field to the DSL model. This experience complements the general theorems with a specific sequence with the time of each block.

[Autoprover](../../Hence/IR/Auto/Batch/Roles.lean) checks the pairs from the address and the ABI header, going through all the extensions of each method. The LP token receives only `totalSupply`, `mint` and `burnFrom`. Only `balanceOf`, `transfer` and `transferFrom` are allowed for each coin. [Final theorem](../../Hence/ThreePool/Linked.lean) requires the precise installation of these bytes at addresses once a pool has been created. It includes proof of the effects of conventional ERC–20 on condition and key conditions, as well as the result of the LP emission request. For the [`mint` and `burnFrom`](../../Hence/CurveLP/Issue.lean), changes in shares, emissions and events, failure and static mode were checked. For a sequence of direct calls, the [AssetHistory](../../Hence/IR/Auto/Batch/RoleAssets.lean) pool shifts the matching state of the coins and LP between calls, including reverts. Initial matching prior to activation, established images and separability of the used keys are required. `native_decide` is used to verify images and achievable paths of external code, trusted facts are recorded in `PoolLinks.lean.trust.json`.

[Network verification](../../Hence/IR/Auto/Batch/RoleNetwork.lean) confirms support for instructions in all images and covers all frames achievable from a direct pool call. This includes reverts and gas exhaustion. You need the `Ready` state, the pool address outside the precompilation range, and the role-based code. For coins, the absence of external calls in the entire image is checked. In CurveLP, the three methods available to the pool do not reach the `issuer.owner()` callback. A self-calling `set_name` from an LP token is not included in this warranty.

For [14 getters](../../Hence/ThreePool/GetterGas.lean), the autoprover calculates a sufficient limit from 2 324 to 2 410 of gas. It includes a dispatcher and cold reading. For `coins` and `balances`, the failure of the index beyond the array is also taken into account. The table shows the remaining 24 methods. First, [three-quote](../../Hence/ThreePool/QueryGas.lean) and [ten local actions](../../Hence/ThreePool/LocalGas.lean), then 11 methods with external calls. Local assessments also cover DSL failures when input conditions are met. For recording, validation of arguments, installation and removal of locks, storage changes and events are taken into account.

| Method | Body. | The whole dispatch call. |
| --- | ---: | ---: |
| `A` | 8 631 | 8 827 |
| `get_dy` | 277 475 | 277 682 |
| `get_dy_underlying` | 277 380 | 277 653 |
| `ramp_A` | 103 507 | 103 863 |
| `stop_ramp_A` | 100 583 | 100 906 |
| `commit_new_fee` | 72 431 | 72 743 |
| `apply_new_fee` | 76 190 | 76 491 |
| `revert_new_parameters` | 24 342 | 24 665 |
| `commit_transfer_ownership` | 50 139 | 50 451 |
| `apply_transfer_ownership` | 51 823 | 52 124 |
| `revert_transfer_ownership` | 24 342 | 24 687 |
| `kill_me` | 26 467 | 26 790 |
| `unkill_me` | 24 342 | 24 665 |
| `admin_balances` | 9 298 | 9 505 |
| `donate_admin_fees` | 89 833 | 90 134 |
| `get_virtual_price` | 271 730 | 271 948 |
| `calc_token_amount` | 447 550 | 447 779 |
| `calc_withdraw_one_coin` | 445 248 | 445 477 |
| `withdraw_admin_fees` | 152 966 | 153 289 |
| `exchange` | 426 813 | 427 147 |
| `add_liquidity` | 2 791 120 | 2 791 432 |
| `remove_liquidity` | 487 710 | 488 022 |
| `remove_liquidity_imbalance` | 1 035 081 | 1 035 415 |
| `remove_liquidity_one_coin` | 637 622 | 637 934 |

[four liquidity transactions](../../Hence/ThreePool/LiquidityGas.lean) requires separate pool, LP token, and coin addresses, imaginable states, and a successful DSL path with consistent responses from both types of tokens. For each enclosed call, the larger of the two limits is taken, separately for reads and changes. Therefore, the upper limit can significantly exceed the actual flow rate.

The `python3 -B scripts/three_pool_gas.py` command outputs JSON with boundaries, conditions, and SHA-256 pool, coin, and LP token images. To check with your own package, transfer paths to bytecode files via `--runtime`, `--coin`, and `--lp`. In `hence.py build` and `verify`, the same report is available with the `--engine three-pool-linked --trust native --gas` flags.

For each of the 38 methods, `entryFee` shows the exact cost of entering the body and recording the lock. For all 38 methods in the current build, the `frame` field contains a sufficient limit for a single call under conditions from the corresponding profile. In the archive of the issue, the report is stored in `artifacts/ThreePoolGas/report.json`. The compiler checks all the signatures from ABI and checks the binding to the three code images. The lack of numerical evaluation blocks the release.

The scores relate to the current build and one EVM call. The actual cost may be lower. The base transaction cost and calldata transfer fee are not included in these numbers. Correct input data and initial state are required. External call methods additionally require admissible call depth and a successful DSL forecast with consistent token responses. For `admin_balances` and `donate_admin_fees`, [verified reads of ERC-20](../../scripts/TestReadEstimates.lean) is used, for three quotes, [Read totalSupply for CurveLP](../../scripts/TestLeafRead.lean). With [commissioning](../../scripts/TestMoveGas.lean), each of the three tokens can have a zero fee balance. The algorithm checks all eight combinations and counts up to three translations. In `exchange`, both methods of determining the input amount are tested, including two additional balance reads. To apply the boundary to each of the two methods with transfers, a non-zero pool address and the admissibility of each transfer in the state of the corresponding token, taking into account previous calls, are required. If the interpreter does not support the nested execution, it returns `none`, and the sequence theorem does not apply. Compatibility with ABI does not prove the behavior of arbitrary tokens. The financial properties of the model, including the accumulation of error, require separate proof.

[Testing script](../../scripts/verify_three_pool.py) reads the supplied source as data. It compares them to five local Lean files, a selected bid and two iteration sources, and uses local modules for proof. Lean tests the equality of both byte arrays to certified images. The script also compares `abi.json` to the output of the DSL interface.

### Checking limits in Anvil

After exporting the reference package to `.work/ThreePool`, you can repeat the release check.

```sh
python3 bench/toolchain.py
python3 -B scripts/three_pool_gas.py --runtime .work/ThreePool/runtime.hex --export .work/ThreePoolGas
python3 -B scripts/test_three_pool_limits.py
```

[Test](../../scripts/test_three_pool_limits.py) deploys a pool, three identical fixed-emission ERC–20 and an LP token. The initial deposit is reduced to 500 000 units of each coin, so that the owner has the means to exchange. The remaining entry points are taken from the historical sequence. Additional reads bring coverage to all 38 signatures.

Anvil executes 55 transactions twice in a single image. First, 12 million gas is available to each call, then exactly `frame`. The test checks the initial frame gas along the track, the outcome of the transaction, the call tree, the events and the roots of the repositories of all five contracts after each step. It's a single sequence test. The terms of the common boundaries are set out in the Lean report.

## Rebuild after DSL change

In a working tree with a modified local DSL, perform

```sh
python3 -B scripts/verify_three_pool.py Hence/DSL/ThreePool .work/NewPool \
  --rebuild --link-peers .work/NewPoolLinks.lean
```

`--rebuild` updates the generated modules in `Hence/ThreePool` prior to running proof. If you make a check error, the changes in the working tree remain, and the package is not created. Choose new paths for the package, theorem, and trust report. The `--export` uses already generated modules. Without both flags, the finished package is checked and no generator is called.

To speed up the recheck with `--link-peers`, add `--native-images`. Lean will verify four byte equalitys through `native_decide`. This is the pool creation code, its executable code and executable images of the LP token and coin. The use of native computing is reflected in `.trust.json` next to the proof.

[Regression test](../../scripts/test_three_pool_rebuild.py) creates a temporary copy of the project, changes the fee multipliers from `3/8` to `301/800` and the event name to `Contributed`. The `--rename` variant also changes the method name to `contribute`. The `--extend` flag adds reading `kill_deadline()`, action `postpone_fee(uint256)` and event `FeePostponed` with indexed term. The `--reverse` flag rearranges all ads in reverse order and includes order checks in the exported ABI. The test compares new bytes, ABI, the hash of joint proof and the exact composition of native checks. With the `--native-images` flag, it expects five claims, with no flag only checking the network and external roles. The `--write-only` flag limits the test to code generation.

The `--recheck` flag triggers independent verification of the exported package in the new process without re-generation of the code. The test then replaces both pool images with bytes of the original version with 38 methods, saving the modified DSL, ABI and counterparties. Lean must reject this pair when checking byte equality.

```sh
python3 -B scripts/test_three_pool_rebuild.py --rename --reverse --extend --native-images --recheck
```

The [public module test](../../scripts/test_pool_public.py) builds a 40-method pool with a strict exchange minimum and inclusive single-coin exits. It replays the exported package and checks that changing the comparison in either the source or the deployed code invalidates verification. With `--anvil`, it also checks all six trading directions and three exits against exact payouts, adjacent minima and the largest `uint256`. Each rejected call must return the specified error and leave balances and logs unchanged.

```sh
python3 -B scripts/test_pool_public.py --anvil
```

## Reproduction

From the root of the repository with Lean and Python run

```sh
lake build Hence.ThreePool.Lifetime Hence.Examples.ThreePoolRouter
lake env lean --trust=0 scripts/TestPoolABI.lean
python3 -B backend/three_pool.py --check
lake env lean --trust=0 scripts/TestCoverage.lean
lake env lean --trust=0 scripts/TestProjection.lean
lake env lean --trust=0 scripts/TestBounds.lean
lake env lean --trust=0 scripts/TestConstructor.lean
lake env lean --trust=0 scripts/TestLifetime.lean
lake env lean --trust=0 scripts/TestProgress.lean
python3 -B scripts/verify_three_pool.py Hence/DSL/ThreePool .work/ThreePool --export
python3 -B scripts/verify_three_pool.py Hence/DSL/ThreePool .work/ThreePool
python3 -B scripts/test_three_pool.py .work/ThreePool
```

For the first export, you need a new catalog. When you recheck, skip the line from `--export`. The last command checks for failures when you change the constructor, runtime, ABI and source code.

For a complete check of the examples with Foundry and Anvil, perform

```sh
lake build
python3 -B scripts/test_lift.py
python3 -B bench/history_abi.py
python3 -B bench/three_pool.py
python3 -B bench/three_math.py
```

On 34 [operations](../../experiment/curve/observations.json), results, failure texts, 44 token call, logs and reserves are checked. The balances of the user’s coin and pool, the balance of LP and the issue are checked. For 63 `identity` calls, input and output matching is checked. Control substitutions affect addresses, order, results, regimes, events and status. The playback uses three instances of CurveTokenV2 with varying accuracy and a fourth for shares, as in [base-bed](../../experiment/curve/bench.py).

On this set with the same tokens, the total gas cost for calls was 2 267 231 vs. 2 632 674 for the original. In the previous layout, the compilation of two cycles reduced runtime from 8 565 to 8 555 bytes, the deployment from 2 128 473 to 2 126 311 of gas and calls to 2 096 of gas. [Compact layout of the dispatcher](../../bench/results/bucket-tail.md) further reduced runtime to 8 553 bytes and deployment to 2 125 867 gas. The cost of each call has been maintained. [Reference measurements](../../bench/results/history/three-pool-runtime.json) contains the results of operations.

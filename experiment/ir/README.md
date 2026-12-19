# Intermediate layer for Uniswap V1 and Curve 3pool

[next assembly](../full/README.md) checks for the absolute and relative errors of Curve, retaining the previous build and counterexamples to tolerance 1.

Both builds went through the new Lean generator. The code for creating and executing bytes coincided with the previous optimized version with the strict ABI. In 57 transactions and in two deployments, the difference in gas usage was zero.

**There is no complete proof of compliance of both DSL pools.** For Curve, Lean proved that one of the observed quotations excludes admission to one normalized unit even if the total integer `D` is freely selected. For V1, the mathematical properties of individual groups of actions are proved. The general theorem about the state of the entire protocol and arbitrary nested calls remains open.

## Where is the boundary between specification and code?

The engineer defines [UniswapV1](../UniswapV1.lean) and [Curve3Pool](../Curve3Pool.lean) in mathematical numbers. For example, `swap` simultaneously changes two reserves and retains the number of shares. `exactInput` specifies a valid integer value through rounding and invariant of the work. The description does not record the order of calculations and stack layout.

The intermediate layer separates the two solutions of the generator.

1. **How to get an acceptable result.** B [Rules.lean](Rules.lean) `PriceRule` relates the price to `exactInput` or `exactOutput`, the existence of a single state after `swap`, and the execution of a sequel to the found price. A continuation can reject the price due to the limit, request a transfer or return the result. The condition of the existence of a state does not in itself state that the translation has taken place. The real effects are checked separately. Overflow of machine intermediates refers to the selected implementation.
2. **How to execute a block in bytecode.** [Ops.lean](Ops.lean) specifies partial arithmetic operations on `Nat`. [Code.lean](Code.lean) specifies the `Atom` view, explicit transition goals, individual instructions, data, and creation code. [Blocks.lean](Blocks.lean) associates the unfolded bytes of an arithmetic block with its output for an arbitrary stack tail, memory, storage, events, continuation and remainder of the interpreter limit. In case of an error, the block must transfer control to the verified `REVERT`. The interpreter's step limit does not measure gas.

`thenBlock` allows you to glue two pieces of proof together. [The chain theorem](Chain.lean) induction transfers the result to a list of operations of arbitrary length with sufficient stack depth, acceptable input words and a verified error address. So, 36 bytes Curve starting with PC 2144 calculate `z / (b + x*y)`. `located` checks the exact position of the block. `denominatorStep` proves the result for any four input words and revert at overflow or zero denominator. [Regulation V1](Rules.lean) reduces another implementation of multiplication and addition to the same `Op.calc`.

For the new optimization option, you need to keep the ratio at the block boundaries, including failures and externalities. Intermediate stack values may differ. When changing the tolerance, you can re-check the mathematical relation to the quotation, preserving the proof of machine operations. Changing bytes requires rechecking the placement and all used in the binding proof.

## How artifacts were collected

[frontend.py](frontend.py) recompiles [Yul V1](../uniswap/Exchange.yul) and the [Vyper 3pool](../curve/build.py) specialization, comparing the intermediate result with the fixed inputs. [lower.py](lower.py) selects a table of selectors with final signature verification, adds ABI checks, resolves tags, recalculates offsets, and allocates blocks by instruction boundaries. Ready-made `dispatch/` bound bytes serve as a benchmark in comparison. Only Lean releases four final hex files from the plans.

| Assembly | Plan | Total elements | Single instructions | Conditional and unconditional transitions | Testable arithmetic |
|---|---|---:|---:|---:|---:|
| V1 | [plan](uniswap.plan) · [address](uniswap.sites.json) | 2 759 | 2 490 | 130 + 139 | 0 |
| 3pool | [plan](curve.plan) · [address](curve.sites.json) | 9 766 | 9 083 | 372 + 112 | 199 |

3pool recognizes 26 additions, 57 subtractions, 65 multiplications and 51 divisions. [PoolRows.lean](PoolRows.lean) checks for layout, matching plan, and general address of 19169 error. For V1, the optimizer gave out other sequences. The arithmetic of V1 remains in the plan as separate instructions, and the connection with `Op.calc` is proven at the level of local descriptions.

[Images.lean](Images.lean) verifies the `plan.runtime = runtime = previous` equations and similar equations for the creation code. The [Bindings.lean](Bindings.lean) re-reads new bytes and proves the dispatcher and body program match the previous model. Thanks to `callBound`, the old theorems about [method](../amm/Verified.lean) apply to the new `invoke`.

The prototype verifies the selected implementations. The synthesis of Yul or Vyper from DSL, the correctness of the arbitrary optimizer, and the automatic transfer of all proof when changing the layout are absent here. The linker takes into account the specific features of these programs, including the constant 997, which matches the address. If the input code has changed, checking the fixed version stops until the bindings are updated.

## Measurement results

The same Anvil Cancun scenarios are played, including state checks. The All Calls column includes the expected reverts, the deployment is indicated separately. The last two columns show the sum of gas for the same scenario. The different amounts between the pools are not comparable.

| Pool and version | Runtime, byte | gas deployment | Successful calls | All calls |
|---|---:|---:|---:|---:|
| V1, historical | 12 440 | 2 734 471 | 1 618 712 | 1 618 712 |
| V1, strict ABI to IR | 4 568 | 1 037 337 | 1 557 698 | 1 557 698 |
| V1, [code](uniswap.creation.hex) and [runtime](uniswap.runtime.hex) after IR | 4 568 | 1 037 337 | 1 557 698 | 1 557 698 |
| 3pool, historic | 21 199 | 4 853 946 | 2 418 528 | 2 632 674 |
| 3pool, strict ABI to IR | 19 173 | 4 422 487 | 2 322 194 | 2 486 460 |
| 3pool, [code](curve.creation.hex) and [runtime](curve.runtime.hex) after IR | 19 173 | 4 422 487 | 2 322 194 | 2 486 460 |

[23 call V1](uniswap.gas.json)'s successful. The [34 Curve calls](curve.gas.json) is a success for the 30. [bench.py](bench.py) compares each result and byte hashes. Byte equality preserves the behavior and gas cost at the same inputs, state, and rules of EVM. This is the case with the before and after versions of IR. Historical versions have different calldata reception rules. Global optimality has not been proven.

In the additional V1 series of 228 transactions, only the historical version and the new build were compared. Total consumption was 15 750 464 and 15 067 920, respectively. These transactions are not included in the main 57. For each scenario, the results are stored in `extra.profiles` file [uniswap.gas.json](uniswap.gas.json).

## What is installed for the Uniswap V1

| Group | The result |
|---|---|
| Creation and customization | [Deploy.lean](Deploy.lean) proves that runtime is installed and empty storage is kept from zero initial state, addresses are configured and no reconfiguration is allowed. |
| Entry and reading | All the 34 method and `receive` have equations from PC 0 in the AMM model. Unknown non-empty inputs are deflected. [Four quotes](../amm/Total.lean) takes into account failures. |
| Direct exchange | [Trades.lean](Trades.lean) tests eight methods and empty call to price, limits and sequels with transfers and events. [Direct.lean](../amm/Direct.lean) links successful direct exchanges to final reserves and proves invariant for a finite series of such exchanges. |
| Routes | [Routing.lean](Routing.lean), `allRoutes`, for the eight methods and any accepted input at an acceptable balance, ETH checks for early failures or the first pool price rule. [Swaps.lean](Swaps.lean) specifies the order of the transfers, the call of the second pool and the processing of its response. The [Pair.lean](Pair.lean) proves both prices when matched frames of two V1 pools. |
| Liquidity | [Admission.lean](Admission.lean), `deposits`, and `withdrawals` share revert and successful outcome, including first deposit, deadlines, limits, balance sufficiency, and overflow. [Effects.lean](Effects.lean) derives reserves, shares, and response from actual environmental requests. The first deposit releases shares on the entire ETH-balance pool. [Liquidity.lean](Liquidity.lean) relates this to simultaneous equations DSL. |
| LP-token | [LP.lean](../amm/LP.lean) verifies transfers and permissions under storage key conditions. |

For liquidity, you need correct input words, accounting for the already credited ETH, successful reading of the reserve, a separate caller address, no slot LP conflict with a general release and a normal call mode. The transfer execution model accepts ETH and transfers the requested tokens in full without back calls. Unsuccessful responses to external contracts may interrupt the continuation. Arbitrary responses and calls require a separate model of the world.

For routes, [twoPools](Pair.lean) executes both programs from PC 0 under `Linked` conditions on the caller, the second pool address, the time, the selector, and the transmitted arguments. `sent` extracts from the requests of the first pool the debit value and the sent ETH. `paid` extracts the payout and possible return of ETH from the second pool requests. The first price associates the debit with the sent ETH, the second links ETH minus the return with the payout. The theorem involves observing such calls and successfully responding to translations. It does not establish that the first pool will accept a return without changing its state or that the transaction will be completed successfully.

## Why Curve's accuracy cannot be confirmed in general terms

`Tolerance` in [specification](../Curve3Pool.lean) is parametric. In the testable condition, the absolute error of the normalized **weekend** coordinate is 1, the relative is 0. The incoming and third coordinates are fixed. [allows](Surface.lean) allows for arbitrary integers `D`, virtual reserve `v`, and up to `gross`. Both points must lie within a given tolerance to the same surface. In addition, `gross + v + 1 = y` and the equation `get_dy` with the fee must be executed. The unit in this equality is included in the current rule for calculating the payout and is taken into account separately from the error of the surface.

With three equal reserves of one million coins and the input of 9 190 coins, [first-quotation](Counterexample.lean) refutes the requirement with a specific computed `D`. If you allow another `D` to be selected, [oneLess](Surface.lean) will decide with `D − 1`. Therefore, this case in itself is not sufficient.

**The second case excludes any common `D : Nat`.** Proof [IR.Pool.Skew.violation](Skew.lean) uses the following data.

| Parameter. | Meaning. |
|---|---|
| Reserves in token units | 1 000 467, 1 000 000, 1 000 000 |
| `A` and the fee | 2 000 and `4 000 000 / 10^10` |
| A call | `get_dy(1, 0, 11994 * 10^6)` |
| Returned number in minimum units of the token 0 | `11989133347122036074482` |
| The only compatible `v` virtual reserve | `988473069080510167992715` |
| Frontier `d₀` | `3000466999963679419260000` |

From the quotation and the fee rule clearly follows `v`. For the starting point, [pre](Surface.lean) requires `D ≥ d₀`. For the endpoint, [post](Surface.lean) excludes all such values. Permission 2 is **for example**. The universal boundary 2 does not follow from here. The DSL parameters are retained.

The [View.lean](View.lean) runs from PC 0 with empty memory to `RETURN`. [Raw.lean](Raw.lean) decodes each opcode from the new hex separately. The Lean kernel checks the matching results of both executions with two examples, including observations after `get_D` and `get_y`. [Hash.lean](Hash.lean) checks the used key via Keccak. [observe.py](observe.py) reproduces reserves through deployment and the usual first installment in Anvil. The [Results](quote.json) for the historic contract and the new build matched. Achievability from the constructor has been tested experimentally.

## Open commitments

* For 3pool, 38 methods are classified. There are 22 general equations of executing bodies. Specific `get_dy` runs do not add to the universal equation. For [16 methods](../amm/coverage.json), it remains to link execution to the specification for all inputs, including cycles, actual receipts, and withdrawals. The 3pool builder is also open.
* V1 requires a unified theorem of an arbitrary mixture of actions with a shared store, balances of all participants, a second pool, failures, and a revert of the world. Both pools require proof of properties on nested calls and observation of an intermediate state through `view`.
* The [Model AMM](../amm/Machine.lean) and [reading-book](View.lean) support EVM fragments with sufficient gas with aligned memory. The first abstracts the dispatcher’s memory, the second calculates it on a specific path. Exhaustion of the limit and unsupported commands are not considered correct revert. The full semantics of EVM is open.
* DSL describes the mathematical core. Part of the environmental conditions, ABI bindings, and visible effects rules are formulated separately in Lean. For a general theorem, these conditions must be included in the agreed specification of all external actions.

## Re-checking

Start `./ir/verify.sh` from `experiment`. The script uses dependencies [experiment](../README.md), `uv` and local Anvil. For the older version of Vyper, a separate Python 3.8.20 environment is created. In the absence of basic modules, `./verify.sh --amm` is launched. To completely reassemble the dependencies after the general model changes, first perform `./verify.sh --amm`.

The check includes the build of both plans, the comparison of four images, the compilation of Lean, [dependency audit](../amm/audit.py), [negative](negative.py), gas measurements and the reproduction of quotations. Substituting one byte of each runtime should make proof of equality impossible. An incomplete `PUSH2` should be deflected when reading the plan. A successful launch means that all of the listed checks have passed, including proof of breach of security clearance.

The transitive dependencies of 111 public theorems of the IR layer and 210 theorems of the original AMM model were tested. Lean listed only `propext`, `Classical.choice` and `Quot.sound`. The number of theorems does not measure the completeness of the specification.

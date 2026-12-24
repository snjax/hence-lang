# Automatic proof of transitions

To change a contract, edit its `.hence` file. To verify [Allocation](Allocation.hence), run the following from the repository root with a fresh output path.

```sh
hence explain examples/auto/Allocation.hence --engine alpha
hence build examples/auto/Allocation.hence .work/AllocationTest --engine alpha
hence verify examples/auto/Allocation.hence .work/AllocationTest --engine alpha
```

Read the `Derived` line in the report. The invariant fixes `fees = 10000 - (free + reserved)`. The compiler needs two storage slots for the three balances. The method may change all three. Remove the invariant and run `explain` again. The compiler identifies `allocate` and the missing equation for `fees`. Restore it before building.

In [Points](Points.hence), each `Wallet` has a `points: UInt` field. The ABI encodes the `user: Wallet` argument as an `address`. In `redeem`, `Wallet(msg.sender)` identifies the owner on each call. Anyone can call `grant` in this tutorial.

[FixedUnits](FixedUnits.hence) has a fixed supply. The debit `src.units -= amount`, the unknown `to.units = ?` and the constraint `invariant sum(Wallet.units) = 1000000000000000000000000` determine the transfer. A self-transfer preserves the balance but still requires sufficient funds. Without `require`, insufficient funds cause an empty revert. The explicit `require` selects the typed error `InsufficientBalance(amount)`.

[FixedUnitsV2](FixedUnitsV2.hence) lets each wallet set a personal target. The [upgrade example](../../scripts/hence.md#keeping-old-methods-usable-through-the-proxy) checks that all balances survive, all targets start at zero and every old successful operation remains available through the proxy at a certified gas budget.

In [SplitPay](SplitPay.hence), the sender pays the amount and fee. The compiler derives the recipient's credit from conservation of supply. The starting balance must cover both debits even if all three addresses coincide. You can place `to.balance = ?` before the debits. The compiler checks the amount and fee before comparing addresses, so branches share those checks.

The `python3 scripts/test_auto_field_inference.py --anvil` command first checks two builds of the same source in Lean, with common checks and separate checks in each branch. Anvil then measures the gas during deployment and 20 calls. For each of the five matching options, the test checks for shortfalls, `2^256` charges, normal payment, and zero payment.

[CreditLines](CreditLines.hence) lets each borrower set two independent credit limits. A lender can draw only from its own column. This example tracks spending rights without transferring funds. The two constants are local Anvil test accounts. See [the language guide](../../docs/language.md#a-fixed-set-of-counterparties) for the domain rules.

```sh
hence build examples/auto/CreditLines.hence .work/CreditLines --engine alpha
hence verify examples/auto/CreditLines.hence .work/CreditLines --engine alpha
python3 bench/auto_columns.py .work/CreditLines
python3 scripts/test_auto_columns.py --linked
```

The transaction test checks both limits for six borrowers after every call. The proof test changes a single storage key so one lender overwrites another's limit. It checks that Lean rejects the altered program. When reusing a layout, changing a constant's name or its place in the list preserves the field. Replacing its address would move existing rights to a new lender, so the compiler rejects that layout.

Run `python3 scripts/test_auto_columns.py --limit` to prove the eight-lender version. The parser rejects a ninth distinct lender. This bound limits the size of generated branches and proofs, independent of the number of borrowers. Each dynamic write needs one branch per lender. The eight-lender test covers one indexed update per action. Combining several updates can increase verification time substantially.

[Limits](Limits.hence) uses one binary relation. Every member may authorize any address, read a grant or revoke their own grant. The ABI exposes both addresses for `remaining` and only the grantor for `grantedToMe`. The two methods agree when the second key is the caller.

`redeem` spends any grant, including the largest possible value. `draw` uses the same debit with an explicit guard for unmetered access. Try authorizing a delegate for 10 and calling `draw(grantor, 11)` as the delegate. It reverts and the grant stays at 10. A subsequent `draw(grantor, 4)` succeeds and leaves 6. Both rules also work when the delegate is the grantor.

```sh
hence build examples/auto/Limits.hence .work/Limits --engine alpha
hence verify examples/auto/Limits.hence .work/Limits --engine alpha
```

The [certificate](../../scripts/hence.md#indexed-auto-bytecode) covers every pair of addresses, including equal keys. Each distinct delegate with a positive grant consumes a permanent ID. An exhausted table still accepts updates for known delegates. Run `python3 scripts/test_relation_runtime.py --anvil` with the pinned benchmark tools to exercise this case on a test build with only two IDs.

[Token](../fixed/Token.hence) adds a constructor, a balance invariant and two events to the same storage mechanism. Use the same source as the default account-book implementation.

```sh
hence build examples/fixed/Token.hence .work/AutoToken --engine auto
hence verify examples/fixed/Token.hence .work/AutoToken --engine auto
```

Try approving 120 from an account that holds 100. A delegated transfer of 101 reverts and leaves the full allowance available. A delegated transfer of 10 back to the owner leaves the balance at 100 and reduces the allowance to 110. Run `python3 scripts/test_relation_mixed.py --anvil` to exercise both cases, including a full index, and a second contract where the maximum allowance also decreases.

In [Shares](Shares.hence), the right side of the sum is the variable field `supply`. The autoprover checks the initial issue to the account of the creator, the preservation of the amount during each transition and the immutability of the balances of the other owners. From invariant it follows that the balance of each wallet does not exceed the issue. In `burn`, a single check of the remainder is sufficient. Comparison with disabling redundant checks is run through `python3 scripts/test_auto_totals.py --anvil`. In a training example, anyone can release shares to themselves. In [Reservations](Reservations.hence), two amounts link free and reserved funds to total balances. By changing `reserved`, the compiler outputs a new value of `u.held`. If the equations are not enough, the build ends with an error.

[ShareLedger](ShareLedger.hence) prices units against the reserve at entry. With 17 assets backing 5 units, minting 2 units costs 7 assets. The constraint `let due = min ? { due * issued >= n * assets }` picks the smallest payment that preserves the backing per unit. The same calculation rounds up the units charged by `withdraw`. In the opposite direction, `redeem` maximizes the assets paid out. To close the ledger, redeem the last units for the entire reserve. A partial withdrawal that would consume the last unit reverts. Once closed, the zero denominator prevents further issuance.

Compare the exact backing per unit across any finite history, including failed calls.

```sh
hence prove examples/auto/ShareLedger.hence --nondecreasing-ratio assets issued --engine alpha
```

You can leave the issuance total implicit. In `mint`, `withdraw` and `redeem`, replace each update to `issued` with `issued = ?`. Keep the changes to `member.units`. The same command proves the price bound by deriving the change in `issued` from `sum(Member.units) = issued`. This uses the balance equation for the member and a proof that every other balance stays fixed. No bytecode is required.

Charging 3 assets for one new unit would move the price from 17/5 to 20/6. Integer division reports 3 both times. The proof rejects this change because `17 * 6 > 20 * 5`. The actual rule charges 4. After the last redemption the contract can never start issuing units again.

The example models accounting only. It makes no external token transfers. Its cap of `10^18` on assets and issuance is an explicit policy. Run `python3 scripts/test_auto_share_ledger.py --linked --gas` to check the example, an uncapped exit model with 512-bit intermediate products and a stored result computed with `burned = min ?`. The test also checks that Lean rejects a candidate that rounds the burn down.

[LoanBook](LoanBook.hence) tracks collateral and debt at a fixed rate. A portfolio can be solvent in aggregate while one borrower has too little collateral. State the borrowing limit once for every position.

```hence
invariant each p: Position, p.owed * collateralUnits <= p.locked * debtUnits
```

The proof covers all addresses at deployment and after every successful call, including untouched positions. The compiler adds no runtime check for this invariant. The `require` clauses define when a draw or release succeeds. With 5 collateral units and a 3:2 ratio, `draw(3)` is allowed if the pool has cash. A subsequent `release(1)` reverts even if another borrower has plenty of unused collateral.

To check liquidity conservation as a separate theorem, remove `invariant cash + outstanding == liquidity`. Replace `outstanding += n` and `outstanding -= n` with `outstanding = ?`. Keep the explicit changes to `p.owed` and `cash`. Run the following command on the edited source.

```sh
hence prove examples/auto/LoanBook.hence --constant 'cash + outstanding' --engine alpha
```

The proof covers every admitted transition, including reverts. Changing `cash -= n` to `cash -= n + 1` breaks conservation even though the sum of debts still matches `outstanding`. The prover can infer an aggregate change for one symbolic owner per field on each branch. If several addresses might alias, it skips this inference. Run `python3 scripts/test_auto_sum_property.py` to try both edited ledgers and the failed claims.

Starting from the original source, you can also leave both debt updates to the invariants. Keep the collateral check in `draw` and replace its last three lines with

```hence
cash -= n
outstanding = ?
p.owed = ?
```

The equation `cash + outstanding == liquidity` fixes the new total debt. The equality `sum(Position.owed) = outstanding` then fixes the borrower's debt because all other positions stay unchanged. For a repayment, specify `p.owed -= n` and infer both `outstanding` and `cash`. The compiler can reconstruct the total from cash and omit one storage slot. Lean checks uniqueness against the original equations before accepting the generated implementation.

Run `python3 scripts/test_auto_sum_system.py --linked --gas` to check this variant and a share ledger with a conserved issuance budget. The tests include a transfer to the sender, where a single owner must be counted once. A single sum cannot determine how much goes to each of two unconstrained recipients.

The scaled debt example in the same test expresses a repayment as `p.debt -= n * 2`. With a full-width input, multiplying first could wrap before the balance check. The compiler checks `n <= p.debt / 2` first. Once that check passes the product fits. Lean checks both exits against the unbounded `UInt` equation.

The example models ledger entries only. It omits external token transfers, price changes and interest. Run `python3 scripts/test_auto_loan_book.py --linked --gas` to check the ledger in Lean and exercise two borrowers on Anvil. The test also checks that the proof fails for an insolvent initial position and for a repayment that mistakenly reduces collateral.

For each field, the compiler allocates a non-intersecting slots range. Within the range, the offset is the address. The zero initial value and the retention of the records of the other owners are checked for any address.

When updating, transfer the old build catalog to `build --layout-from`. Then you can change the order of the fields and insert new ones anywhere. For example, in `Wallet` of [Shares](Shares.hence), you can put `reserved: UInt` in front of `balance: UInt`. Balances will remain in the first range, while `reserved` will receive the second. The [`upgrade`](../../scripts/hence.md#upgrades-without-data-migration) command separately checks the retention of values for each owner and the zero initialization of the new range.

In [Count](Count.hence), `state total: uint256` stores the number `UInt`. With `total += n`, the result should fit into one word. If it exceeds `2^256 - 1`, the call is rolled back. In `STATICCALL`, an attempt to record an exception even when overflowing. An earlier `require` can return its error before attempting to record.

All debits are covered by reference or assigned value. Then all the accruals are added to the balance. The range check refers to the outcome. For `state total: UInt`, there is no such verification in the model, and without a provable write boundary, the compiler will not be able to certify bytecode. For `uint256`, independent accruals and debits are allowed. Each path requires a certain value and no more than one assignment. The analysis is limited to 128 branches in the field and 128 sentences in the method, taking into account the added checks.

In `allocate`, debits and credits refer to one input state. The value of `fees = ?` is determined by invariant `free + reserved + fees == 10000`. The scheduler can only store the `free` and `reserved` if it proves that the `10000 - (free + reserved)` correctly restores the `fees` after the builder and every call. The `plan.json` features physical slots and reading formulas. Changing this plan between versions requires a migration check.

[Formulas](formulas/README.md) allows you to determine a quote once and use it in both directions of exchange. In [Pair](formulas/Pair.hence), one price formula is used in two transitions and the reading method. In [Seats](formulas/Seats.hence), another formula is used within the conditional transition and in the reverse operation.

[Booking](Booking.hence) declares errors with different arguments. `require` with `else` returns the error selector and its arguments on ABI. Data for revert is computed on the failure branch.

In [Redemption](Redemption.hence), both `claim` checks return `Invalid(amount)`. Therefore, the compiler can reject the limit request without reading the remainder. In `withdraw`, the zero amount is known to be no more than the remainder, so `Closed()` failure is also possible before the state is read. In `reserve`, errors are different. If the balance is exceeded and the flag is dropped at the same time, the client will see the first error in the order of the announcement. The [Stand.](../../bench/auto.md#early-abandonment) also checks the accuracy of both errors.

To select one image for deployment cost, successful calls and failures, add `--workload examples/auto/Redemption.workload.json`.[Format and re-check](../../scripts/hence.md#selecting-bytecode-under-load) is described in the CLI manual.

For a small contract, two options for a compact dispatcher can be measured. Both check the full selector of each method. Variant `local` allows no more than one method without argument. Replacement of methods in the source is not required. Both options require one to eight methods, up to seven arguments in each, a non-zero minor byte of each selector, and `PUSH1`-addressable controller targets. Error handler addresses are encoded via `PUSH2` if necessary.

```sh
hence build examples/auto/Redemption.hence .work/RedemptionLocal --engine auto --router local
hence build examples/auto/Redemption.hence .work/RedemptionFused --engine auto --router fused
```

If the two method names support the old and new ABI with the same body, the compiler may output a single handler for both selectors. The comparison includes input checks, arguments, and error types. For each method, Lean separately checks the relationship between bytes and its declaration.


In [Registration](Registration.hence), the `emit` operator creates an event. The word `indexed` indicates the fields that the client can filter the records. Events are visible in order of announcement within a method only if it is successful. `msg.sender` refers to the current call. Like `return`, the event reads the input values of the fields. The updated value of an event can be expressed in `let`.

In [Reserve](Reserve.hence), the value of `held` when created is zero. In `book`, the expression `return held + amount` uses the value of `held` at the input. With a lack of funds, `cancel` reverts even without `require`. The subtraction in `-=` specifies a debit with a sufficiency test. In a static call, an attempt to record results in an exclusion. An explicit `require` can complete the call sooner.

[Product](Product.hence) counts the exchange and updates the two reserves. Initial values, fees and limitations are set in the source. Invariant `5000000000000 <= x * y` sets a lower bound equal to the initial product of reserves. For proof, the generator adds the fact of `(a / b) * b <= a`, opens brackets, arranges the multipliers, and transmits linear relationships between the single terms to `omega`. The invariant itself allows the product to be reduced to this boundary relative to the previous transaction. For works, the generator offers boundaries on invariants and already passed inspections. For the private, he tries to prove the upper limit by comparing the numerator and denominator. If a debit check is ruled out, Lean will still check the reserve’s adequacy. The example covers mathematical accounting within a single contract. Transfers of external tokens are not included in it.

In [ReserveV2](ReserveV2.hence), the contract records `peak = held`. New field announced to `held`. [Build with saving slots and check replacement](../../scripts/hence.md#upgrades-without-data-migration) allows you to accept this order. The `python3 scripts/test_auto_upgrade.py` also checks for failure when slot shifting and when invariant tightening, which makes some of the old states unacceptable.

### Subtraction and division

In [Payout](Payout.hence), one call distributes a share of the internal reserve. `parts` is chosen by the caller. This is an example of calculation, there are no external payments here.

The expression `a - b` is defined at `b <= a` and `a / b` at `b != 0`. The compiler itself displays checks including for nested expressions and unused `let`. For each omission of the failure branch, the proof is obliged to output the desired condition on the appropriate execution path. For example, in `draw`, reserve adequacy checks are free because `reserve / parts <= reserve` is free.

The constructor and methods may use expressions from numerical constants. For example, `amount = (4 * 22 - 3) / 2` gives the same bytes as `amount = 42`. The compiler calculates intermediate values over `UInt`, so `(2^256 + 42) - 2^256` also gives 42. Lean checks bytecode from the original expression. Computational errors persist even when multiplied by zero. In the `amount = 0 * (9 / 0)` method, the initializer will fail, and in the constructor, such an initializer will not pass the build.

In arguments and fields, the compiler removes, for example, `x + 0`, `x * 1`, and `x / 1`. For `(x - y) * 0`, it leaves the `y <= x` test and returns zero on success. Range testing refers to the result. At a maximum `x`, the expression `(x + 1) * 0` will return zero, and the return of `(x + 1) * 1` through ABI will end in revert.

The calculation of `let share = reserve / parts` ends with an empty revert at `parts == 0`. If the division is allowed and the fraction is rounded to zero, the next `require` will return `Dust(parts)`. For the named error in dividing by zero, it is enough to put `require parts != 0 else Zero()` before this `let` and declare `error Zero()`. If the first attempt to record has already met, the static call ends with an exception.

```sh
hence build examples/auto/Payout.hence .work/Payout --engine alpha
python3 -B scripts/test_auto_domains.py
python3 -B bench/auto_domains.py .work/Payout
```

### Addresses and access rights

In [Authority](Authority.hence), the right to appoint the next administrator is given to the first non-zero address that called `claim()`. It's an open registration. It is not suitable for a pre-selected owner. When changing the administrator, `require msg.sender == admin else Denied(msg.sender)` checks the sender of the current call. The value of `approved` is transmitted by the administrator. The flag shows how to handle `bool` and does not confirm the recipient's consent.

For `rotate(address,bool)`, the decoder requires two full words, the first less than `2^160`, the second equals `0` or `1`. Additional bytes at the end are acceptable. Poor encoding gives you an empty revert until you run `require`. [Proof](../../Hence/IR/Auto/Arguments.lean) connects checks in bytecode to all of ABI's arguments, including unused ones.

```sh
hence build examples/auto/Authority.hence .work/Authority --engine alpha
hence verify examples/auto/Authority.hence .work/Authority --engine alpha
python3 scripts/test_auto_arguments.py
python3 scripts/test_auto_address_upgrade.py
python3 bench/auto_arguments.py .work/Authority
```

The last command requires an Anvil. It checks the revert before registration, transfer of rights, the result of repeated call by the previous owner, events, status, static calls and boundary values of arguments. With a compatible update, existing address fields retain both type and value. New addresses are initialized with zero.

### Several changes in one field

In [Settlement](Settlement.hence), debits `paid` and `recycled` shall be placed together in the original reserve. Enrolling `recycled` in the same action does not increase the available limit. The planner compares with the remainder after each debit, so he doesn’t have to add two input words into one word EVM. The final change is `-paid`. Even when the sum of the changes is zero, static action calls are still prohibited. The order of the lines with deltas can be changed.

The `python3 -B scripts/test_auto_deltas.py` command checks both orders, self-translation, explicit initial value, and argument substitution in residual verification.

### Several unknown fields

In [Distribution](Distribution.hence), the developer writes two equations and in the method only `units += count`, `earned = ?` and `fees = ?`. [Generator](../../backend/auto_affine.py) excludes variables from the system over rational numbers. If integer coefficients are obtained, it offers expressions from addition, multiplication by constant, and subtraction. Verification in Lean still uses natural numbers and executable instructions. In this example, `earned = units * 3`, `fees = units`. For three logical fields, one physical slot is sufficient. If the placement fixes all three, the same equations give changes to the two dependent fields.

`python3 scripts/test_affine.py` changes the coefficients and names in DSL, checks for failure in case of a lack of equations and a fractional solution. The test with the substitution of the reading formula reaches Lean. `python3 bench/distribution.py` checks both sets of bytes and executes one history on Anvil. For comparison of generated circuits, it is enough to look at deploy, first write, re-write and both reads separately. Reducing the number of slots sometimes increases the price of reading.

### Divisibility and rounding

In [Sharing](affine/Sharing.hence) invariants, `fee * 3 == received` and `net + fee == received` are given the exact proportion. Condition `require count / 3 * 3 == count` rejects a fractional contribution before recording. With it, the compiler gains both `= ?` values without losing one. Removing the condition leaves allowable inputs without an integer solution and stops assembly.

For rounding down, describe the allowable balance. [Batches](affine/Batches.hence) specifies `boxes * size + loose == received` and `loose < size`. To round up, specify `boxes * size == received + spare` and `spare < size`. Then `boxes` includes incomplete packaging, and `spare` counts vacant seats. If a separate remainder field is not needed, a pair of boundaries is sufficient in [Tranches](affine/Tranches.hence).

```text
invariant tranches * width <= issued
invariant issued < (tranches + 1) * width
```

One stored counter suffices for these examples. The getter computes a quotient or remainder when needed. With a fixed layout the same constraints determine the stored fields. A loose bound such as `loose <= size` can allow two answers. A tighter bound can leave some inputs without an answer. The verifier checks uniqueness and existence separately.

Run `python3 scripts/test_affine_ranges.py --linked --gas` to compare both layouts, test changes to rounding and updates, and check that Lean rejects a modified divisor. Anvil checks return values and physical storage after each transaction.

### Rounding a rounded value

[Rebate](affine/Rebate.hence) uses four bounds to determine two results. For every 11 gross units the protocol charges one fee unit. For every three fee units it credits one rebate unit. Both amounts depend on the new gross total, so splitting a deposit does not change the rebate. The first rebate appears at 33 units.

Run `python3 scripts/test_affine_chain.py --linked --gas` with the pinned Anvil. On the 27-call Rebate workload, storing only `gross` used 89 runtime bytes, 72,477 deployment gas and 664,360 call gas. Storing all three fields used 102 bytes, 75,291 deployment gas and 751,893 call gas. Each getter costs seven more gas in the compact layout. The test also covers a third rounding step, a different ordering and a combined divisor of 2²⁵⁶.

### Variable divider rounding

In [ProductBand](curves/ProductBand.hence), after taking `amount`, you have to choose the minimum integer reserve of `y`, at which the reserve production does not decrease.

```text
invariant k <= x * y
invariant x * y < k + x

external sell(amount: UInt) {
  require amount <= cap - x
  k = x * y
  x += amount
  y = ?
}
```

All right-hand sides of the transition read the state at the entry. In the field `k` will get the previous product, in `x` increased reserve. Invariants link **afterward** junction values. With a positive new `x`, they leave the only choice for the `y` to round up the `k / x`. The remainder of rounding in units of work is from zero inclusive to the new `x` exclusively. With precise division, the remainder is zero. The `k` field occupies a separate slot. Here the change of two reserves without fee and without external transfers of tokens is simulated.

[Boundary](curves/Boundary.hence) has a constant lower limit. In [Rate](curves/Rate.hence), the two inputs change the budget and number of units, while `units * rate <= budget` and `budget < (rate + 1) * units` set the rounding down. [Compiler](../../backend/auto_quadratic.py) looks for a couple of such limitations among power-to-two polynomials. The divisor can be the sum of fields and constants with non-negative coefficients. At the time of substitution, the values of all fields, except the desired, must be known. The formula requires an entire band width of one divisor. If you replace the strict sign with `<=`, two answers on the exact division will become possible and the rule will not work.

```sh
python3 scripts/test_auto_curves.py --linked --gas
```

The test changes the names, divisor terms, and multiplier order, checks bytecode in Lean, and checks the state after each Anvil call. In two negative examples, the test changes the instruction in the code being deployed and allows for a zero divisor in the transition. Both packages must be rejected.

For [ProductBand](curves/ProductBand.hence), it can be separately proved that the product of reserves does not decrease along any finite history of the verified bytecode.

```sh
hence build examples/auto/curves/ProductBand.hence .work/ProductBand --engine auto
hence prove examples/auto/curves/ProductBand.hence --nondecreasing 'x * y' --package .work/ProductBand --engine alpha
```

In [Boundary](curves/Boundary.hence), this property is broken. An increase in the first reserve by 1 gives the product 5 000 000 999 996, and the next increase on 999 999 returns it to 5 000 000 000 000. In `ProductBand`, both transitions are based on the product at the input. To check for this difference, add `--history` to the test command.

In [TwoWay](curves/TwoWay.hence), one formula serves both directions. `a` and `b` refer to selected reserves. `let` refers to numbers at the beginning of the transition. The compiler needs two slots for `x` and `y`.

```text
transition sell(a: storage UInt, b: storage UInt, amount: UInt) {
  require amount <= cap - a
  let k = a * b
  let width = a + amount
  a = width
  b = ? { k <= width * b && width * b < k + width }
}
```

Inside the curly brackets, only `b` indicates the desired value at the output. The other `UInt` names are calculated at the input. In particular, `a` inside the condition would still mean the original reserve. To refer to its new meaning, both lines use `width`. Local conditions are essential for a successful outcome. They don't add reasons to roll back the call. If the candidate does not meet even one condition, the certificate does not pass the test. For one unknown, up to 16 conditions through `&&` and up to 64 captured names are supported. Synthesis is limited by supported equations and precise rounding intervals.

The methods only change the numbers in the reserve model. A check in Anvil compares them to an independent calculation of the `amount * output / (input + amount)` payout rounded down. The [StoredBand](curves/StoredBand.hence) control version also stores `k` and `width`. On one 33 call sequence, the transition to local conditions reduced the code from 286 to 258 bytes, the deployment gas from 203 902 to 153 354, the gas of all successful calls from 820 845 to 751 789. Three failures in total cost the 71 056 in both versions.

```sh
hence build examples/auto/curves/TwoWay.hence .work/TwoWay --engine auto
hence prove examples/auto/curves/TwoWay.hence --nondecreasing 'x * y' --package .work/TwoWay --engine alpha
python3 scripts/test_auto_local.py --linked --gas
```

### Fractional fee and rounding

[FeeBand](curves/FeeBand.hence) takes all of `amount` into the `a` reserve. `(scale - fee) / scale`'s share is taken into account to calculate the payout. By default, the fee is 3/1000. The denominator `scale` is saved until the last division to round out only the final payout.

```text
let k = a * b * scale
let width = a * scale + amount * net
a += amount
b = ? { k <= width * b && width * b < k + width }
```

The condition gives a single integer remainder of `b′ = ceil(k / width)`, and from that you can get a precise change in the product of the reserves, where `a` and `b` are taken at the input.

```text
r = width * b′ - k
0 <= r < width
scale * ((a + amount) * b′ - a * b) = amount * fee * b′ + r
```

The `prove` test proves that `x * y` does not decrease on every finite history of the verified bytes. The rounding interval is included in the transition specification itself. The increment decomposition formula is verified on specific calls in Anvil along with an independent calculation of the payout through rounding down. This is a model of two numerical reserves up to `2^112 - 1`. There are no transfers of external tokens.

```sh
hence build examples/auto/curves/FeeBand.hence .work/FeeBand --engine auto
hence prove examples/auto/curves/FeeBand.hence --nondecreasing 'x * y' --package .work/FeeBand --engine alpha
python3 scripts/test_auto_fees.py --linked --gas
```

In `FeeBand`, after `width` is defined, replace the last two lines with the next.

```text
let gross = (a + amount) * scale
a += amount
b = ? {
  k + fee * amount * b <= gross * b &&
  gross * b < k + fee * amount * b + width
}
```

Here `gross` and `width` are bound by the equality of `gross = width + fee * amount`. If a search with a separate character for each `let` fails, the compiler reveals sums and multiplications by constants. Subtractions, divisions, and products of two variables remain separate expressions. Synthesis produces the same bytecode, and the verifier re-proves both boundaries and the property of history for the changed text.

The test changes the bet on 25/10000 and rearranges the factors. For each option, the history of its own bytes is checked. Substituting the code with a different fee should fail the verification, even if the work still does not decrease. Each option executes 36 calls, including three failures. In `FeeBand`, reuse of the denominator reduced the code from 308 to 288 bytes and gas cost when deployed from 164 188 to 159 860. Each successful exchange became cheaper for 22 gas. The amount for three reverts remained 71 056.

### Separate test of properties

```sh
hence prove examples/auto/Allocation.hence --nondecreasing fees --engine alpha
hence prove examples/auto/formulas/Seats.hence --constant 'total()' --engine alpha
hence prove examples/auto/Claim.hence --nonincreasing reserve --engine alpha
hence prove examples/auto/Product.hence --nondecreasing 'x * y' --engine alpha
hence prove examples/auto/Allocation.hence --nondecreasing fees --package .work/AllocationTest --engine alpha
python3 scripts/test_property.py --linked
```

[Claim](../../Hence/DSL/Property.lean) states that the state function is everywhere defined and satisfies the selected comparison at each allowable transition. For `--nondecreasing`, the value does not decrease, for `--nonincreasing` it does not increase, and for `--constant` it remains. This is true along any finite history. The selected comparison is included in the testable statement. The tester will reject the substitution even if the formula is unchanged. Two states of one history are compared. Comparing the results of different users in two different histories would require a different property. If you fail to find proof, the property remains open.

First, all methods and transitions allowed by invariants are considered. This test does not in itself establish the existence of an implementation. Separately, `--package` verifies `auto`’s initcode and runtime profile, links them to the same contract text, and applies [Runtime.histories](../../Hence/IR/Auto/Property.lean). From any correctly represented state, arbitrary inputs are allowed, causing addresses in the permissible range, a gas reserve and a change in transactions while maintaining the observed state. The immutability of revert is also taken into account for erroneous queries.

For [Initial](Initial.hence), it can be proved that for any amount given at creation, the remainder will never increase after deployment. At [Treasury](Treasury.hence), the change of treasury address saves the amount. [Properties.](../../Hence/DSL/FactoryProperty.lean) is linked to the entire source, including the constructor. The `amount` argument is only available when created. In the formula, use the field in which the amount is stored.

```sh
hence build examples/auto/Initial.hence .work/InitialProof --engine alpha
hence prove examples/auto/Initial.hence --nonincreasing held --package .work/InitialProof --engine alpha
hence prove examples/auto/Treasury.hence --constant funds --engine alpha
python3 scripts/test_property_factory.py --linked
```

Inside the `if` nested autoproof only takes into account active records and requirements. Repeated condition according to the initial values is analyzed once per path. For one method, up to 128 paths are allowed. If the expression is not computed, the truth of the opposite comparison cannot be inferred from it.

The test removes the lower bound on the product from the model before proving its non-decreasing. Separately, the revert is checked when changing the formula. Another test checks the non-decrease of `fees` from the transition equations, although there is no explicit formula in the method for this value.

### Additional optimization

The [npm CLI](../../docs/index.md#install-hence) includes Z3 and cvc5. Use either solver to suggest optimizations.

```sh
hence build examples/auto/Product.hence .work/ProductZ --smt z3 --engine alpha
hence verify examples/auto/Product.hence .work/ProductZ --engine alpha
```

With `--smt`, the solver may suggest removing the implicit verification. When `unknown` is answered, the check is maintained. Re-checking the package works without a solver. The [optimizer test](../../scripts/test_auto_smt.py) changes the denominator, compares the decisions of both optimizers and causes one of them to give a false answer for `cancel`. In the latter case, the Lean test must end in error.

Other tasks may require additional trust. [Matching](Matching.hence) from `left + right <= 100` needs to output `left * right <= 2500`. This is a nonlinear consequence. The following commands explicitly trust Z3 for that step.

```sh
hence build examples/auto/Matching.hence .work/MatchingZ --engine auto --trust z3
hence verify examples/auto/Matching.hence .work/MatchingZ --engine auto --trust z3
cat .work/MatchingZ/trust.json
```

`--trust native` allows native computation of Lean. `--trust z3` and `--trust cvc5` further allow the `unsat` answer of the selected solver to be used as fact. In `trust.json`, see `additional` for an actual list of the dependencies of the final theorem. For this example, with Z3 in the 16 list of `native_decide` results and one response with Z3. [CLI Guidelines](../../scripts/hence.md#solver-trust) describes retesting and limitations.

## What's being tested

1. [parser](../../scripts/Auto.lean) gets literal bytes of the source. `auto` profile takes 1 to 16 384 bytes. [Planner](../../backend/auto.py) selects the location of the data, the dispatcher, the order of calculation and verification.
2. [Generator](../../scripts/auto_proof.py) analyzes the instructions of the resulting runtime. For each branch, he constructs a proof of execution and a separate arithmetic problem over arbitrary inputs. Simplification and `omega` are used for this. The declarative model is working on `UInt`. For each machine operation used, it is necessary to justify the result.
3. [Checker](../../scripts/verify_auto.py) sets the target for the approved source, initcode, and runtime package regardless of the generator. Lean connects the proof from `AutoProof.lean` to it. ABI is checked against the result of the analysis. Dependences on standard Lean axioms are checked in strict mode. If `--trust` is selected, the policy and the dependencies actually used are further verified.
4. [Verified](../../Hence/IR/Auto/Deploy.lean) connects the source, creation, initial state, and [behavior](../../Hence/IR/Auto/Spec.lean) in arbitrary input from an acceptable state. The uniqueness of the method, revert in case of an incorrect request, static calls, the result, state change and saving invariants are checked. The execution model is limited to the supported Cancun part. The gas sufficiency condition is described in `Finished`.
5. [Frame check.](../../Hence/IR/Auto/World.lean) is in target `Delivery`. For any gas budget, Lean deduces the existence of the result `World.Execution.run` and associates it with the DSL transition, the ABI deflection, or the gas shortage. With gas shortages, there is proof of completion on a large budget. Revert, events and static mode are taken into account. `WorldReady` presuppositions specify the set code at the normal address, the allowable state, and the original slots values in 256 bits. The frame is open. The ETH transmission and the cost of entry relate to the caller.

Auto supports scalar state, entities and indexed relations. Fields start at zero unless initialized with constants, the creator’s address or constructor arguments. A method accepts up to seven ABI input words and returns at most one word. A `UInt` uses one `uint256` by default. A `UInt@{uint256, uint256}` input uses two words, high word first. See the [language guide](../../docs/language.md) for storage and ABI limits.

The profile supports assignments, increments and decrements, `require` with optional typed errors, events with up to three indexed fields and inference from linear invariants. A failed proof can indicate inconsistent requirements or a missing automation rule. See also [external reads](../static/README.md#read-a-certified-scalar-contract) and [balance and allowance ledgers](../ledgers/README.md).

[numerical](../rates/limits.md) has limitations on intermediate results and supported roundings. For [packing two fields in one slot](packing.md), set invariants boundaries and choose `--pack` or `--auto-pack`. When updating a contract, check for compatibility with [previous layout](../../scripts/hence.md#upgrades-without-data-migration).

To check for DSL edits and operand swapping, run `python3 scripts/test_auto.py --full`. ABI fields, error instructions, and event topics are swapped by `python3 scripts/test_auto_errors.py` and `python3 scripts/test_auto_events.py --linked`. [measurement](../../bench/auto.md) separately validates real transactions for the same examples.

## Owner at creation

In [Owner](Owner.hence), the expression `constructor() { admin = msg.sender }` assigns the owner to the immediate creator. If a contract is deployed by a factory, the address becomes the owner. No need for a first call from outside. In `nominate`, the same `msg.sender` indicates the sender of a new call.

The constructor can write the address of the creator in several address fields and set constants in other slots. You cannot initialize one field twice. Missed fields get zero values. For this example, Lean verifies a creation with an arbitrary sender, gas budget, amount, and access list. The Anvil test uses the same bytes with two senders, an exact deployment budget, and a budget one less.

```sh
hence build examples/auto/Owner.hence .work/Owner --engine alpha
hence verify examples/auto/Owner.hence .work/Owner --engine alpha
python3 scripts/test_auto_creator.py
python3 bench/auto_creator.py .work/Owner
```

## Constructor's argument

[Initial](Initial.hence) gets the number in `constructor(amount: UInt)`. [Guardian](Guardian.hence) gets the owner in `constructor(initial: address)`. The first owner may be an address other than the sender. Both examples resolve zero. Zero address in the Guardian prevents ordinary users from calling `nominate`.

In both examples, the constructor writes one input parameter into one declared field. It comes after the declarations and before the first method. The remaining fields get zeros. Invariants must be executed at any acceptable parameter value. The `UInt` parameter has an ABI `uint256`.

The `creation.hex` file contains the creation code prior to the argument. For Initial and the Guardian, you need to add exactly one word ABI, specified in `abi.json`, when sending a transaction to it. For example, the Python expression `creation_hex.strip() + amount.to_bytes(32, "big").hex()` gives a data field to Initial. In the Guardian, the address field is occupied by the lower 20 bytes. The contract will reject payment, incorrect length and non-zero senior 12 bytes of the address.

[Parameterized](../../Hence/IR/Auto/Parameter.lean) associates one image with arbitrary data at the end. For each valid argument, Lean derives a sufficient gas budget and post-created state. The Anvil test compares costs down to a unit of gas, including when the slot is heated.

```sh
hence build examples/auto/Initial.hence .work/Initial --engine alpha
hence build examples/auto/Guardian.hence .work/Guardian --engine alpha
hence verify examples/auto/Initial.hence .work/Initial --engine alpha
hence verify examples/auto/Guardian.hence .work/Guardian --engine alpha
python3 scripts/test_auto_parameter.py
python3 bench/auto_parameter.py .work/Initial .work/Guardian
```

## A few arguments

In [Treasury](Treasury.hence), the creator assigns the administrator and the treasury independently. Only the administrator gets the right to change the treasury. Field `founder` stores the address of the immediate creator.

```text
constructor(initial: address, amount: UInt, recipient: address) {
  admin = initial
  vault = recipient
  founder = msg.sender
  funds = amount
  rate = 25
}
```

At the end of the creation code are arguments in order of announcement. For example, for Treasury, it is three 32-byte words with an administrator’s address, amount and treasury address. Excess and missing bytes, payment and non-zero senior bits of any address result in a failure before the first entry. Allowed up to 16 parameters of types `address` and `UInt`. The field initializer can be a parameter of the appropriate type, a literal or `msg.sender`. One parameter can be written in several fields. Before entries, you can compare two different parameters of the same type through `require a != b` without a typed error. Instead of one of the addresses, you can specify `msg.sender`. Other conditions and arithmetic expressions in such a constructor are not yet supported.

In [Funded](Funded.hence), the constructor credits the sender `amount` to the `points` field, and the owner of the `who: address` parameter writes 47 to `locked`. Addresses may match. Both invariant `sum` are checked for all valid parameters. Missed fields remain zero. For multiple assignments via `=`, one field must explicitly specify which addresses are different.

In [Grant](Grant.hence), two owners get 40 and 60 points. Invariant sets their total.

```text
invariant sum(Wallet.points) = 100
constructor(first: address, second: address) {
  require first != second
  let a = Wallet(first)
  let b = Wallet(second)
  a.points = 40
  b.points = 60
}
```

If the addresses are equal, the constructor rejects the call until the first entry. Without `require`, the compiler will reject the source, because DSL does not allow two assignments to the same key, even at equal values. Three pairs of checks will be required for three owners. To get the creator the first charge, remove the `first: address` argument, write `require msg.sender != second`, and replace `Wallet(first)` with `Wallet(msg.sender)`. In ABI, only the `second` parameter will remain. You can check both versions in Anvil with the `python3 bench/auto_grant.py` command by specifying the catalog of the assembled version.

In [SharedGrant](SharedGrant.hence), the addresses can match. Two lines without `require` are enough for accruals.

```text
a.points += 40
b.points += 60
```

If the addresses are different, the owners will receive 40 and 60 points. If you match, the sole owner will receive the 100. It is possible to combine one `=` with several `+=`. The equation of each key adds all the accruals to the assigned base in any order. If the base is missed, it is zero when created. Before assembly, the compiler estimates the sum of potentially matching records from above. For the `UInt` argument, it takes into account the entire range of ABI. Building stops if at least one owner can get more `2^256 - 1`. The total amount at different addresses may be more. For example, in `require first != second`, the third address may match with the first or the second. For the three accruals `x`, `y`, `z`, the compiler checks the `max(x, y) + z` boundary. With a large number of owners, the check becomes more expensive, because the certificate considers options for matching addresses.

[General certificate](../../Hence/IR/Auto/Batch.lean) links the exact source bytes, the creation code, and the executable code. For an arbitrary sequence of bytes of arguments, it determines the result of the creation taking into account the gas budget and the access list. For each correct set of arguments, it provides a sufficient budget and proves initialization or rejection according to DSL. For `require` failure, the certificate only takes into account checks prior to the first match.

```sh
hence build examples/auto/Treasury.hence .work/Treasury --engine alpha
hence build examples/auto/TreasuryV2.hence .work/TreasuryV2 --layout-from .work/Treasury --engine alpha
python3 scripts/test_auto_batch.py
python3 scripts/test_auto_bank_constructor.py
hence build examples/auto/Funded.hence .work/Funded --engine alpha
python3 bench/auto_funded.py .work/Funded
hence build examples/auto/Grant.hence .work/Grant --engine alpha
python3 bench/auto_grant.py .work/Grant
hence build examples/auto/SharedGrant.hence .work/SharedGrant --engine alpha
python3 bench/auto_grant.py .work/SharedGrant --credits
python3 scripts/test_auto_batch.py --packages .work/Treasury .work/TreasuryV2
python3 bench/auto_batch.py .work/Treasury
```

In [TreasuryV2](TreasuryV2.hence), the announcement of fields and arguments is rearranged. With a new deployment, `previous` and `vault` receive the same address. When you update an old contract, `previous` gets zero, and `vault` keeps the value until the update. Starting `python3 scripts/test_auto_batch.py --linked` collects both versions in a time folder, checks for reboot, failure when changing the source, and proof of migration.

## Updating the contract with parameters

In [GuardianV2](GuardianV2.hence), an `previous` field appears for the address of the previous owner. Between the last call of the old version and the first call of the new version, the value of `admin` is stored, and `previous` is read as zero. The second version of the constructor is not started with such a replacement.

```sh
hence build examples/auto/GuardianV2.hence .work/GuardianV2 --layout-from .work/Guardian --engine alpha
hence upgrade examples/auto/Guardian.hence .work/Guardian \
  examples/auto/GuardianV2.hence .work/GuardianV2 --out .work/GuardianUpgrade.lean
python3 scripts/test_auto_parameter_upgrade.py
```

[Certificate of compatibility](../../Hence/IR/Auto/Version.lean) links both versions to their source code and bytecode. For any valid initial arguments, after any call history of the old version, it checks the retention of values and types of all the old fields, zero initialization of the rest, and execution of new invariants. Transitions between versions with different constructors are also checked. The model involves replacing the code between calls with storage at the same address. Replacement authorization, proxy mechanism and equivalence of different interfaces are not included in this certificate.

[A history of calls](../../Hence/IR/Auto/Transactions.lean) allows transaction boundaries before and after the upgrade. There is a persistent storage at the border. For each computed field, the compiler proves that its value is independent of the warming up of slots, the log, and other parts of the context that may change at that boundary.

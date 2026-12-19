# Fixed contracts in Lean

The `fixed` profile combines the constructor, views, state changes and events in a single file. [Settings.lean](Settings.lean) stores two bounds and a manager address. [Buckets.lean](Buckets.lean) distributes a fixed amount among three fields. Both examples omit tactics and proofs.

```sh
python3 scripts/hence.py explain examples/fixed/Settings.lean --engine fixed
python3 scripts/hence.py build examples/fixed/Settings.lean .work/Settings --engine fixed --trust native
python3 scripts/hence.py verify examples/fixed/Settings.lean .work/Settings --engine fixed --trust native
```

Only load a trusted local Lean file. Its commands run during parsing, including in `explain` and `verify`. The `build` directory must be empty or absent. During `verify`, the package files serve as data. The verifier regenerates the statement and proof from local sources, compares the files and checks the proof again in Lean.

### Choosing a revert error

In [SpendingLimit.lean](SpendingLimit.lean), `spent` starts at zero. The invariant `s.available + s.spent = s.total` uniquely determines its value after a debit.

```lean
  error Insufficient(address, uint256, uint256)
  error AboveLimit(uint256)
  error Zero()

  external spend(n : uint256) => do
    require (0 < n) else Zero()
    require (n ≤ s.available) else Insufficient(msg.sender, s.available, n)
    require (n ≤ 10) else AboveLimit(n)
    update s { available -= n, spent = ? }
```

The order of checks determines the answer. If 5 is left and 11 is requested, the caller will receive `Insufficient(msg.sender, 5, 11)`. If 12 remains, the same request will return `AboveLimit(11)`. The `error` declaration specifies the name and types in ABI. The certificate checks the selector and the arguments for revert. If you remove the second line of `require`, the attempt to write off more of the remainder will still end in revert. For `n ≤ 10`, the failure data is empty, as the built-in subtraction check will work.

[SpendingLimit.rules](SpendingLimit.rules) checks the consistency of the amount and the result of a successful call. In [Credits.lean](Credits.lean), the same mechanism works with the address table. When issuing tokens, the address of the recipient from the calldata is checked, when burning, the balance is taken by `msg.sender`. In both cases, the engine outputs `supply = ?` from the invariant `sumsTo`.

### Constructor argument length

By default, a constructor requires just as many bytes as it takes to encode an ABI argument. If additional data is allowed after it, pass `--allow-constructor-suffix` to `build` or `certify`.

```sh
python3 scripts/hence.py build examples/fixed/Limits.lean .work/LimitsPrefix --engine fixed --allow-constructor-suffix
python3 scripts/hence.py verify examples/fixed/Limits.lean .work/LimitsPrefix --engine fixed --gas
```

For [Limits](Limits.lean), you need two 32 byte words. With a flag, the constructor reads the first 64 bytes and ignores the rest. The number of additional bytes can be any within the 49 152 byte limit for all argument-creating code. Their transfer is accounted for in the transaction value. All checks of the arguments themselves and the prohibition on ETH translation are maintained. The composition of ABI, bytecode methods and their gas estimates remain the same.

`verify` and binding commands restore the `creation.hex` header mode, then reassemble and verify the package with the local source and verify the proof in Lean. Mode is specified in line `constructor arguments`. With the allowed suffix, the final JSON `--gas` further comprises `allowConstructorSuffix: true`, and the `Delivery` condition in `Expected.lean` includes `p.allowSuffix = true`. If a specific mode is required for publication, check it in the report or pin the `creation.hex` hash.

### Gas upper bound

Add `--gas` to `build` or `verify`. The last output line contains JSON with the hash of the verified bytecode, terms and dependencies of the proof. Same package composition. When tested, Lean reconnects the read and write tracks to bytes and DSL methods.

For each method, `entryFee` shows the price of passing the dispatcher and input checks when the selector matches, the calldata is allowed, the call value is zero and the free lock is free. For the hetters of the fields, `frame` includes the input and upper bound of `body` over all branches, including cold reads and revert when the index is out of the array. Beyond the valuation remain the base transaction price and deployment. The methods without estimating the entire call are `status: unknown` and `frame: null`.

For local writing in [Settings.lean](Settings.lean), the boundary of `frame` is `entryFee + 105 + body`. The reserve of 105 units of gas covers locking or recording rights. `body` includes checks for argument width, reading, writing, events, and output, including conditional revert or arithmetic error. The boundary assumes a direct call with a right to write, the correct width of the ABI arguments, the imaginability of the fields in the vault, and the execution of invariant at the input.

In [Schedule.lean](Schedule.lean), the getter `current` and the actions `schedule` and `freeze` use a single `ramp` function. Lean checks its code and every call location. The boundary for each method includes reads, time comparison, calculation of the rate and branches with an arithmetic failure. For action, `body` also includes the upper limits of the cost of recordings in cold slots and publishing events. The actual cost may be significantly lower. If the optimizer transfers the time check to the caller code, Lean also checks that the deadline has not yet arrived at the time of logging into the shortened function.

The following commands collect the package and re-receive the report during verification. The Anvil test checks both layouts. For each call that satisfies the evaluation conditions, the test limits the gas to `frame` plus the base price of the transaction and its data. It compares the result to the model, including events and post-revert state.

```sh
python3 scripts/hence.py build examples/fixed/Schedule.lean .work/ScheduleGas --engine fixed --gas
python3 scripts/hence.py verify examples/fixed/Schedule.lean .work/ScheduleGas --engine fixed --gas
python3 bench/toolchain.py
python3 scripts/test_fixed_ramp_gas.py
```

In [Collection.lean](Collection.lean), one report covers the local getter, balance reading, and payment. For external calls, `requests` lists signatures in strict order. The `prediction` field specifies how the answers are calculated. At `PredictedReads`, the initial state of the token is sufficient. With `PredictedMoves`, each step takes into account new balances and allowances after the previous transfer.

These assessments are valid for **Only on a successful path through the model** if conditions `token.conditions` are met. Bytes with `token.runtime.sha256` hash must be deployed at token addresses, and the state must satisfy `Calls.Ready`. Detailed [preconditions for gas sufficiency](#sufficient-gas-for-erc20-calls) matches `--funded`. The `--gas` command is not polling the network. The package retains the `abi-only` profile. For a separate token link certificate, use `link-token --funded`. If ABI or query order is not maintained, the method receives `unknown`, the rest of the scores are retained. In earlier packages without separate `readSemantics` and `moveSemantics` certificates, re-checking also leaves external methods without numerical evaluation.

```sh
python3 scripts/hence.py build examples/fixed/Collection.lean .work/CollectionFrame --engine fixed --gas
python3 scripts/hence.py verify examples/fixed/Collection.lean .work/CollectionFrame --engine fixed --gas
python3 scripts/test_fixed_token_gas.py --swaps
```

The latest test runs Anvil Cancun, crosses the boundaries with the calculation of `--funded` and checks both directions of exchange in [DistinctMarket.lean](DistinctMarket.lean) with two tokens.

### Independent token calls

The `--requests` parameter specifies specific inputs for methods with `prediction`. **By default, requests are independent.** Each starts with the client’s post-constructor state and the same initial balances and token allowances. To take into account the results of previous transactions, select [steady-state](#sequential-token-calls). Within one query, subsequent reads see the results of previous translations.

```sh
for name in Collection SharePool; do
  python3 scripts/hence.py build "examples/fixed/$name.lean" ".work/${name}Forecast" \
    --engine fixed --trust native --gas --requests "examples/fixed/$name.requests.json"
  python3 scripts/hence.py verify "examples/fixed/$name.lean" ".work/${name}Forecast" \
    --engine fixed --trust native --gas --requests "examples/fixed/$name.requests.json"
done
```

In [Collection.requests.json](Collection.requests.json), the contract has 7 units of token. The sender with the 400 address received 100 and allowed the contract to write off 100. Both `balance()` calls return 7, both `collect(100)`s pass. If you reduce the allowance to 99, the entire file will end up in error.

In [SharePool.requests.json](SharePool.requests.json), the pool 1000 X and 2000 Y. `quoteX(100)` returns 181. Inside `sellX(100, 181)`, the pool rereads the balance X after `transferFrom`, sees 1100 and sends 181 Y. The method returns an empty answer. At a minimum 182, the check will reject the file.

### Sequential token calls

With `"sequential": true` at the root of the file, each request receives the state of the client and tokens after a previous transaction. The call time has not decreased since the time of the constructor. Multiple requests may have the same time. If you skip `timestamp`, its value will be zero. After a positive time stamp, such a request is rejected.

```sh
for name in Collection SharePool; do
  python3 scripts/hence.py build "examples/fixed/$name.lean" ".work/${name}Series" \
    --engine fixed --trust native --gas --requests "examples/fixed/$name.sequential.json"
  python3 scripts/hence.py verify "examples/fixed/$name.lean" ".work/${name}Series" \
    --engine fixed --trust native --gas --requests "examples/fixed/$name.sequential.json"
done
```

In [Collection.sequential.json](Collection.sequential.json), a call to `collect(100)` increases the contract balance from 7 to 107. The sender balance and the debit authorization are zero. If you add another `collect(100)` at a later time, the check will reject the entire series.

In [SharePool.sequential.json](SharePool.sequential.json), the quote `quoteX(100)` before sale is equal to 181. After `sellX(100, 181)`, the reserves are 1100 X and 1819 Y. The repeated quote for the same 100 X is 151.

In [SharePool.lifecycle.json](SharePool.lifecycle.json), two participants call all 13 pool methods. In one series, you can alternate local operations with shares and calls to tokens. After `transferFrom`, the allowance for 25 shares remains. After adding liquidity, the second participant 401 has a share. He then makes two exchanges and withdraws his liquidity. The 850 shares remain in circulation.

[Autoprover](../../Hence/IR/Auto/Batch/ForecastSeries.lean) correlates each nested call with the DSL query and the token model response. After each transaction, it compares the contents of the slots to the balances and allowances of the model. Verification covers all keys from the initial distribution and the entire sequence, including those that do not read subsequent calls.

In this mode, the report contains `gas.token.requests.sequential = true`. The entire sequence warranty is valid on an **exactly `frame` at the input of each call** budget. For a transaction without an access list, set the `intrinsic + frame` limit. The sequence takes into account only the listed calls. In independent mode, the `sequential` field is not included in the report.

### Token call inputs and reports

In JSON, addresses are given integers up to 160 bits, sums, time and words of arguments up to 256 bits. All numbers are non-negative.

- The optional `sequential` field accepts only `true` or `false`. `false` is used by default.
- The `client`, `creator`, `args` and optional `timestamp` specify the address of the client, the sender, the words of the arguments, and the constructor’s time.
- For each record, `certifiedTokens` Lean builds the achievable state of the `Token.code` embedded token model. First, the `creator` token receives the entire issue of `10^24` units. Transfers from `transfers` and permissions from `approvals` are then executed in order. Token and client addresses must be different, non-zero and outside the precompilate range.
- For each `requests` element, specify `sender` and ABI `data` data in hex with `0x` prefix. The optional `timestamp` only applies to this call. The lost time is zero, even with the constructor’s time. Do not pass gas or expected answers.

The `gas.token.requests` report contains the SHA-256 file and `deployment`, the exact gas cost of creating **client**, taking into account the base cost of the transaction, data and code storage. A new address, zero payment, an empty access list, and arguments without a suffix are assumed. The constructor installs the client’s invariant. In `calls`, for each request, an adequate `frame` frame budget, `returns` response words, `requests` external call order, and `cells` token cells affected are indicated. The frame budget excludes the base transaction cost and calldata transfer.

Lean builds a specific client and token storage from input data. Slots separation verification covers distributions and all file requests for each token. For independent queries, proof guarantees success and an accurate response under any budget from `frame`. In both modes, Lean calculates the receipt when you start bytecode with exactly the `frame` budget. In the beginning, the addresses of the sender, client and precompilates are considered warm. A set of warm cells and transient storage are empty.

In example `sellX(100, 181)`, the client receives 94 741 gas. Of these, the execution costs 58 416. The `intrinsic` field adds 21 344 per transaction and data. That's `gross = 79 760`. After a limited return, `refund = 9 600` is decommissioned `used = 70 160`. `children` shows the transmitted and received bytes, limit and expense of each nested call. They're already in the `gross`. The `logs` field contains events in order.

To transfer the result to another state, you need to check the terms `gas.conditions` and `gas.token.conditions`, including the token code and the values of the cells. CLI does not poll the network and does not prove the history of token deployment. Methods with a proven order of token calls are supported. For packages with a common computing core, this mode is not available.

## Sharing a formula across methods

[Schedule.lean](Schedule.lean) sets the rate change between two times. The expression `let price := ramp s.initial s.target s.started s.deadline msg.time` calculates the rate at the input to the method. It is available in `view`, `external`, and `internal`, and does not add fields to storage or method in ABI. Each `let` is declared independently of the others, after the events and before the constructor. The parameters of the method cannot obscure these names.

Import `Hence.DSL.Fixed.Ramp` selects a narrow profile of the overall arithmetic function. The contract declares one `view` without argument, which returns the result of `ramp`. Actions with this calculation take `uint256` arguments and use the same operands until the state update. The order of declarations is arbitrary. In the same contract, field getters and local actions without interpolation can be added. For growth and decrease, the part of the interval traveled down is rounded down. When the deadline is reached, the target rate is returned. Errors in the arithmetic test interrupt the operation.

```sh
python3 scripts/hence.py build examples/fixed/Schedule.lean .work/Schedule --engine fixed --expected-calls 100 --call-weight freeze=70
python3 scripts/hence.py verify examples/fixed/Schedule.lean .work/Schedule --engine fixed
python3 scripts/hence.py prove examples/fixed/Schedule.lean --engine fixed --constant owner --package .work/Schedule
```

The last command separately checks the owner’s constancy and transfers the property to each step of the final history of direct calls after successful deployment. All three commands use a local trusted source. From the package directory, the checking code reads the data and checks it against the result of repeated generation.

In [Three variants of the Schedule](../../scripts/test_fixed_shared.py), two getters and `postpone` are added to the contract. The compiler chooses between a common word return portion and a separate `RETURN` for the frequently invoked method. The profile only affects the selection of bytes. The checker restores the layout from the package and does not use the call forecast.

With `--call-weight current=1200`, the compiler also considers an early return option. If `msg.time ≥ deadline`, just read the deadline and target rate. All four fields are read at the current interval. For comparison, the compiler assumes that the deadline is reached in one query out of ten, and estimates both missed reads at the price of a warm slot. It's a byte selection heuristic. The Lean checks both branches for any call time, including the exact set of slots that have become warm. When assembled without a forecast, the initial scheme is maintained.

`python3 -B bench/schedule.py --check --forecast` repeats [comparison](../../bench/results/schedule-forecast/README.md) with solc, Solar and Lithe on the same history. To measure, you need tools from `python3 bench/toolchain.py`.

```sh
python3 -B scripts/test_fixed_shared.py --mixed
python3 -B scripts/test_shared_exits.py --anvil
```

## Computed getters

In [Amounts.lean](Amounts.lean), the importation of `Hence.DSL.Fixed.Arithmetic` includes testable expressions in reading methods.

```lean
view total() : uint256 => checked (s.base + s.rate)
view scaled(x : uint256, y : uint256) : uint256 => checked (x * s.rate / y)
```

Each intermediate result must be placed in `uint256`. Negative difference, overflow or division by zero leads to revert. For example, for `scaled`, the value of the product is checked before the private is rounded down. In block `do`, you can name the intermediate result via `let v ← checked (...)`. The calculation retains the right to refuse even if the result is no longer used.

Within a single getter, the compiler can use the result of the repeated expression several times. For example, in `checked ((s.a + x) * (x + s.a))`, one field load and one checkable amount are sufficient. Permutation of operands is permissible for addition and multiplication. The grouping of operations is maintained, as the possibility of overflow depends on it. Lean verifies the final bytecode relative to the original expression.

If different operations read the same field or argument, the compiler compares the cost of reloading and saving a word on the EVM stack. For example, in `checked ((s.a + x) * (s.a - x))`, you can read `s.a` and `x` once, and then perform both checks and multiplications. With `x > s.a`, the call will still roll back. Words are reused only within a single getter call. The compiler limits the number of options considered and retains the original version if the gas saving requires an increase in body size.

In one contract, several such getters, common field getters, and local actions are allowed. `+`, `-`, `*`, `/`, state fields, integer constants, `uint256`, `msg.sender` and `msg.time` arguments are available for calculations. A profile requires at least one computable getter. Sharing with the `Ramp` profile or external calls is not yet supported.

```sh
python3 scripts/hence.py build examples/fixed/Amounts.lean .work/Amounts --engine fixed --gas
python3 scripts/hence.py verify examples/fixed/Amounts.lean .work/Amounts --engine fixed --gas
python3 -B scripts/test_fixed_calculations.py
```

The last command uses Anvil from `python3 bench/toolchain.py`. It verifies returns and reverts, allocating each call an exactly proven limit to the gas plus the base transaction cost. The boundary counts each reading as cold, so re-reading the same field in practice can cost less.

## Balances by address

In [Shares.lean](Shares.lean), the default `balance : UInt[address]` field is zero for each address. `invariant sumsTo s.balance s.total` covers all balance sheets. The author does not need to keep a list of participants. The value of `msg.sender` is taken from the current call frame. ABI of the `send(address,uint256)` method contains only the recipient and the amount.

```lean
external send(dst : address, n : uint256) =>
  update s { balance[msg.sender] -= n, balance[dst] += n }
```

Both deltas form a single translation, regardless of the order of writing. When the addresses match, the adequacy of funds is checked, then the balance is maintained. The sums must match syntactically. For complex expressions, you can enter a name via `let`. When there is a shortage of funds, the call reverts.

```sh
python3 scripts/hence.py build examples/fixed/Shares.lean .work/Shares --engine accounts
python3 scripts/hence.py verify examples/fixed/Shares.lean .work/Shares --engine accounts
```

The same [Shares.lean](Shares.lean) is assembled by the common `fixed` compiler. It supports the release and redemption on the `msg.sender` account along with the change of several scalar fields. For example, with `invariant sumsTo s.balance (s.base + s.total)` and fixed `base`, you can write `update s { balance[msg.sender] += n, total = ? }`. In [check-out](../../scripts/test_fixed_issuance.py), Lean also rejects bytecode with the substitution of slot recordings.

```sh
python3 scripts/hence.py build examples/fixed/Shares.lean .work/SharesFixed --engine fixed --trust native --gas
python3 scripts/hence.py verify examples/fixed/Shares.lean .work/SharesFixed --engine fixed --trust native --gas
```

The `accounts` profile supports exactly one `UInt` field and one `UInt[address]` field. Their names and order are arbitrary. The total amount is slot 1, the balance is slot `2 + address`. Verification covers zero initialization, ABI, and saving the sum in any finite direct call history after successful deployment off-precompilate addresses, including reverts and any gas reserve. The obligation to retain the amount is valid even if the invariant is missed. The additional invariant compiler must be removed from this property, otherwise the build will end in error.

`Expected.lean` shows the original description, specific bytes and test conditions, `Certificate.lean` shows the proof, and `Request.lean` shows the final theorem `delivered` with the invariant of the original contract. External calls and release restrictions are not yet supported. In an example, any address can call `joinPool` and issue shares.

To publish an event, add its declaration before methods and add `emit` to the update.

```lean
event Transfer(indexed address, indexed address, uint256)
external send(dst : address, n : uint256) =>
  update s { balance[msg.sender] -= n, balance[dst] += n }
    emit Transfer(msg.sender, dst, n)
```

In one update, one event is allowed. Arguments can be taken from the inputs of the method, `msg.sender`, `msg.time`, and constant. The compiler adds an event to ABI. When checking, bytecode Lean maps the entire log to the description, including the contract address, signature, indexed fields, and data. A successful translation creates a record, a revert saves the previous journal.

## Initial supply in Fixed

In [Points.lean](Points.lean), the person who created the contract gets all the output. When deployed through the factory, that's the address of the factory. Importing `Hence.DSL.Fixed.Balances` gives the `singleBalance` and invariant `sumsTo` function.

```lean
state supply : UInt
state balances : UInt[address]
invariant sumsTo s.balances s.supply

constructor(initial : uint256) =>
  return { supply := initial, balances := singleBalance msg.sender initial }
```

`singleBalance owner amount` sets the `amount` balance for `owner` and zero for the other addresses. The compiler supports initial crediting to the creator from the constructor's argument or constant. This does not require the circumvention of addresses. Invariant associates the sum of all balances with the issue.

In `update`, you can leave one change to the output from invariant. For example, in [Points.lean](Points.lean), the output is saved when translated.

```lean
invariant sumsTo s.balances s.supply

external transfer(dst : address, n : uint256) : bool =>
  update s { balances[msg.sender] -= n, balances[dst] = ? }
  emit Transfer(msg.sender, dst, n)
```

Debit `n` implies crediting `n`. Both records refer to the same transition. When the addresses match, the balance is maintained, but the sender still needs to have `n`. You can write `balances[dst] += n, supply = ?` for release, `balances[msg.sender] = ?, supply -= n` for combustion. The [Permissions.lean](Permissions.lean) also shows a separate deletion of the limit. Invariant balances do not define limits.

The compiler searches for the only suitable `sumsTo` condition in invariants, including inside `∧`. To translate, it is enough to specify the debit through `-=` and write `balances[to] = ?`. The total sum can be an expression, e.g. `sumsTo s.balances (s.issued - s.retired)`, if the translation does not change its terms. In the release and combustion, one component can be changed with a factor of +1, for example, `total` in `s.opening + s.total`.

Two unknowns in the same amount, competing invariants and assigning an absolute value instead of changing it, make an error. The verification of the conservation of the amount remains in the certificate. When executed, EVM does not go over the bills.

For ordinary `UInt` fields, the equation of sums is appropriate. For example, reservations in [Budget.lean](Budget.lean) can be written shorter.

```lean
invariant s.available + s.reserved + s.paid = s.total

external reserve(n : uint256) : bool => do
  require (msg.sender = s.controller)
  update s { available -= n, reserved = ? } emit Reserved(msg.sender, n)
```

Here the compiler outputs `reserved += n`. If the fields are on different sides of equality, the signs are the same. For example, `s.issued = s.free + s.locked` of `free -= n, issued = ?` follows `issued -= n`. The computed record undergoes the same boundary checks as the explicit one. The bytecode of both options is the same.

In equality, fields and numerical constants can be added. An unknown field must occur once, and exactly one other term must change through `+=` or `-=`. According to the difference `UInt`, it is not always possible to restore operands, so the compiler does not use such equality for output.

`Points` provides `totalSupply`, `balanceOf` and `transfer`. A successful translation returns `true` and publishes `Transfer`. Even when translating, you need a balance. [Token.lean](Token.lean) adds a table of `UInt[address, address]` allowances with zero initial values and methods `allowance`, `approve`, `transferFrom`. The `approve` call replaces the limit and publishes `Approval`. Translation by allowance reduces the limit, except for the maximum `uint256` (`unless max`).

```sh
python3 -B scripts/hence.py build examples/fixed/Points.lean .work/Points --engine fixed --trust native --gas
python3 -B scripts/hence.py verify examples/fixed/Points.lean .work/Points --engine fixed --trust native --gas
python3 -B scripts/hence.py build examples/fixed/Token.lean .work/Token --engine fixed --trust native
python3 -B scripts/hence.py verify examples/fixed/Token.lean .work/Token --engine fixed --trust native
python3 -B scripts/test_fixed_credit_replay.py .work/Token
```

For `Points` and `Token`, you can specify the translation opt-out. Declare `error Insufficient(address, uint256, uint256)` next to the events and replace the `transfer` method.

```lean
  external transfer(dst : address, n : uint256) : bool => do
    require (n ≤ s.balances msg.sender) else Insufficient(msg.sender, s.balances msg.sender, n)
    update s { balances[msg.sender] -= n, balances[dst] += n }
    emit Transfer(msg.sender, dst, n)
```

With insufficient balance, the caller receives his address, the available amount and the size of the transfer. This also works when the addresses are matched. Without `require`, the remainder check is saved and the failure data is empty. The autoprover checks the exact bytes of the error and the ranges of its arguments in the failure branch. This extension applies to direct translation. The `approve` and `transferFrom` have the same shape without the explicit `require`.

For `Points`, the [Timed.Total](../../Hence/IR/Auto/Batch/Total.lean) theorem covers any finite history of direct calls after successful off-address creation of precompiles, including reverts and arbitrary gas reserves.

For `Token`, the [PairHistory.Total](../../Hence/IR/Auto/Batch/PairHistory.lean) theorem additionally requires that all pairs used (owner, permission recipient) enter the same area and different pairs in it occupy different storage keys. These conditions are listed in `assumptions.json`. For a given set of queries, they can be checked through [`--pair-scope`](#transferring-shares-with-an-allowance). The condition of conduct of external contracts automatically removes the proof of [Coverage.NoPeers](../../Hence/IR/Auto/Batch/LocalSeries.lean).

The last command re-checks the `Token` certificate and requires five design changes to be rejected, including a recipient swap and a balance offset. These checks are included in `python3 -B scripts/compiler_regressions.py --linked` and work without Anvil. With `FIXED_ANVIL=1`, `Token` calls to Anvil are additionally executed.

## Dispatch gas costs

`fixed` and `accounts` profiles support load optimization. If you know the expected number of contract calls over the life of the contract, pass `--expected-calls N` to `build` or `certify`.

```sh
python3 scripts/hence.py build examples/fixed/Buckets.lean .work/Buckets100 --engine fixed --expected-calls 100
python3 scripts/hence.py verify examples/fixed/Buckets.lean .work/Buckets100 --engine fixed
```

For 1–3 methods, the compiler selects the order of linear comparisons. For 4–22 methods, it also compares a regular dispatcher and additional index tables, where the basket has no more than two selectors. For 23–64 methods, he compares a regular table with variants of up to eight selectors in the basket. In this range, the line manager no longer guarantees that the general revert address will fit in one byte. The goal is to minimize the cost of deploying and dispatching `N` Cancun requests among the options considered. With equality, a lower average call expense is preferred.

For local contracts with multiple methods of reading fields or arrays, the compiler also compares two variants of word return. For rare calls, the common block `SLOAD` and `RETURN` are more profitable. Each method has its own checks and calculation of the slot number. With frequent calls, a separate return in each method can pay off the increase in bytecode. When selecting the compiler takes into account the size of transitions after layout and considers the references to the known method successful. If the call is rejected before reading the slot, it does not pay for the word return.

Without weights, the compiler considers all methods to be equally probable. To set your profile, repeat `--call-weight` for each method or unknown selector. For example, `--call-weight move=8 --call-weight 0xdeadbeef=2` sets eight calls to `move` and two failures on an unknown selector. If `--expected-calls 500` is specified, the 8 to 2 ratio is retained for 500 calls. If the number of calls is not specified, it is equal to the sum of the weights. Missed weights are zero.

At a given weight, the compiler evaluates each allowable table according to the actual forecast. Two tables with the same cost of successful calls can handle unknown selectors differently. In [13-test](../../scripts/test_fixed_weights.py), reducing the number of comparisons saves 2 200 gas by the weighted sum of 675 calls. An additional four bytes cost 864 gas when created. The verifier doesn't need a forecast. It re-builds the table on the method declarations and requires exact code matching, including transitions when failure.

Take the first four bytes of calldata to count. Supplement **right-hand** with zeros for short data, for example, `0x1234` gives `0x12340000` and empty input gives `0x00000000`. Match with a well-known selector is always taken into account by the name of the method, even in case of subsequent failure. The compiler will reject the hexadecimal designation of the known method and repeat one selector. For an unknown selector, the length of the chain of comparisons to failure is taken into account. Frequent methods are tested first on the line list and inside each basket. The calculation does not include the return of gas for changes in storage and the effects of different gas residues in recipients. On a real load, a separate method can rise in price.

The `--expected-calls 0` minimizes deployment costs. Without both flags, the previous choice with the priority of quick calls is valid. Outside the 1–64 range, the compiler skips the `--expected-calls` setting and rejects explicit weights. For `verify` and `prove --package`, you do not need to reconfigure. The verifier reassembles the variants from the source if the bytes differ from the usual variant and checks the selected package in Lean.

[Example of 24 methods](../../tests/FixedWideProfile.lean) checks for frequent reads, recordings and a rare unknown selector. Run `python3 -B scripts/test_fixed_wide_profile.py` to build, recheck without weights and check for failure when changing the transition address in both images.

## What the developer specifies

In [Count.lean](Count.lean), the state, interface, and transitions are all in one declaration.

```lean
import Hence.DSL.Fixed.Contract
open Hence DSL.Fixed DSL.Fixed.Concise

contract Count (s, _msg) {
  state total : UInt
  view count() : uint256 => s.total
  external increase(n : uint256) => update s { total += n }
}
```

The file is called the same as the contract. The two names in brackets denote the state at the input and the context of the current call. They're not in the ABI. The parameters of the method and the constructor cannot hide these names. All fields missed in the constructor are zero. In the absence of a constructor, all fields are equal to zero. The rule is different for updating. The missed field retains its value.

In [debit](../../scripts/test_fixed_action_reads.py), the method checks the remainder and executes `update s { liquid -= n, previous = s.liquid }`. The `previous` field receives the remainder of the **before** debit. In a local method without external calls, the compiler can read the field once and leave a value on the stack for checks, arithmetic, recordings, and events. He chooses this option if the body of the method does not grow and the successful call does not rise in price. Early rejection can cost a few extra units of gas to copy a word. Running `python3 -B scripts/test_fixed_action_reads.py` checks both variants with `--gas` and measures execution in Anvil.

To calculate the intermediate value with overflow check, import `Hence.DSL.Fixed.Contract` is enough. In [postponing](../../scripts/test_fixed_staged.py), the `let atTime ← checked (msg.time + 7200)` record sets the run time. `update` then uses it for both the state field and the indexed event argument. The `python3 -B scripts/test_fixed_staged.py --anvil` launch verifies two implementations of this contract in Lean and compares the cost of placement, field recording and events on Cancun.

[Buckets.lean](Buckets.lean) has a constructor, an invariant and an indexed event. Each string of `invariant` adds another requirement. `event Updated(indexed address, uint256)` has an `Updated(address,uint256)` signature, the first argument falls into the journal topic. `view available() : uint256 => s.left` is enough to read the field.

[macro](../../Hence/DSL/Fixed/Contract.lean) is disclosed in the same definitions of `State`, `init`, `methods`, `events`, and `invariant` that can be written explicitly. In the [Settings](Settings.lean) expanded record, the default zero field is declared as `low : Nat := 0` in Lean. Lean will reject the field pass without the default value. The order of the fields determines the slots numbers. Outside the record, all slots must be zero after creation.

In [Settings](Settings.lean), the constructor sets `low = 0`, and the upper limit is derived from the argument. Autoprover must install invariant after creation and after each successful transition. Removing `n ≤ s.high` from `setFloor` breaks the proof. Invariant itself does not add instructions to EVM. The condition `require` is part of the executable logic. Without an announcement, `invariant` remains a state presumption check and ABI.

```lean
external configure(who : address, n : uint256) => do
  require (msg.sender = s.manager ∧ s.low ≤ n)
  update s { manager = who, high = n } emit changed(who,n)
```

ABI gets `who` and `n`. The context of `msg` in `creation` refers to the creation of a contract, in `api` to the current call. The value of `s` is the same for all transition expressions, including event arguments. Missed fields are retained. In `update s { left = s.right, right = s.left }`, the values change places regardless of the order of writing. Two assignments of the same field in the same block give a compilation error.

```lean
external move(n : uint256) => do
  require (msg.sender = s.manager)
  update s { left -= n, right += n }
```

If you don't have enough funds or a word overflow, the whole transition is rejected. To use the calculated result several times, call it `let`, as in `Buckets.move`. List `events` specifies valid events with `indexed` types and flags.

## External read

[OracleCache](OracleCache.lean) shows the balance of this contract in ERC-20 and saves the image on request.

```lean
view live() : uint256 => readWord s.token "balanceOf" [msg.self]
external sync() => do
  let amount ← readWord s.token "balanceOf" [msg.self]
  update s { cached = amount }
```

```sh
python3 scripts/hence.py build examples/fixed/OracleCache.lean .work/OracleCache --engine fixed
python3 scripts/hence.py verify examples/fixed/OracleCache.lean .work/OracleCache --engine fixed
python3 scripts/hence.py prove examples/fixed/OracleCache.lean --engine fixed --constant token
python3 scripts/test_oracle_cache.py .work/OracleCache
```

The compiler outputs the `balanceOf(address)` signature from the request. The call is made via `STATICCALL`. Only one word is accepted in 32 bytes. Any value is permissible. A call error or other response length results in a revert. During `sync()`, only `asset()` is allowed. It returns the token address unchanged on each execution prefix. `stored()`, `sync()` and `live()` calls are rejected. During `live()`, attached reading is allowed. The value of the image may become outdated immediately after the call is completed.

The `prove` command above checks the property of the model itself. To transfer the property to the call history through `prove --package`, assemble a separate package from `build --guarded`. It also blocks `asset()`. An example with two external calls is found in [SelectivePay](SelectivePay.lean). See [choice of defense](../../docs/reentrancy.md#locks-and-exceptions) for details.

In `view`, you can perform several requests in a row. The address of each contract is taken from the state field. An `state token : address` is enough for him. If the field is of type `UInt`, its width must be guaranteed by invariant. You can send `msg.self`, `msg.sender`, client parameters (up to seven `address` or `uint256`) inputs, the result of a previous reading or calculation of `checked`. For intermediate numbers, the argument type in the outer ABI must be `uint256`. To record a picture through `sync`, one request is supported, saving the answer to one field.

[VaultPreview](VaultPreview.lean) reads the number of shares of the owner, subtracts the redeemable shares and transfers the balance to `convertToAssets`. If the share is not enough, the execution stops after the first reading. At the end, the method compares the resulting amount with the answer `totalAssets()`. The order of requests and the terms of early revert are included in the bytecode verification. The chain must be set statically and be laid within the available depth of `DUP` for the values used.

[ReserveQuotes](ReserveQuotes.lean) reads both reserves through `balanceOf` for each exchange direction. Both quotes use the same formula. The compiler compares the total body deployment to individual copies based on the number of calls forecast. [Measurements on Cancun](../../bench/results/reserve_quotes/README.md) includes both quotes and cost of creation.

```sh
python3 scripts/hence.py build examples/fixed/VaultPreview.lean .work/VaultPreview --engine fixed --trust native
python3 scripts/hence.py verify examples/fixed/VaultPreview.lean .work/VaultPreview --engine fixed --trust native
python3 scripts/test_vault_preview_evm.py .work/VaultPreview
```

[RemoteQuotes](RemoteQuotes.lean) calculates two quotes according to the formulas Uniswap V1. One reserve is stored in the contract, the second is read through `balanceOf`. Verifications to `readWord` are performed before accessing the token. After reading, you can use `require` and `checked` for addition, subtraction, multiplication, and integer division. Lean checks that when overflowing, negative difference or dividing by zero, the call reverts. For `quoteOut`, a unit is added even when divided without a remainder.

In the example, there is no asset exchange. The property of the quote is proven for any answer that satisfies ABI. The reliability of the balance returned by the token requires a separate condition or certificate of the token.

In `quoteOut`, the `n < y` condition ensures that `y - n` is positive. The compiler uses this property in subtraction and division, and also takes into account the boundaries of the particular when adding a unit. To multiply by a non-zero multiplier, you can check the overflow by one division and comparison. Autoprover re-justifies these abbreviations by executable bytes. [Measurements on Cancun](../../bench/results/remote_quotes/README.md) compares both quotes with solc, Solar and Lithe.

[AdjustedBalance](AdjustedBalance.lean) shows how to send an address from ABI to `balanceOf`, use a different argument in arithmetic, and store a value separately through `sync`.

```sh
python3 scripts/hence.py build examples/fixed/RemoteQuotes.lean .work/Quotes --engine fixed --trust native
python3 scripts/hence.py verify examples/fixed/RemoteQuotes.lean .work/Quotes --engine fixed --trust native
python3 scripts/test_remote_quote_evm.py .work/Quotes
python3 bench/remote_quotes.py .work/Quotes
```

[AllowanceCache](AllowanceCache.lean) transmits two addresses to `allowance(address,address)`. The owner is the sender of the current call, the recipient of the permission is the contract itself. The `cached` field contains the last general picture. The image can not be used as confirmation of the permission of another sender.

[AllowanceQuery](AllowanceQuery.lean) allows you to read the allowance of an arbitrary pair of addresses. The `live(owner, spender)` method transfers both addresses to the token, and `sync(owner)` uses the client itself as `spender`. The autoprover checks the width of all input addresses before accessing the token, including when the method body uses only part of the arguments.

The `assumptions.json` package contains slots numbers, selectors, argument sources, and verification terms. [Timed.TotalWithPeers](../../Hence/IR/Auto/ExternalLifetime.lean) requires `Coverage.SupportedSeries` for bytes installed after creation. This means that the EVM can perform child calls, including reverts. The validity of the ERC-20 response remains outside the `abi-only` profile. A similar condition is included in the proof of property and continuation after migration with external calls.

### Quotes and transactions

[QuotedMarket](QuotedMarket.lean) specifies the maximum payout on the provision clause once in `internal price(first, reserve, received) : UInt`. The internal determination may be terminated by `return` or by calling another internal determination with the result. The early `return` is not yet supported. There are four methods in ABI. Quotes use the transferred amount, and transactions measure the replenishment by the difference between the two balances. If the token credits less than the requested, these results may vary.

When predicting 100 calls, the compiler allocates a common block of arithmetic. The quote gives him an argument from the calldata, the deal is the difference between the two `balanceOf` answers. If the formulas differ in the coefficient or order of the operands, the calculations remain separate. The tester retraces both branches on the finite bytes. [Selection mechanism](../../backend/fixed_formula.py) is not included in the trusted computing base.

In [QuotedMarket.rules](QuotedMarket.rules), the roles of the two ERC-20s are specified separately, their different addresses are different, the coefficient for each exchange direction is specified, and the requirement to check the gas supply.

```sh
python3 -B scripts/hence.py certify examples/fixed/QuotedMarket.lean .work/MarketFlow \
  --engine fixed --trust native --expected-calls 100 --rules examples/fixed/QuotedMarket.rules
lake env lean --trust=0 .work/MarketFlow/RoleLink.lean
python3 -B scripts/test_quoted_market_evm.py .work/MarketFlow/package
```

Specify a new directory for `certify`. The command publishes a package of creation and execution bytes, a common `RoleLink.lean` certificate, and a trusted computation report only after successful validation of all claimed properties. The basic package requires an `Coverage.SupportedSeries`. A common certificate links orderly reads and translations to the ERC–20 code, checks different addresses at creation and payout rules for both directions in a successful transaction. Requires the match of the installed code, the correct initial representation of the state of the tokens and the separation of the keys of the storage. The success of each transaction is not guaranteed.

At this forecast, the sufficient gas at the input to the frame is 14 568 for each quote, 94 646 for `sellX` and 94 657 for `sellY`. These boundaries include the `Calls.Ready`, a successful model prediction, allowable input and call depth, free locking, and the necessary write rights. [Measurements on Anvil](../../bench/results/quoted_compilers/README.md) separately shows the actual gas cost, including the price of the transaction itself.

### Adding and withdrawing liquidity

[LiquidityMarket](LiquidityMarket.lean) adds to the four methods the exchanger `seed`, `addLiquidity`, `removeLiquidity` and `totalShares`. The shares are represented by a separate ERC-20 with a fixed output. Before the first `seed`, you need to transfer the entire `shares` issue to the pool. With a zero stake counter, the pool checks `balanceOf(pool) = totalSupply()`, accepts positive contributions from both assets, and issues one share for each X unit.

For additional shares, the pool rounds up the required contributions and checks the user’s maximums. When the shares are returned, the pool rounds the payouts down and checks their positivity and set minimums. New shares can only be obtained from available stock. A direct transfer of the `shares` pool to bypass the `removeLiquidity` leaves the `totalShares()` unchanged. Therefore, the counter may differ from the number of shares on the hands of users.

```sh
python3 -B scripts/hence.py certify examples/fixed/LiquidityMarket.lean .work/LiquidityFlow \
  --engine fixed --trust native --expected-calls 100 --rules examples/fixed/LiquidityMarket.rules
python3 -B scripts/test_liquidity_market_evm.py .work/LiquidityFlow/package
```

[LiquidityMarket.rules](LiquidityMarket.rules) adds a third `shares` role and checks all three pairs of addresses. For both exchanges, [rule](../../Hence/IR/Auto/Batch/RoleProduct.lean) associates the successful `sellX` and `sellY` with actual changes in pool and trader balances. The payout is positive, reaching a predetermined minimum and [maximum at 997/1000 coefficient](../../Hence/DSL/Fixed/ProductBound.lean). The production of reserves does not decrease during such an exchange.

[Liquidity rule](../../Hence/IR/Auto/Batch/RoleLiquidity.lean) examines both assets independently, let `n` be the number of shares from the first argument, `S` be the value of the `supply` field when entering the method, and `R` be the corresponding `balanceOf(pool)`'s response in that call.

| Line in the rule file | Transfer amount `q` on success | Post-call meter. |
| --- | --- | --- |
| `liquidity add addLiquidity coinX coinY shares supply` | Minimum integer `q ≥ 0` with `n·R ≤ q·S`, no higher than a predetermined maximum | `S + n` |
| `liquidity remove removeLiquidity coinX coinY shares supply` | Maximum integer `q ≥ 0` with `q·S ≤ n·R`, positive and not below a predetermined minimum | `S − n` at `n ≤ S` |

For a successful call, Lean infers the positivity of `n` and `S` and associates both sums with three validated transfers in the same call. To identify `balanceOf` responses with actual balances, you need a verified token code, a correct representation of their state and key sharing. The rule does not cover `seed`.

The certificate verifies compliance with bytecode DSL for all eight methods, including the order of token accesses. To argue that rounding will never reduce future payout to another participant, separate proof is needed on sequences of contributions, withdrawals, and direct transfers.

Direct call sequences are checked after successful creation with the same terms about the code and state of tokens and key sharing as for QuotedMarket. Rule [funded](#sufficient-gas-for-erc20-calls) covers methods with external requests. The local `totalShares()` doesn’t have a budget. The second command reproduces specific scenarios in the Anvil Cancun. [Comparison with solc, Solar and Lithe](../../bench/results/liquidity_compilers/README.md) covers creation and 31 call with the same bytes.

## Internal pool shares

In [PoolShares](PoolShares.lean), there are two external tokens. The shares belong to the addresses and are stored in the pool contract. To increase the caller's balance and the total number of shares after two confirmed contributions, it is enough to specify both changes.

```lean
state supply : UInt
state shares : UInt[address]
invariant sumsTo s.shares s.supply

external seed(ax : uint256, ay : uint256) => do
  require (s.supply = 0 ∧ 0 < ax ∧ 0 < ay)
  requireTrue s.coinX Asset.transferFrom(msg.sender, msg.self, ax)
  requireTrue s.coinY Asset.transferFrom(msg.sender, msg.self, ay)
  update s { shares[msg.sender] += ax, supply += ax }
```

The constructor specifies the token addresses. All balances and the counter are initially zero. Invariant [sumsTo](../../Hence/DSL/Fixed/Balances.lean) covers all addresses. You do not need to list them or check the amount in EVM. In this profile, one `UInt[address]` table is the last. The balance slot is equal to the number of preceding fields plus the address. After confirmed external calls, you can change the balance of the current frame `msg.sender`. Any address can be given for reading.

The local transfer of shares is set by two deltas, and the `event` announcement is placed next to the contract fields.

```lean
  event Transfer(indexed address, indexed address, uint256)

  external transfer(dst : address, n : uint256) : bool =>
    update s { shares[msg.sender] -= n, shares[dst] += n }
      emit Transfer(msg.sender, dst, n)
```

If successful, the method returns `true`. Remove the `: bool` for an empty answer. The event can also be omitted. The transfer itself checks the adequacy of funds and maintains the balance. The order of two deltas in the source is free. The code debits funds before reading the recipient's balance, without external call between transactions. Invariant amounts are saved for all addresses. This entry does not include zero address restrictions and support for ERC-20 allowances.

[Translation test shares](../../scripts/test_mobile_pool_evm.py) adds this method to PoolShares, then checks on Cancun that the new owner can repay the shares.

```sh
mkdir -p .work
python3 -B scripts/test_mobile_pool_evm.py --source --ack > .work/MobilePool.lean
python3 -B scripts/hence.py certify .work/MobilePool.lean .work/MobilePool \
  --engine fixed --trust native --expected-calls 100 --rules examples/fixed/PoolShares.rules
python3 -B scripts/test_mobile_pool_evm.py --ack .work/MobilePool/package
```

Local methods can change the scalar fields of the same contract. In [FixedVaultAdmin.lean](../../tests/FixedVaultAdmin.lean), the `handoff` method changes the manager after checking the sender. The autoprover checks the safety of the entire balance and reuses the proven semantics of the method when calculating the gas boundary. The `python3 -B scripts/test_fixed_vault_admin.py --anvil` command checks for a change of manager between two replenishments and a revert to the previous manager. The second variant of the test adds a translation with the `true` answer next to `handoff`, which has an empty answer. Each call receives a gas limit calculated for it.

```sh
python3 -B scripts/hence.py certify examples/fixed/PoolShares.lean .work/PoolShares \
  --engine fixed --trust native --expected-calls 100 --rules examples/fixed/PoolShares.rules
python3 -B scripts/hence.py verify examples/fixed/PoolShares.lean .work/PoolShares/package \
  --engine fixed --trust native --gas
python3 -B scripts/test_pool_shares_evm.py .work/PoolShares/package
```

In [rules](PoolShares.rules), the `shares[msg.sender]` entry connects the local table to the caller, and each successful transition checks the balances of the other participants.

| Rule. | The condition for a successful call |
| --- | --- |
| [seed](../../Hence/IR/Auto/Batch/RoleSeed.lean) | The output was zero. Both contributions are positive and confirmed in the order of X, Y. Issued exactly `ax` shares. |
| [add](../../Hence/IR/Auto/Batch/RoleShares.lean) | Both contributions are rounded up within highs. Caller balance and output increased by the number of shares requested. |
| [remove](../../Hence/IR/Auto/Batch/RoleShares.lean) | Both payouts are rounded down and positive, both minimums are met, exactly the number of shares requested is written off. |

`RoleLink.lean` combines these properties with verification of bytecode, the two directions of exchange, and the token code. Proof refers to the supported direct calls after successful creation. To interpret the responses of tokens, they need their verified images, a correct representation of the initial state and the separation of the keys used. At zero output, there may already be tokens at the pool address. Rights to such balances and the effect of rounding on future payments require separate terms.

`--gas` provides sufficient gas budgets at the input frame under the conditions specified in the report. [Stand Cancun](../../bench/results/pool_shares_compilers/README.md) measures the actual expenditure on receipts. The Fixed constructor requires exactly two arguments without unnecessary bytes. In this comparison, the other builds allow for a suffix. Methods after creation allow suffixes for all builds.

Another example with the same invariant is [AssetVault](AssetVault.lean), where `mint` and `burn` change balance and output by the same number once the ERC–20 translation is confirmed.

```sh
python3 -B scripts/hence.py certify examples/fixed/AssetVault.lean .work/AssetVault \
  --engine fixed --trust native --link-token --funded
python3 -B scripts/test_asset_vault_evm.py .work/AssetVault/package
```

### Transferring shares with an allowance

The [SharePool](SharePool.lean) 13 methods. The contract maintains balances and permits, issues and redeems shares, exchanges two external tokens. The amount of balances must match with the issue. For permissions, it is enough to add one table to the state and describe its reading and two transitions.

```lean
state limits : UInt[address, address]

view allowance(owner : address, spender : address) : uint256 => s.limits owner spender

external approve(spender : address, n : uint256) : bool =>
  update s { limits[msg.sender, spender] = n } emit Approval(msg.sender, spender, n)

external transferFrom(owner : address, dst : address, n : uint256) : bool =>
  update s { shares[owner] -= n, shares[dst] += n, limits[owner, msg.sender] -= n unless max }
  emit Transfer(owner, dst, n)
```

By default, all permissions are zero. If the owner and the recipient match, the balance does not change, the adequacy of funds is still checked. The final limit is going down. Reservation `unless max` retains a allowance equal to the maximum `uint256`. Without this reservation, debit shall apply to all values. The order of deltas within `update` does not specify the order of operations of EVM.

```sh
python3 -B scripts/hence.py certify examples/fixed/SharePool.lean .work/ShareScope \
  --engine fixed --trust native --expected-calls 100 \
  --pair-scope examples/fixed/SharePool.calls.json
python3 -B scripts/hence.py verify examples/fixed/SharePool.lean .work/ShareScope/package \
  --engine fixed --trust native
python3 -B scripts/test_share_pool_evm.py .work/ShareScope/package
```

In [list](SharePool.calls.json), for each call, specify `from` as 20 bytes and `data` as arbitrary bytes, both in hex with `0x` prefix. The `value` field allows for an integer or hex, by default 0. Enable direct calls to the contract being audited. For the last command, you need an Anvil.

* `package/Request.lean` connects creation and execution to the original model. [PairHistory.Total](../../Hence/IR/Auto/Batch/PairHistory.lean) covers the finite histories of direct calls after successful off-precompile creation. To display pairs in slots, you need to cover the affected pairs and there are no collisions on this set. External contracts in this profile are verified by ABI. Child calls must be supported by the EVM model. The reliability of the tokens’ answers requires separate proof.
* `PairScope.lean` proves both key conditions for any call sequence using only pairs from the file. [Verification](../../Hence/IR/Auto/Batch/PairScope.lean) restores pairs over ABI and sender, calculates keys and checks for backward matching. The `approve` call from A to B also covers reading `allowance(A, B)` and `transferFrom` calls from B from A with any amount and receiver. The pair (B, A) is checked separately. To add new pairs, add to the list and repeat `certify` to a fresh directory.
* The `verify` rechecks the base package. The request set certificate is separately verified by `certify`. Both trusted computing reports are available in `package/trust.json` and `PairScope.lean.trust.json`. To build without a specific set, use the usual `build`. Then both key conditions remain explicit prerequisites.

The [SharePool.rules](SharePool.rules) specifies two verified ERC-20s, the requirement for different addresses, and five economic rules. The first command assembles the package. The second builds it from trusted inputs and bytes all the files, including the proof and report.

```sh
python3 -B scripts/hence.py certify examples/fixed/SharePool.lean .work/ShareTokens \
  --engine fixed --trust native --expected-calls 100 \
  --rules examples/fixed/SharePool.rules \
  --pair-scope examples/fixed/SharePool.calls.json
python3 -B scripts/verify_pair_bundle.py examples/fixed/SharePool.lean .work/ShareTokens \
  --engine fixed --trust native --expected-calls 100 \
  --rules examples/fixed/SharePool.rules \
  --pair-scope examples/fixed/SharePool.calls.json
```

In this build, the `RoleLink.lean` combines proof by key and [external calls](../../Hence/IR/Auto/Batch/PairRoles.lean). The autoprover checks that after successful creation, the addresses are different and remain unchanged, and the requests go to the corresponding token. To apply the theorem, the executable code at both addresses must match the one specified in the certificate. The `package/` Basic Directory retains the ABI profile conditions. Additional trusted computing is listed in `RoleLink.lean.trust.json`.

* For the successful [exchanges](../../Hence/IR/Auto/Batch/PairProduct.lean), changes in the four pool and user balances, minimum payouts and non-decrease in the production of reserves are checked. If the input reserves are equal to `x` and `y` and the user gives `n`, the payout is equal to the largest integer `r` from 0 to `y` for which `1000·x·y ≤ (1000·x + 997·n)·(y − r)`. In the reverse exchange of reserves, the roles change.
* For [liquidity](../../Hence/IR/Auto/Batch/PairLiquidity.lean), the initial issue at zero offer, share accrual, transfer confirmations and user limits are checked. For subsequent contributions, the amounts are rounded up, for withdrawals - down. The calculation uses `balanceOf` responses and the current release.

For statements about physical balances, correctly presented initial states of tokens and no collisions between the token keys used are needed. The key condition of the pool itself checks `--pair-scope` separately. External calls can result in rejection. Rounding out a separate operation leaves open the question of the impact on future payments.

To include [gas-sufficiency](#sufficient-gas-for-erc20-calls) proof in `RoleLink.lean`, add a separate string `funded` to a copy of `SharePool.rules`. In both teams, specify this copy and the new result catalog. With `--expected-calls 100` and equal weights of methods for a successful path, the following boundaries are obtained at entry to the frame.

| Method | Enough gas. |
| --- | ---: |
| `quoteX`, `quoteY` | 14 805 |
| `seed` | 127 743 |
| `addLiquidity` | 137 913 |
| `removeLiquidity` | 137 933 |
| `sellX` | 94 937 |
| `sellY` | 94 948 |

The table takes into account child calls of verified tokens. To calculate the cost of the transaction, the base cost and calldata transfer are separately added. The `hence.py verify` `--gas`-flag command for the `package/` catalog produces a separate report on all 13 methods, including six local methods.

To test in Anvil, run `python3 -B scripts/test_share_pool_funding.py .work/ShareFunded` by substituting the result catalog with `RoleLink.lean`. The test passes each of the seven methods an exactly specified budget and compares nested calls, events and residues with expected values.

#### What a callback might see

The first output of `Deployments` for Fixed and pair tables is given by [`Batch.Isolation`](../../Hence/IR/Auto/Batch/Isolation.lean). To check the wording, it is enough to create code, runtime, ABI headers and determine the execution of EVM. After successful creation of precompilation addresses, you can take any sequence of direct calls executed by the model. Each call has its own state picture, taking into account the boundaries of transactions. In the case of pair tables, separation of the affected keys is required. It is not necessary to assume the correctness of the responses of external contracts for this guarantee.

In projects of several contracts, verification is included in the result of [FixedNetwork](../../Hence/IR/Auto/Batch/FixedNetwork.lean) and [PairNetwork](../../Hence/IR/Auto/Batch/PairNetwork.lean). For each contract, calls are taken from its general log projection. [Condition of isolation](../../Hence/IR/Auto/Callback.lean) is verified for each such call, including cases without saving the changes.

For Fixed pair table contracts, `Expected.lean` includes [PairHistory.Callbacks](../../Hence/IR/Auto/Batch/Reentry.lean). The conditions are the same as the history of direct calls. Successful creation of precompilation addresses and separation of affected keys are required. External ABI calls additionally require support for sub-personnel execution models. In `RoleLink.lean`, the `PairHistory.RoleCallbacks` theorem uses an established token code.

* When the state changes, any observed reentrancy into the pool, including a request to `view`, ends with an empty failure if 120 gas is present and an exception on a smaller budget.
* If the reading method interrogates an external contract without locking, each attached frame under `STATICCALL` operates in read mode with the same network state as when logging in to the method.
* The warranty also covers embedded calls, the result of which the parent then rolled back, and it does not give special reentrancy permits for flash loans.

[Gas border checks](../../scripts/TestFixedReentry.lean) performs a callback at 119, 120 and 121 units of gas, including the parent's revert and exhaustion of its gas.

## Inferring pool rules

In [PoolInferred.json](PoolInferred.json) and [MarketInferred.json](MarketInferred.json), it is sufficient to specify `"rules": {"infer": true}`. The first pool maintains the share table, the second uses an external LP token. The compiler extracts roles and parameters from state declarations, arguments, and dependencies between external calls. The names of the methods and positions of the fields may change.

```sh
python3 -B scripts/hence.py explain examples/fixed/PoolInferred.json --engine project
python3 -B scripts/hence.py build examples/fixed/PoolInferred.json .work/Inferred --engine project --trust native
python3 -B scripts/hence.py verify examples/fixed/PoolInferred.json .work/Inferred --engine project --trust native
```

In `explain`, you can check the exchange rate and field for each operation. In `project.json`, they are written together with `flowCoverage`. In `Linked.lean`, [CompleteFlows](../../Hence/IR/Auto/Batch/FlowCoverage.lean) maps each `sequence` entry point from the bytecode certificate to exactly one rule. For two examples, there are five methods – initial issuance, depositing and withdrawing liquidity, exchange in both directions. Local operations and reading requests are checked separately. If the payment method is not recognized, the build stops.

[CompleteQuotes](../../Hence/IR/Auto/Batch/QuoteCoverage.lean) covers all methods of the `remote` group. For each of them, Lean checks two balance requests at the pool address, the direction of the exchange, the returned bytes and the maximum integer result at the same rate as the corresponding exchange. If the reserves are the same and the amount actually received by the pool is transferred to the quotation, both successful calls give the same number. Changing the reserves between calls or the token fee when transferring can change the payout. If there is a remote reading of another type or multiple exchanges in the same direction, the automatic mode stops. In this case, you can set your own rule file. For ready-made packages, the same automatic check is performed by the team

```sh
python3 -B scripts/hence.py link-roles examples/fixed/SharePool.lean .work/Inferred/client \
  --peer coinX examples/fixed/Token.lean .work/Inferred/provider1 \
  --peer coinY examples/fixed/Token.lean .work/Inferred/provider1 \
  --infer-flows --trust native --out .work/InferredLink.lean
```

If you replace 997 with 996 in the formula, the tool will suggest a new value. To fix an independent requirement, add `"checks": {"policy": {"rules": "SharePool.rules"}}` for SharePool to the manifesto. Lean will then further test the original 997/1000 rate on the same bytes. For an external LP token, use [LiquidityMarket.peers.rules](LiquidityMarket.peers.rules).

Rule-inference examples do not specify the permission key area. For an arbitrary history of direct calls without transmitting ETH and calculating the network fee, the correspondence of the model state projections or collision of different storage keys has been proved. To exclude collisions on specific pairs, you can specify areas using the [Pool.json](Pool.json) model.

## Building a pool and tokens with one command

In [Market.json](Market.json), the field `client` indicates [pool](LiquidityMarket.lean) and `providers` indicates [Token](Token.lean). Role names are taken from [rules](LiquidityMarket.peers.rules). For `coinX`, `coinY`, and `shares`, the compiler builds the token executable code once. When deploying, you will need three copies with different addresses and their own balances.

```sh
python3 -B scripts/hence.py explain examples/fixed/Market.json --engine project
python3 -B scripts/hence.py build examples/fixed/Market.json .work/Market --engine project --trust native
python3 -B scripts/hence.py verify examples/fixed/Market.json .work/Market --engine project --trust native
python3 -B scripts/test_liquidity_interleave.py .work/Market/client .work/Market/provider1 --check-scope examples/fixed
```

The paths in the manifesto are set relative to him. Use trusted local source codes and a free name for the output directory. The last command requires an Anvil. For shares that the pool itself stores, specify [Pool.json](Pool.json). It also has `clientScope` for the SharePool allowance table. The `peerScope` area acts on tokens, including direct calls and subpoenaed pool calls. If the area is omitted and there is no call history, the proof requires a separate substantiation of the separability of the keys used. The area limits pairs of addresses, the sums and order of calls can vary.

If the source of the tokens is different, specify for `providers` the object with the keys from the `token` ads. The compiler numbers the different sources in the order of first appearing in the rules. Everyone must carry out the required balance sheets and permits without further calls to external contracts. External shares also require checked `totalSupply`.

[MarketProfiled.json](MarketProfiled.json) adds a prediction of the number and frequency of calls and includes token optimizations. For the client, there are options `expectedCalls`, `callWeights` and `mixedJumps`. For tokens, you can also specify `compactDebits`, `compactIndexed`, `fuseWidths`, `zeroTransferPercent` and `directEntry`. With direct input, Lean further checks for no outbound calls and free locks throughout history. Profile selection changes bytes and cost. Conditions of correctness and rules of calculation are maintained.

* `client`, `provider1` and the following catalogs contain the creation code, executable bytes, ABI and the initial terms of a separate contract. `project.json` contains roles, parameters, sizes and hashes.
* `Linked.lean` contains the general `Hence.Request.delivered` theorem, which checks the creation, execution, and settlement of contracts. `Linked.lean.trust.json` files when `--trust` is turned on list additional trusted facts.
* The `verify` command completely reassembles the project from trusted sources and checks all the files by byte.

[history-making](#direct-token-calls-between-pool-operations) works, in particular, code matching at specified addresses and correct initialization of tokens. Reverts are allowed. Estimating sufficient gas for the entire series is not included in this theorem.

[MarketCompact.json](MarketCompact.json) gives 50 the expected calls for the pool and each token. [Comparison of four contracts](../../bench/results/project_market/README.md) has gas for transactions, competitor parameters, and a way to recreate history.

[MarketShared.json](MarketShared.json) additionally allows the client to use a single piece of code to send payments and verify the response of `transfer` and `transferFrom`. [same-scene](../../bench/results/project_market/shared/README.md) saw deployment savings of 4 110 gas, and 59 calls combined increased by 207 gas.

### Profile selection and receipt verification

In [MarketAuto.json](MarketAuto.json) and [PoolAuto.json](PoolAuto.json), it is sufficient to specify `"optimization": "auto"`. The compiler selects the order of methods and the width of transitions, tries the common payment code from the client and compact addressing tables from suppliers. Entry without locking is allowed only for verified local suppliers without external calls. The client retains the lock regardless of history.

In this mode, if you have `history.file`, the call frequencies are taken from the first history. No history or `history.optimize = false`, the cost of deployment is the priority. Comparison of results and re-run commands is given by [report](../../bench/results/project_market/auto/README.md).

[MarketGuided.json](MarketGuided.json) specifies `history.file` in [JSON Lines](../../bench/results/project_market/history.jsonl) and `history.clientRole` formats for the pool. For every contract, you need a successful `CREATE` with the constructor’s arguments in `input`. Next, there are direct calls of the pool and tokens in the order of sending. The `children` array lists in order of circulation from the pool to tokens. Lean checks that queries from history fit into the permission key area. In the absence of `replay`, the answers and gas cost from the file are not included in the statement.

With `history.optimize = true`, the compiler counts the methods frequencies by four bytes of the selector, including unsuccessful and nested calls. For multiple copies of one token, it divides the number of calls by the number of copies and rounds it to the nearest whole. Zero translations are taken from the full arguments `transfer` and `transferFrom`. In this mode, remove manual predictions `expectedCalls`, `callWeights` and `zeroTransferPercent`. With manual settings, the default history does not affect optimization. The [baseline measurement](../../bench/results/project_market/guided/README.md) profile saved 5 161 gas relative to MarketShared. On the [differential](../../bench/results/project_market/holdout/README.md), the savings were 11 040 gas.

[MarketReplay.json](MarketReplay.json) adds `history.replay`. The first entry specifies a table of gas cost `gas` with columns `index` per unit and `column` with the name of the selected assembly. Each record will also have an `file` with an independent history. In the selection of parameters falls only the original history. For each series, [module Lean](../../Hence/IR/Auto/Batch/ProjectReplay.lean) starts with an empty state, checks the DSL role addresses, executes the creation code, compares the returned code with the verified bytes, and executes calls in order. The results and reverts, the order and content of events, the enclosed calls and their responses, the exact gas of each transaction, taking into account the return, are checked. The permission keys for checking the area are taken from the same records. [PoolReplay.json](PoolReplay.json) applies the same mechanism to [SharePool with two tokens](../../bench/results/project_pool/README.md).

To call the client or direct child call in the receipt, an `"error": "out of gas"` with an empty `"output": "0x"` is permissible. When the client stops, `ok=false`, no events, and an entire limit are required. The [Verification of execution](../../Hence/IR/Auto/Batch/ModelReplay.lean) restores the condition before stopping, double-checks the last instruction with the extra gas, and checks the revert records. The token calls already made should match with the beginning of the sequence from DSL. If after the token failure, the client continued execution, its result and events are checked with DSL in full. The [Anvil test](../../bench/project_pool_gas.py) takes the path to build the `Pool.json` and compares repeated attempts to make the first contribution at different limits.

```bash
python3 -B scripts/hence.py build examples/fixed/MarketReplay.json .work/MarketReplay --engine project --trust native
python3 -B scripts/hence.py verify examples/fixed/MarketReplay.json .work/MarketReplay --engine project --trust native
```

If a project with a history omits `clientScope` for a pair table or `peerScope`, the compiler collects unique queries from all series, including additional checks. In the absence of `replay`, a single profile history is used. Lean outputs permission keys from DSL queries. Multiple requests can address a single pair of addresses. Each explicitly specified list remains a limitation and does not automatically expand.

[Testing of the model](../../Hence/IR/Auto/Batch/ModelReplay.lean) executes the client’s DSL constructor and methods, transmits the client’s enclosed call responses, and correlates the result, errors, and own events with receipts. After each transaction, the compliance of all scalar cells of the client’s storage is checked. For indexed tables, participants’ balances, addresses from arguments, and permission keys found from that history are checked.

The verification of receipts covers the specified final sequences. The general conditions for DSL remain in the same theorem. Execution involves Cancun, zero ETH transmission, empty access lists, and an off-project block reward recipient. Each transaction can have an `timestamp` field with an entire block time in seconds. It works both in the constructor and in the enclosed calls. By default, time is zero. The addresses of creation and the admissibility of transactions are set by the environment. Signature recovery, nonce address calculation, and ETH calculations are not modeled. If the compiler profile has changed the cost of at least one call, measure the new build and check the new column.

### Multiple checks on the same bytecode

In [MarketChecks.json](MarketChecks.json), the basic check uses eight queries. Named checks in `checks` inherit the main task and can replace `rules`, `clientScope` or `peerScope`. Each gets its own theorem in `checks/<name>.lean` with its own premises and a separate report of confidence when `--trust` is turned on. For all checks, the compiler generates bytecode once and checks its compliance with DSL. If at least one obligation is not fulfilled, the output directory is not published.

The `four-keys` Verification uses six queries with four different pairs. The `owners` [pair](Market.allowances.json) is set directly. In each pair, first specify the address of the owner, then the address of the recipient of the permit. Lean verifies the presence of the `allowance(address,address)` method with the expected result, the exact equality of the output keys to the specified list and the separability of their cells. The list serves as a condition of the theorem. Bytecode does not limit users to this list.

```sh
python3 -B scripts/hence.py build examples/fixed/MarketChecks.json .work/Checks --engine project --trust native
python3 -B scripts/hence.py verify examples/fixed/MarketChecks.json .work/Checks --engine project --trust native
```

## Pool and two tokens from DSL

Both addresses in [SharePool](SharePool.lean) can be linked to independent [Token](Token.lean) instances. One package is used twice. Each address has its own balances and permissions.

To remove the lock check from the token only, add `--direct-entry` when building `.work/TokenLocal`. The `link-roles` command itself recognizes the mode bytecode. You can specify the usual build for `coinX` and the build with direct input for `coinY`. Pool keeps a lock check. For direct entry, Lean proves that the token’s lock is free every time a pool is circulated since the pool is deployed.

```sh
python3 -B scripts/hence.py build examples/fixed/SharePool.lean .work/PoolLocal \
  --engine fixed --trust native --expected-calls 100
python3 -B scripts/hence.py build examples/fixed/Token.lean .work/TokenLocal \
  --engine fixed --trust native --allow-constructor-suffix \
  --expected-calls 100 --zero-transfer-percent 20
python3 -B scripts/hence.py link-roles examples/fixed/SharePool.lean .work/PoolLocal \
  --peer coinX examples/fixed/Token.lean .work/TokenLocal \
  --peer coinY examples/fixed/Token.lean .work/TokenLocal \
  --flow-rules examples/fixed/SharePool.rules \
  --pair-scope examples/fixed/SharePool.scope.json --peer-scope examples/fixed/Token.scope.json \
  --trust native --out .work/PoolTokens.lean
python3 -B scripts/test_share_pool_dsl_token.py .work/PoolLocal .work/TokenLocal \
  --check-scope examples/fixed
```

In `PoolTokens.lean`, Lean checks the creation code, executable code, and ABI of each package. From the successful deployment of the pool, the difference in addresses is derived. We need images installed on them and a separate pool address. [Certificate of call](../../Hence/IR/Auto/Batch/PairService.lean) associates pool requests with token methods, including sender, arguments, and execution result. If the parental call reverts after a successful translation, [next call](../../Hence/IR/Auto/Batch/PairBooks.lean) sees the remnants before that transfer.

[The initial state of the token](../../Hence/IR/Auto/Batch/PairOrigin.lean) is derived from its deployment and a series of direct calls, such as `approve`. The persistent storage at the end of this series should match the token storage when the pool is launched. Then you can only consider pool calls with nested token calls or [alternate them with direct token calls](#direct-token-calls-between-pool-operations). The `--flow-rules` command is testing both options.

From [pool](SharePool.scope.json) and [token](Token.scope.json) files, Lean outputs two sets of address pairs and checks for separability of cells in each. For `transferFrom`, the sender of the enclosed request is a pool. The amount, order and number of calls can vary. Condition of application of the proof – all affected couples, including prior permissions, are included in the appropriate set. Without files, separability remains a prerequisite. The last command checks files against calls in Anvil Cancun. It's a separate test.

From the [one-file](SharePool.rules), the command brings five [conditionss](../../Hence/IR/Auto/Batch/PairFlow.lean) to successful calls. For the exchange, Lean checks the maximum payout on the difference between `balanceOf`'s two responses, the minimum payout of the user, and confirmed transfer requests. For liquidity operations, shares and releases to the pool vault are also checked. `true`’s response alone is not enough to prove a change in balance sheets. Gas sufficiency for enclosed calls in this command is not checked. If you only need to check different addresses, replace `--flow-rules examples/fixed/SharePool.rules` with `--distinct coinX coinY`.

For each token package, [balance-check](../../Hence/IR/Auto/Batch/PairAsset.lean) finds three methods by ABI and checks their bodies by the balance field from the storage scheme. If successful, `balanceOf` returns the balance of the specified address, both transfers require sufficient funds and fulfill equality for each `k` address.

```text
closing[k] + (k == src ? n : 0) = opening[k] + (k == dst ? n : 0)
```

For `transfer`, the `src` address is set by the child caller. If `src == dst`, the balance is maintained. A contract with the rearranged bodies `transfer` and `approve` may meet its own specification and keep the balance amount, but joint verification will reject it. The rule requires accurate translations and excludes fees when translating.

[Joint history](../../Hence/IR/Auto/Batch/PairResults.lean) for each of the five methods associates one pool run with the storage of both tokens. If a pool error occurs, the persistent storage will roll back, even if one of the transfers has already been completed. Different token addresses, an established code, the separability of the affected keys and the matching of the initial storage with the result of [previous calls](../../Hence/IR/Auto/Batch/PairOrigin.lean) are assumed. Each token has its own offset of the balance.

For a successful [exchange](../../Hence/IR/Auto/Batch/PairExchange.lean), user debits and credits are checked, both changes in reserves, the user minimum and the maximum payout at a given fee. Success means that the user is different from the pool. For [liquidity](../../Hence/IR/Auto/Batch/PairReserve.lean), transfer amounts are verified provided that the depositor is different from the pool. When depositing funds, he pays the minimum sufficient amounts, when withdrawing, he receives the maximum permissible amounts. The initial issue of shares allows non-zero balances in the pool accounts.

## Pool with external share token

[LiquidityMarket](LiquidityMarket.lean) stores addresses and a share counter. Each of the three tokens has its own balance and permissions, and the same [Token](Token.lean) build can serve all three roles at different addresses.

```sh
python3 -B scripts/hence.py build examples/fixed/LiquidityMarket.lean .work/MarketLocal \
  --engine fixed --trust native
python3 -B scripts/hence.py build examples/fixed/Token.lean .work/PaymentLocal \
  --engine fixed --trust native
python3 -B scripts/hence.py link-roles examples/fixed/LiquidityMarket.lean .work/MarketLocal \
  --peer coinX examples/fixed/Token.lean .work/PaymentLocal \
  --peer coinY examples/fixed/Token.lean .work/PaymentLocal \
  --peer shares examples/fixed/Token.lean .work/PaymentLocal \
  --flow-rules examples/fixed/LiquidityMarket.peers.rules \
  --peer-scope examples/fixed/LiquidityToken.scope.json \
  --trust native --out .work/MarketTokens.lean
python3 -B scripts/test_liquidity_market_evm.py .work/MarketLocal .work/PaymentLocal \
  --check-scope examples/fixed
```

For [fivefold](LiquidityMarket.peers.rules), both directions of exchange and [three-asset](../../Hence/IR/Auto/Batch/PairTriple.lean) are checked at the down payment, deposit and withdrawal. The shares are issued in advance. The `totalShares()` counter in the pool changes when shares are issued and returned, and the `shares.totalSupply()` in this example remains constant.

If `seed` is successful, the first two nested requests `shares.balanceOf(pool)` and `shares.totalSupply()` return the same number `n`. [Verification of release](../../Hence/IR/Auto/Batch/PairSupply.lean) associates the second response with the amount of balances on the invariant token. From both answers, [`CheckedStock`](../../Hence/IR/Auto/Batch/PairStock.lean) deduces that **doorway** in this call the pool balance in the share token storage is `n`, and the balances of the remaining addresses are zero. For reserve tokens, `totalSupply()` verification is not required.

The terms of address, image, history and sender are the same as those of SharePool. [Six requests](LiquidityToken.scope.json) is set by four pairs of permit holders and permit recipients. The last command separately checks on Cancun pre-placement of shares, both exchanges, rounding, revert after two transfers, full exit and repayment.

### Direct token calls between pool operations

In [mixed-history](../../Hence/IR/Auto/Batch/PairMixedResults.lean), you can alternate pool calls with independent token transactions. For example, a user can revoke permission via `approve` or send an asset directly to the pool. The next transaction begins with the state after the transaction. The revert of the transaction cancels its enclosed transfers and saves the result of the previous transaction.

* `MixedComplete` links nested and direct calls to one store of each token. For successful direct calls, transition and response are verified over DSL, including exact balance changes at `transfer` and `transferFrom`.
* `MixedCheckedStock` gives the same guarantee of a stock of shares at entry to `seed`, taking into account all previous calls. There are no enclosed requests on the direct step of the token, so the answers of two getters are not required there.

Lean considers any finite sequence in the model after successful deployment with the specified images to different addresses and when the conditions for the initial states and keys are met. Each direct call executes its own address code. Precompiled contracts are excluded, and direct calls outside the pool should be done without external calls. [For each step there is a result.](../../Hence/IR/Auto/Batch/PairMixedTotal.lean), including waiver. Payment guarantees are in place when successful. Gas sufficiency and the economic security of arbitrary donations do not follow from this.

For example, with external shares, use already collected packages and an expanded set of keys.

```sh
python3 -B scripts/hence.py link-roles examples/fixed/LiquidityMarket.lean .work/MarketLocal \
  --peer coinX examples/fixed/Token.lean .work/PaymentLocal \
  --peer coinY examples/fixed/Token.lean .work/PaymentLocal \
  --peer shares examples/fixed/Token.lean .work/PaymentLocal \
  --flow-rules examples/fixed/LiquidityMarket.peers.rules \
  --peer-scope examples/fixed/LiquidityInterleave.scope.json \
  --trust native --out .work/MarketInterleave.lean
python3 -B scripts/test_liquidity_interleave.py .work/MarketLocal .work/PaymentLocal \
  --check-scope examples/fixed
```

[Eight requests.](LiquidityInterleave.scope.json) is set by five pairs of `(owner, spender)`. Additional permission is given to another user. For its direct `transferFrom`, the key includes that user's address, even if the recipient of the funds is a pool. The file specifies the key area for preparing tokens, direct and nested calls, including reverts. The number, amount and order of transactions may vary.

[Anvil Cancun test](../../scripts/test_liquidity_interleave.py) performs specific transactions and checks the keys from the transaction trails with the file. After the direct transfer of 17 units to the pool, the quotation changes. The exchange with the old low is rolled back and the 17 units remain in the pool. The test also checks for revocation and re-issuance of permissions, for a third-party user to write off 7 of 9 authorized units, for revert when trying to write off another 3 and for full exit. To save requests from your run, replace `--check-scope examples/fixed` with `--write-scope .work/scopes` and transfer the resulting file to `link-roles --peer-scope`.

## Calls that change token state

In [Collection](Collection.lean), the `collect` method calls `transferFrom` and remembers the requested amount. [Treasury](Treasury.lean) additionally checks the manager's address at each output.

```lean
external pay(dst : address, n : uint256) => do
  require (msg.sender = s.manager)
  transfer s.token dst n
  unchanged s
```

`unchanged s` leaves the local fields unchanged. The token call is saved. `msg.sender` refers to the current call frame. When `Treasury` is created, the `manager` field receives the address of the contract creator.

The method can execute a sequence of `transfer` and `transferFrom` calls through `CALL` with zero ETH and then assign input arguments values to several local fields. All assignments describe one final state. The address of the token is taken from the vault. While the operation is underway, reentrancy into any client method, including reading, is refused. Bytecode accepts only successful completion with 32 bytes of the result equal to the word `1`. A missing response, `false`, another length, a different value, or a token failure reverts the operation along with the effects of the child call.

In [BatchPay](BatchPay.lean), two translations are performed in order of record. Both operations require one permit. If the second operation fails, the first one reverts, including changes in balances, allowances, and event logs. In `assumptions.json`, the `following` field contains all requests after the first in the original order. The whole method is protected by a single lock.

```lean
external split(first : address, second : address, a : uint256, b : uint256) => do
  transferFrom s.token msg.sender first a
  transferFrom s.token msg.sender second b
  update s { last = b }
```

If all methods with `CALL` run two or more of the same type of calls in a row, the compiler compares two bytecode layouts. In one, the contract address is read anew for each request. At another address, the selector and verified entry addresses remain on the stack. For each method, the receiver and selector must be constant within the series. It is allowed to check the sender before the series and assignment after it. In intermediate calculations or reads through `STATICCALL`, the previous plan is applied. The lock protects the local state of the client, and each subsequent request sees the result of the previous one in the external contract. The certificate verifies the actual order of calls and each response.

The `python3 -B scripts/test_fixed_call_batches.py` command compares both layouts on two contracts with Anvil. The test rechecks old packages, compares `build --gas` and `verify --gas` reports for new packages, and measures the gas cost of transactions. A proven valuation for a token refers to a successful path when fulfilling the `token.conditions` conditions in the report.

When verified on ABI only, the token can return `true` and transfer nothing. The success of the `collect` proves that the expected response has been met. To conclude the amount credited, a specification of the behavior of the token is required. `hence.py link` is still supporting reading the external contract fields and rejecting clients with such changing calls.

```sh
python3 scripts/hence.py build examples/fixed/Collection.lean .work/Collection --engine fixed
python3 scripts/test_fixed_collection.py .work/Collection
python3 scripts/hence.py build examples/fixed/Treasury.lean .work/Treasury --engine fixed
python3 scripts/test_fixed_treasury.py .work/Treasury
python3 scripts/hence.py build examples/fixed/BatchPay.lean .work/BatchPay --engine fixed --trust native
python3 scripts/test_fixed_batchpay.py .work/BatchPay
```

## Common interface for reading and writing

In [Collection](Collection.lean), one interface specifies ABI for both directions. `readFrom` uses `STATICCALL`, and `requireTrue` uses `CALL`. When the method is confused or the number of arguments is wrong, Lean rejects the description.

```lean
interface Asset {
  view balanceOf(address) : uint256
  external transferFrom(address, address, uint256) : bool
}

-- Inside the contract
view balance() : uint256 => readFrom s.token Asset.balanceOf(msg.self)
external deposit(amount : uint256) => do
  requireTrue s.token Asset.transferFrom(msg.sender, msg.self, amount)
  update s { total += amount }
```

[Deposits](Deposits.lean) accumulates the confirmed amounts. After the last confirmation, `+=` and `-=` are allowed with a range check. If the result is negative or does not fit into a word, the entire operation, including the effects of the translations already performed, is rolled back. With ABI binding alone, the counter describes the amounts requested. An additional property of the token is required to infer real balances. The example has no inference method, use it only for tests.

```sh
FIXED_ANVIL=1 python3 -B scripts/test_fixed_deposits.py
```

## Calculations before an external call

Fields can be grouped by type in order of placement in storage. The `state coinX, coinY : address` record adds an invariant `< 2^160` for each address. In the model, both fields have type `UInt`. The constructor and each transition are checked. Fields without an initial value are zero.

[Product](Product.lean) specifies two directions of exchange through a single token interface. In the `sellX` method, the author specifies the formula, the limits of the acceptable result, and the final changes in reserves.

```lean
external sellX(dx : uint256, minY : uint256) => do
  let nextX ← checked (s.x + dx)
  let dy ← checkedMax (dy * nextX ≤ dx * s.y)
  require (0 < dy ∧ minY ≤ dy)
  requireTrue s.coinX Asset.transferFrom(msg.sender, msg.self, dx)
  requireTrue s.coinY Asset.transfer(msg.sender, dy)
  update s { x = nextX, y -= dy }
```

Here, `checkedMax` selects the highest total result that satisfies the specified boundary. For a linear boundary, the forms `q * d ≤ n` and `d * q ≤ n` are permissible. At zero denominator, there is no maximum, the call reverts. Expressions `n` and `d` are computed with checks, and the product `q * d` itself is not needed in bytecode. [General theorem](../../Hence/DSL/Fixed/CheckedMax.lean) states that when successful, each higher value violates the limitation.

The reverse shape `let q ← checkedMin (n ≤ q * d)` is provided for rounding upwards. It works at `n = 2^256 − 1` and `d = 2` as well. The code does not compute `n + d − 1`, which in this case would be overflowing. Now this form is disclosed in seven testable arithmetic operations.

Calculation's going over `UInt`. The `checked` operator is disclosed in each `+`, `-`, `*`, or `/` operation. Negative difference, intermediate result greater than `2^256 - 1` and division by zero lead to failure. The division is rounded down. In the example, multiplication must be placed in the word before division. The result of this calculation can be transmitted to the `uint256` site, used in subsequent checks, state changes and events. The `before` field in `assumptions.json` stores the calculation plan and checks until the first call.

The [Product.rules](Product.rules) file specifies five properties on top of the model. The first command can check all five before selecting a view in EVM. The second command uses the same file to verify bytecode with a specific ERC–20. If the `sends` rule confuses `coinX` and `coinY`, the issuance of the certificate will be interrupted.

```sh
python3 scripts/hence.py prove examples/fixed/Product.lean --engine fixed --trust z3 --rules examples/fixed/Product.rules --out .work/ProductModel.lean
python3 scripts/hence.py certify examples/fixed/Product.lean .work/ProductChecks --engine fixed --trust z3 --link-token --rules examples/fixed/Product.rules
```

To test a particular property or link it to an already assembled package, you can specify an expression directly in the command line.

```sh
python3 scripts/hence.py explain examples/fixed/Product.lean --engine fixed
python3 scripts/hence.py build examples/fixed/Product.lean .work/Product --engine fixed --trust z3
python3 scripts/hence.py prove examples/fixed/Product.lean --engine fixed --package .work/Product \
  --trust z3 --nondecreasing 'x * y' --out .work/ProductBound.lean
python3 scripts/hence.py prove examples/fixed/Product.lean --engine fixed --package .work/Product \
  --trust z3 --post sellX 'x*y <= result.x*result.y && result.x*result.y < x*y + result.x' \
  --out .work/ProductRounding.lean
python3 scripts/hence.py link-token examples/fixed/Product.lean .work/Product \
  --trust z3 --out .work/ProductTokens.lean
FIXED_ANVIL=1 python3 -B scripts/test_fixed_product.py --linked
```

The `prove` test establishes the non-decrease of the product of two state fields. For a package, this property is carried over to every step of the supported direct call histories after successful creation. The `link-token` validation separates requests from the behavior of two instances of a particular ERC–20 when the code and state conditions of the tokens are met. Equality of reserves to actual balances in arbitrary external transfers from these two statements does not follow.

The `--post sellX` condition is checked for each successful exchange. Here, `x` and `y` denote input reserves, `result.x` and `result.y` denote their post-call values. The lower limit cannot pay extra. A strict upper limit limits underpayment to less than one minimum unit of output token for a positive `result.x`. It's a local assessment. She doesn't claim anything about the accumulated error over a series of exchanges.

It's a compiler test. Method `supply` credits funds without the issue of shares and without the right of withdrawal. There is no fee, verification of the difference in token addresses or protection from arbitrary replenishment. Use only in the local stand.

## Other methods with confirmation

In [Settlement](Settlement.lean), the service interface specifies the types once. To declare it, open `Hence.DSL.Fixed.Peer`.

```lean
interface Clearing {
  external settle(address, uint256) : bool
}

-- Inside contract Settlement
external record(n : uint256) => do
  requireTrue s.service Clearing.settle(msg.sender, n)
  update s { last = n }
```

`requireTrue` requires a successful `CALL` with a single word `true`. Arguments can be `msg.sender`, `msg.self` and input parameters of the corresponding type (`address` or `uint256`), and for `uint256` also the results of `checked`. The compiler compares the types before encoding, even if both numbers in the model have `UInt` type. The address of the service is taken from the state. At the time of the call, the same lock is in effect as for transfers.

```sh
python3 scripts/hence.py explain examples/fixed/Settlement.lean --engine fixed
python3 scripts/hence.py build examples/fixed/Settlement.lean .work/Settlement --engine fixed --trust native
```

In `assumptions.json` for each `CALL`, the full signature, selector, address field and sources of values are indicated. For `Settlement`, it is checked that the recording only occurs after confirmation. What exactly the service did, nothing follows from its answer.

## Linking a verified ERC-20

For `Collection`, `Deposits`, `Treasury`, `Product`, and `BatchPay`, you can check for specific [token](../../Hence/IR/Auto/Batch/TokenPeer.lean) requests. The command takes the creation and execution code from `backend/token.creation.hex` and `backend/token.runtime.hex`. To check your copies of these bytes, specify `--creation` and `--runtime`. The certificate only applies to this ERC-20 implementation.

```sh
python3 scripts/hence.py build examples/fixed/Collection.lean .work/Client --engine fixed --trust native
python3 scripts/hence.py link-token examples/fixed/Collection.lean .work/Client --trust native --out .work/LinkedToken.lean
```

`link-token` re-verifies the client package and outputs destination addresses, method names, types of arguments and results, read or write mode from DSL. Lean associates the transferred arguments with the decoded values of the token. For a successful changing call under the conditions specified below, the transition to the token specification with events is proved. The decision on the success of a particular call depends on gas, balance and transfer permission.

The address given when creating the client must contain this code and not be a precompile. To interpret the state at each call, you need the achievable state of the token, the compliance of the storage with this state and the separation of the keys used. The command doesn't poll the external network. For `native` mode, additional dependencies are listed in `.lean.trust.json`.

Collect and verify the entire contract with payments can be one team.

```sh
python3 scripts/hence.py certify examples/fixed/BatchPay.lean .work/BatchPay \
  --engine fixed --link-token --trust native
```

For the [BatchPay](BatchPay.lean), the autoprover outputs both `transferFrom` calls from the `split` body. [Translation theorem](../../Hence/IR/Auto/Batch/TokenCoverage.lean) associates them with two consecutive executions of one ERC–20. For each affected account on the successful path, `final + debits = initial + credits` is executed, even if the recipients are the same. Token addresses and required balance and permission keys are derived from DSL. It is enough to match the state of the tokens at the input (`Calls.Ready`) and the separation of slots of different cells (`Calls.Separated`). Methods without changing queries are considered separately. To combine payments and external reads in one method, this profile does not yet allow.

For the outbound payment method (`NoSends`), the [connects token responses](../../Hence/IR/Auto/Batch/TokenValues.lean) autoprover with its state at the input. This also applies to a method that records the `allowance` read in its own storage. It is necessary to match the source data for the read keys (`Calls.Ready`). The certificate associates each word received with the token model, and the client’s final response with the execution of its DSL on these values. The `python3 -B scripts/test_fixed_token_reads.py` check also plays Anvil reads of `totalSupply`, `balanceOf`, and `allowance`.

## Sufficient gas for ERC20 calls

```sh
python3 scripts/hence.py certify examples/fixed/Collection.lean .work/CollectionGas \
  --engine fixed --link-token --funded --trust native
python3 scripts/hence.py link-token examples/fixed/Collection.lean .work/CollectionGas/package \
  --funded --trust native --out .work/CollectionLinked.lean
```

The resulting table shows how much gas is enough when entering the client frame. The evaluation includes method selection, ABI checks, capture and release locks when recording, transitions between child calls, and returns. The base transaction cost and calldata transfer are paid separately. Numbers can change when changing bytecode and the order of methods. Local methods without external requests are not included in the table.

The [Autoprover](../../Hence/IR/Auto/Batch/Funded.lean) associates each signature and numerical score with the track tested by runtime. In `TokenLink.lean`, the condition `funded` is included in the final theorem. If an unsupported operation, an incomplete table, or an assessment divergence occurs, the build with `--funded` ends in error.

If several branches lead to an external call, the autoprover adds the maximum cost of the site before the call and the maximum budget for continuation, taking into account the call. These maxima can occur on different branches. For all branches, except for the final revert, the ABI methods and the methods of checking responses must be the same. If the plan of one of these branches differs or the cost cannot be determined, the total budget is not issued. Revert branches are involved in calculating local value.

[Implementation theorems](../../Hence/IR/Auto/Batch/FramePlan.lean) requires valid input, correct client status, free locking, recording capability for changing methods, and available call depth. The tokens must satisfy `Calls.Ready`, including the exact bytes of the verified ERC–20. The model forecast should give a successful result. Transfers require a non-zero address of the frame owner and key sharing conditions for each step. The second transfer takes into account the balance and allowance after the first. The boundary is sufficient for this result and may exceed the actual flow rate.

For independent verification, run `python3 scripts/test_fixed_funding.py .work/CollectionGas` with local Anvil. The test deploys the token and the client and passes each method a specified budget with the addition of the transaction base value and calldata. `BatchPay` and `AllowanceQuery` packages built by the same command are also supported.

## Properties under explicit assumption

For example, in all successful responses, `count()` does not exceed 100. Then, for [CountCache](CountCache.lean), you can check that after creating and after each `saved ≤ 100` call. The [Count](Count.lean) itself does not guarantee such a restriction. The command tests the consequence of a hypothesis that needs to be separately substantiated for a particular environment.

```sh
python3 scripts/hence.py prove examples/fixed/CountCache.lean --engine fixed \
  --bound 'saved <= 100' --assume 'count() <= 100' --out .work/Bound.lean
```

Without `--package`, the constructor and all DSL methods are tested. To check bytecode, add `--package .work/CountCache --trust native` to the command and select the new `--out` path. The package must be assembled with the same trust policy. `--assume` can be repeated for different signatures. Each assumption applies to all addresses and arguments of said getter. The law limits only a successful response to an 32 byte length. In case of failure or other length of response, the usual behavior of the client remains. Assumptions and proof hash are stored in the `.lean.assumptions.json` file.

[AssumedProperty](../../Hence/IR/Auto/Batch/Assumed.lean) includes the usual proof of execution at `SupportedSeries` without limiting the value of the response. For additional inference about `saved`, the actual `STATICCALL` records from the client, the address, the full query data, and the word received are checked. When selectors match, the condition must be met for all relevant interpretations. The restriction does not add verification to the executable code.

## Proven external getter

[CountCache](CountCache.lean) retains the `count()` value of [Count](Count.lean). Both source and both packages are needed to verify.

```sh
python3 scripts/hence.py build examples/fixed/CountCache.lean .work/CountCache --engine fixed --trust native
python3 scripts/hence.py build examples/fixed/Count.lean .work/CountFixed --engine fixed --trust native
python3 scripts/hence.py link examples/fixed/CountCache.lean .work/CountCache \
  examples/fixed/Count.lean .work/CountFixed --trust native --out .work/FixedLink.lean
lake env lean --trust=0 .work/FixedLink.lean
```

The command rechecks the build from trusted sources and links the requests to the getters on the full ABI. For example, the `count() returns (address)` has the same selector as the `count() returns (uint256)`, but the Lean will reject such a pair. In this example, additional axioms `native_decide` are listed in `.work/FixedLink.lean.trust.json`. To check without them, remove the `--trust native` in all three commands and use the new directories.

[Timed.TotalWithCatalog](../../Hence/IR/Auto/Batch/Catalog.lean) requires that, once a client has been created, a verified runtime provider stands at the selected addresses and the addresses are not precompiles. In this case, the child call has an outcome under any gas budget, including revert and exclusion. When the storage is matched to the supplier’s state, [GetterValues.success](../../Hence/IR/Auto/Batch/GetterValues.lean) further links the arguments and bytes of a successful response to DSL. Conformance of public fields is checked by slots layout. The meaning is valid at the time of reading. A joint history of arbitrary changes to both contracts remains outside the scope of this certificate.

`link` now accepts a single vendor with local methods and field getters, and all direct client requests must be covered by that vendor.

## Properties for all calls

In [Buckets](Buckets.lean), one operation can transfer some of the funds to the reserve. Check that the sum of the three fields is retained. The first command uses only the specification. The following commands collect the contract and test the same property with byte binding.

```sh
python3 scripts/hence.py prove examples/fixed/Buckets.lean --engine fixed \
  --constant 'left + right + reserve' --out .work/Sum.lean
python3 scripts/hence.py build examples/fixed/Buckets.lean .work/Buckets --engine fixed --trust native
python3 scripts/hence.py prove examples/fixed/Buckets.lean --engine fixed \
  --constant 'left + right + reserve' --package .work/Buckets --trust native --out .work/Calls.lean
```

`--constant`, `--nondecreasing`, and `--nonincreasing` compare the meaning of the expression before and after the **each** call. Expressions consist of fields `UInt`, natural constants, `+`, `*`, and brackets. `--constant 'left + right'`'s statement for this contract is false. It will end up in error.

Without a package, [Claim](../../Hence/DSL/Fixed/Property.lean) proves the property for all transitions from states satisfying the invariant. With the `--out` package, [ExactProperty](../../Hence/IR/Auto/Batch/Property.lean) is additionally included for all finite direct call histories after successful creation. For each step, reverts and slots compliance with DSL state are taken into account. In `.lean.trust.json`, when you expand the trusted computing base, you can see what facts were required for the property and for the package itself.

## Nonlinear invariant

[Bounds.lean](Bounds.lean) specifies `s.low * s.low ≤ s.high * s.high`. The constructor needs to take `1 ≤ ceiling²` out of the non-zero upper boundary. `set` needs to take `lo² ≤ hi²` out of `lo ≤ hi`. Both problems arise when checking the specification and don't require squared in bytecode.

```sh
python3 -m venv .work/solvers
.work/solvers/bin/python -m pip install -r requirements-solvers.txt
for solver in z3 cvc5
do
  .work/solvers/bin/python scripts/hence.py build examples/fixed/Bounds.lean .work/Bounds-$solver --engine fixed --trust "$solver"
  .work/solvers/bin/python scripts/hence.py verify examples/fixed/Bounds.lean .work/Bounds-$solver --engine fixed --trust "$solver"
done
cmp .work/Bounds-z3/creation.hex .work/Bounds-cvc5/creation.hex
```

Linear targets are first handled by `omega`. The `--trust z3` or `--trust cvc5` parameter allows Lean to accept a separate statement when `unsat` responds to a negative assumption. The trusted computing base includes the task translator, the startup program, the selected solver, and native Lean computations. `trust.json` records the actual dependencies of the final theorem, including the text and SHA-256 of each query. Option `--trust native` allows only additional native computing. Without a flag, standard Lean axioms are available.

## What to check in the package

* `abi.json`, `creation.hex`, and `runtime.hex` contain interfaces and programs. The constructor's arguments need to be coded separately.
* `Expected.lean` captures the source, bytes and condition `Delivery`. `Certificate.lean` contains the generated proof. `Request.lean` connects it to the condition in `Hence.Request.delivered` theorem.
* [Timed.Total](../../Hence/IR/Auto/Batch/Total.lean) for local contracts covers any finite sequence of direct calls after successful off-the-region precompiles in the project model. Failures, condition and link to DSL history are included. The scope of this generator is limited to local actions, flat `UInt` recording, supported operations, and static ABI. External contract calls are outside this profile.

## Updating without moving data

[CountV2](CountV2.lean) adds an `checkpoint` field to the counter and an invariant `checkpoint ≤ total`. Prepare both packages and check the transition.

```sh
python3 scripts/hence.py build examples/fixed/Count.lean .work/Count --engine fixed --trust native
python3 scripts/hence.py build examples/fixed/CountV2.lean .work/CountV2 --engine fixed --trust native
python3 scripts/hence.py upgrade examples/fixed/Count.lean .work/Count \
  examples/fixed/CountV2.lean .work/CountV2 --engine fixed --keep-behavior --trust native --out .work/Switch.lean
```

The `--keep-abi` key adds proof to [KeepsABI and KeepsErrors](../../Hence/IR/Auto/Batch/Extension.lean). Each published method must retain the signature, results types, and `view` attribute, each event being `indexed` types and positions. The names and types of arguments of all reported errors are retained, even if the methods do not yet return them. You can add methods, events and errors. The arguments of the constructor can change. The same headings allow for changes in the logic of the methods. Without the key, migration is checked without the requirement to save the interface.

The `--keep-behavior` key includes `--keep-abi` and checks [old-style](../../Hence/IR/Auto/Batch/Behavior.lean) at DSL. For any state of the new version, we discard the added fields and compare the result of each old method. We record the same inputs, call conditions and sequence of external requests and responses. Old fields, returned values, logs and failures must match. For example, the addition of `checkpoint` is acceptable, and the substitution of `total += n` by `total += s.total` does not pass. Changes in gas prices and availability of other contracts are beyond comparison.

`upgrade` retests both packages and builds a single byte theorem. The names and order of the existing fields must be preserved. The unused slots of the old contract are zero, so the new field will also get zero. The constructor of the second version does not start when replacing the code. Invariant `checkpoint = total` would be suitable for the initial state, but when you update the already accumulated counter, the equality may be violated.

[Timed.Extension and Timed.Continue](../../Hence/IR/Auto/Batch/Migration.lean) proves compatibility for any valid previous state and checks for further direct calls after code change. The replacement is supposed to preserve the storage. Implementing a proxy, updating rights, transferring values between slots, and preserving the behavior of older methods require separate specifications. Sources must be trusted local Lean files with regular single-line `import`. When tested together, each version gets its own namespace.

For `UInt[address]`, [migration-checking](../../Hence/IR/Auto/Batch/AddressMigration.lean) is valid. The order, types and names of the fields must be the same. Inserting a scalar field before the table shifts all balances and is deflected. New methods can be added. The `python3 -B scripts/test_fixed_address_upgrade.py` command checks for an update to AssetVault with the addition of two reading methods, followed by a failure when the payout recipient changes and when the table shifts.

Run `python3 scripts/test_fixed_upgrade.py --trust z3` or select `cvc5` to check the transition from a linear boundary to a square and negative counter example. With `--out`, an `.lean.trust.json` report will appear next to the proof, sharing dependencies between `Earlier`, `Later`, and `FixedUpgrade` using additional trusted components.

## Upgrading a pool with allowances

Add to [SharePool](SharePool.lean) a second way to read the total issue of shares. The names, order, and types of fields are retained. The first version of 13 methods, the second 14. For the new version, allow additional bytes after the arguments of the constructor. Each assembly checks its own condition for length.

```sh
mkdir -p .work/PoolUpgrade
sed '/^  view totalShares()/a\  view totalSupply() : uint256 => s.supply' \
  examples/fixed/SharePool.lean > .work/PoolUpgrade/SharePool.lean
python3 scripts/hence.py build examples/fixed/SharePool.lean .work/PoolUpgrade/v1 \
  --engine fixed --trust native --expected-calls 100
python3 scripts/hence.py build .work/PoolUpgrade/SharePool.lean .work/PoolUpgrade/v2 \
  --engine fixed --trust native --expected-calls 100 --allow-constructor-suffix
python3 scripts/hence.py upgrade examples/fixed/SharePool.lean .work/PoolUpgrade/v1 \
  .work/PoolUpgrade/SharePool.lean .work/PoolUpgrade/v2 --engine fixed --trust native \
  --keep-behavior --pair-scope bench/results/share_pool_compilers/strict/requests.json \
  --out .work/PoolUpgrade/Switch.lean
python3 -B scripts/test_share_pool_replacement.py .work/PoolUpgrade/v1 .work/PoolUpgrade/v2
```

[Joint certificate](../../Hence/IR/Auto/Batch/PairUpgradeHistory.lean) connects bytes of both versions with pool history. After deployment and arbitrary finite sequence of supported direct calls, the code is replaced between transactions. Storage, nonce, all balances and permissions are saved, and the new version is invariant performed. The second sequence of calls is then checked. For external calls, the `SupportedSeries` terms of each version apply. Exchange rules and properties of specific external tokens must be checked for each version separately.

Mathematical permissions are saved for all pairs of addresses. Matching physical slots requires separating the keys used for both histories. Here, Lean tests this condition to combine the keys received by both decoders from 57 requests. The sequence of calls can be of a different length and order if all the desired pairs are included in this set. Global injection of Keccak is not expected.

The last command requires an Anvil. It changes the code through `anvil_setCode` at three non-zero allowances, performs the translation at allowance, checks the revert of the next transfer and redemption of shares. The proxy update mechanism and update rights remain outside the scope of the example.

## Reading before and after a transfer

[Receipts](Receipts.lean) saves two pictures of the contract balance on deposit. Within one transition, you can use the value obtained through `let … ← readFrom` as the argument for the next call or save it in the field. The client fields are recorded after all external calls. `reads` indices in `assumptions.json` are counted from zero and indicate the positions of `STATICCALL` among the queries of the method. Other positions correspond to `CALL` with the obligatory answer `true`.

[Assembly and binding to a specific ERC–20](../../scripts/hence.md) runs through `build` and `link-roles --token asset`. The full `python3 -B scripts/test_fixed_receipts.py --anvil` test also checks for bytecode deviations with mixed snapshots and matches nested calls with execution on Cancun. Without the `--anvil` flag, Lean and Python are enough.

[MeasuredSwap](MeasuredSwap.lean) shows you how to test results between external calls. The contract accepts one token and issues another at a ratio of 1:1 from the pre-replenished stock. Balance increase is used for payment. If the increase is less than the minimum or the transfer of the output token failed, the input transfer is also rolled back. It is a training exchange without liquidity management.

```sh
python3 scripts/hence.py build examples/fixed/MeasuredSwap.lean .work/MeasuredSwap --engine fixed --trust native
python3 scripts/hence.py link-roles examples/fixed/MeasuredSwap.lean .work/MeasuredSwap \
  --token asset --token output --trust native --out .work/SwapLinked.lean
python3 -B scripts/test_fixed_measured_swap.py --package .work/MeasuredSwap --anvil
```

The `before` field for each `assumptions.json` request contains checks that are performed before it. Values from reads and calculations are numbered in order of receipt. A subsequent request may refer only to values already received. A separate negative test removes the minimum check from the bytecode generation plan when the original DSL is unchanged. Linking the two roles involves a specific ERC–20 image at each address and fulfilling the preconditions of the external call theorem.

## One transition for both swap directions

[MeasuredMarket](MeasuredMarket.lean) sets the formula once in `internal exchange(input, output, n, minimum)`. Only `sellX` and `sellY` are included in ABI. The internal junction receives `UInt` parameters and sees the status and context of the current call. When accessing it from the external method, put a space in front of the bracket, as in `exchange (s.coinX, s.coinY, n, minY)`. The transition call is inserted into the method body without an additional EVM frame.

In both directions, the input reserve should be positive. Once transferred, the contract measures the actual gain, applies the 997/1000 coefficient, and selects the maximum integer payout that satisfies the inequality in `checkedMax`. Zero payout and violation of the recipient's limit result in revert. Reserves are taken from pool balances of different tokens. The example involves pre-replenishment, does not implement the issue of shares and does not prove the economic properties of arbitrary replenishments.

You can write the condition on the product of the reserves, and the compiler recognizes the following form, including the reverse order of the sides of the second inequality.

```lean
let dy ← checkedMax (dy ≤ y ∧ (x + dx) * (y - dy) ≥ x * y)
```

The names and expressions for `x` and `y` must be the same for each repetition. The `dy ≤ y` restriction explicitly prohibits writing off over reserve even at zero `x`, where a truncated subtraction on `UInt` would hide the error. With `x + dx = 0`, the checked profile rejects the call, even if the mathematical set of allowable payouts is not empty.

If successful, [`Checked.div_product_iff`](../../Hence/DSL/Fixed/CheckedMax.lean) proves to any integer `r ≥ 0` that both constraints are met exactly at `r ≤ dy`. Operands, their intermediate calculations, `dx * y` and `x + dx` should be placed in one word. Products of reserves in inequality do not need to be calculated in EVM, they can be more than one word. In example `x = first * 1000`, `dx = net`, `y = reserve`. Limitation refers to the selected payment taking into account the observed values. The actual change in balances depends on the behavior of the tokens.

```sh
python3 scripts/hence.py build examples/fixed/MeasuredMarket.lean .work/MeasuredMarket --engine fixed --trust native
python3 scripts/hence.py link-roles examples/fixed/MeasuredMarket.lean .work/MeasuredMarket \
  --token coinX --token coinY --trust native \
  --product sellX coinX coinY 997 1000 --product sellY coinY coinX 997 1000 \
  --out .work/MarketLinked.lean
python3 -B scripts/test_fixed_measured_market.py --package .work/MeasuredMarket --anvil
```

The two `--product` flags specify the requirements regardless of the formula in the source. [`ProductHistory`](../../Hence/IR/Auto/Batch/RoleProduct.lean) associates bytes of creation and execution with changes in the four balances on each successful direct call of the selected method. If reserves are equal to `x, y` at the call entry, the user spends `n`, the pool receives `n`, and the output token goes from pool to user in an amount of `p`. It is proved that `p > 0`, `p ≥ minimum`, the product of real integer reserves has not decreased and for any `r : UInt` equivalence is satisfied.

```text
r ≤ y  ∧  1000*x*y ≤ (1000*x + 997*n)*(y - r)    ↔    r ≤ p
```

The rule requires different token addresses. From the success of the exchange, it follows that the sender is different from the pool. When called on behalf of the pool itself, the transfer keeps its balance, so the measured arrival and payout are zero. The `0 < dy` condition precludes such success. Check the constructor's address when deploying. Both addresses must have a verified code ERC-20. At the beginning of the history, the state of the tokens should be linked to the model, and the affected storage keys require no collisions. History allows for reverts. The rule does not guarantee a successful exchange at any entry, fair price after arbitrary deposits or support for third-party tokens withholding a transfer fee.

`python3 -B scripts/test_fixed_measured_product.py` checks both directions at 997/1000 and 995/1000. Reference examples with confused tokens, outdated fee, calculation of the requested amount instead of the measured arrival and a weakened minimum should be rejected. [Gas measurements](../../bench/results/measured_compilers/README.md) uses the same transaction sequences for four compilers.

The Anvil brute-force test finds the maximum payout on small reserves and compares enclosed calls, events, balances and permissions. In a separate step, the test intentionally changes the fee when compiling a single direction and requires Lean to fail.

### Different addresses during deployment

The [DistinctMarket](DistinctMarket.lean) addresses are checked by a constructor.

```lean
constructor(token : address, other : address) => do
  require (token ≠ other)
  return { coinX := token, coinY := other }
```

```sh
python3 scripts/hence.py build examples/fixed/DistinctMarket.lean .work/DistinctMarket --engine fixed --trust native
python3 scripts/hence.py link-roles examples/fixed/DistinctMarket.lean .work/DistinctMarket \
  --token coinX --token coinY --distinct coinX coinY --funded --trust native \
  --product sellX coinX coinY 997 1000 --product sellY coinY coinX 997 1000 \
  --out .work/DistinctLinked.lean
python3 -B scripts/test_fixed_measured_market.py --distinct --package .work/DistinctMarket --anvil
python3 -B scripts/test_fixed_role_funding.py .work/DistinctMarket .work/DistinctLinked.lean
```

`--distinct coinX coinY` adds to the [DeployedApart](../../Hence/IR/Auto/Batch/Apart.lean) certificate. With any successful creation from these bytes, the result of the constructor has different values of the fields `coinX` and `coinY`. This is the same result used in both `ProductHistory`s. Verification also applies to rearranged arguments. `MeasuredMarket`, without limitation, rejects such a request. Tests also compare the modified plans of the constructor with the source.

One pair added 12 bytes to the creation code and 220 gas to the deployment transaction in this example. Of these, 28 gas is compared to two-word loading and conditional transition. Executables 336 bytes and ABI of both variants match. The difference of addresses allows for one zero address. The presence of the code at the selected addresses and its relationship with the model are checked separately when associated with the environment.

The [Comparison with solc, Solar and Lithe](../../bench/results/distinct_compilers/README.md) uses the same check in every constructor. On four successful exchanges, the total savings relative to the Solar amounted to 152 gas, six rejected calls cost the 34 gas more. In total, ten calls saved the 118 gas.

With the `--funded`, the [planner](../../Hence/IR/Auto/Batch/MovePlan.lean) takes into account all five calls. After two reads and `transferFrom`, the next `balanceOf` sees the result of the translation. The last `transfer` uses the calculated payout. [gas-adequacy](#sufficient-gas-for-erc20-calls) is in place for the entire path. Changing the order of requests or bytes requires re-checking.

| Assembly | SellX budget | SellY budget | SaleX expense | SaleY expense |
| --- | ---: | ---: | ---: | ---: |
| 336 bytes, by default | 94 642 | 94 653 | 58 317 | 58 328 |
| 342 byte, `--expected-calls 200` | 94 551 | 94 562 | 58 217 | 58 228 |

Budgets are taken from verified certificates. The flow is measured before gas returns to Cancun on two calls with zero initial balance of the token received from the trader. All four columns exclude the base transaction cost and calldata. [Comparison on ten transactions](../../bench/results/measured_reads/README.md) also takes into account failures and deployment costs.

## Reading allowances from a verified contract

The [Permissions](Permissions.lean) has permission stored by a couple of addresses. [AllowanceQuery](AllowanceQuery.lean) can read any pair, while `sync` can read the second key as the client address. The `link` command verifies ABI, destination address, code of both participants, and compliance of the response with the supplier’s DSL method. The values of the getters require the correct presentation of the provider's book of accounts, including the consistency of the requested pair when reading.

```sh
python3 scripts/hence.py build examples/fixed/Permissions.lean .work/Permissions --engine accounts
python3 scripts/hence.py build examples/fixed/AllowanceQuery.lean .work/AllowanceQuery --engine fixed --trust native
python3 scripts/hence.py link examples/fixed/AllowanceQuery.lean .work/AllowanceQuery \
  examples/fixed/Permissions.lean .work/Permissions --peer-engine accounts --trust native --out .work/Pair.lean
```

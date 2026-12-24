# Calling a token

A user calls `collect(50)` after approving the collection contract. The user is the caller of `collect`. The token sees the collection contract as the caller of `transferFrom`. Mixing up the two addresses spends the wrong allowance.

For [Token.hence](../examples/fixed/Token.hence), omit `--engine` to select the Fixed account book. [Indexed Auto](cli.md#check-an-indexed-token) accepts the same file with `--engine auto` and uses a different allowance layout. The later examples use embedded Lean. Only load trusted Lean sources, which can execute code even during verification.

## Building the token from a specification

[Token.hence](../examples/fixed/Token.hence) declares the six ERC-20 methods, the two events and a constructor that issues the initial supply to its caller. The compiler recognizes the shape of each transition after resolving the bindings. Names and source order determine the ABI. The checks follow the declared effects.

```sh
hence build examples/fixed/Token.hence .work/token --trust native --engine alpha
hence verify examples/fixed/Token.hence .work/token --trust native --engine alpha
```

```hence
invariant sum(Account.balance) = supply

transition move(src: Account, dst: Account, amount: UInt) {
  src.balance -= amount
  dst.balance = ?
}
```

Only these two balances may change. The sum fixes the credit to the recipient. If both names denote the same account, the debit still requires sufficient funds. The balance then stays unchanged. Spending a finite allowance reduces it even on a self-transfer. Removing the example's conditional around the permission debit makes the largest allowance finite too.

This path supports one supply, one balance field, one ordered permission table and a single sum invariant. It accepts the three getter shapes, a permission assignment, direct and delegated moves, event arguments drawn from the caller or inputs, and optional success acknowledgements. It has no fallback or external calls. A failed checked subtraction reverts with empty data by default.

### Optimizing for a workload

A direct local account book can use a short transfer path when the amount is zero. The event and return value still have to match the source. For eligible joint debits with a packed selector table, the compiler compares two layouts without a workload. It estimates deployment alone and deployment plus a single call with cold storage. Cases include approval, rejection, regular debits and zero self-transfers, including the delegated form. Each layout is scored by its largest estimated extra cost over the cheaper option for each case. A tie keeps the smaller deployment.

The cold estimate allows one balance key even when sender and recipient coincide, and a separate allowance key for delegated transfers. Warm keys, repeated calls or access lists can change the ranking. The cost comparison is a compiler heuristic. The verifier checks the selected implementation independently.

To optimize deployment alone, pass `--expected-calls 0`. For a direct local book without staged errors, you can also pass a representative list of requests at build time. The compiler uses the method frequencies, the proportion of zero debits and an estimate of unlimited approvals to compare implementations. A different workload may favor a different layout.

The second build below reads [the Strict benchmark requests](../bench/results/token_compilers/strict/requests.json) from a source checkout. If you used `hence examples`, download the JSON file separately and pass its local path to `--call-history`.

```sh
hence build examples/fixed/Token.hence .work/compact --trust native --expected-calls 0 --engine alpha
hence build examples/fixed/Token.hence .work/priced --trust native --engine alpha \
  --call-history bench/results/token_compilers/strict/requests.json
hence verify examples/fixed/Token.hence .work/priced --trust native --engine alpha
```

The file is a nonempty JSON array. Each request has a 20-byte `from` address, hex `data` and optionally a `value` in wei. For example, this request calls `totalSupply()`.

```json
[{"from":"0x0000000000000000000000000000000000000001","data":"0x18160ddd","value":"0x0"}]
```

For indexed transfers with an unlimited allowance, the compact implementation can reject a request before computing the debit. Even the largest `uint256` request fits the unlimited allowance. The early comparison therefore rejects only insufficient finite allowances. It saves 22 gas on those refusals and leaves successful calls and deployment unchanged. The alternative layout that skips writes at the maximum allowance retains its own branch.

When a direct transfer branches to either a shared debit or an event without a write, `JUMPI` can test the amount itself. Dropping `ISZERO` saves one byte and 14 gas on positive transfers. Zero transfers then cost 8 gas more. With a forecast the compiler compares both layouts after linking, including the cost of deployment.

Verification reconstructs the implementation from the source and the exact bytes without the forecast. The forecast neither restricts the accepted calls nor discharges storage assumptions.

### Typed errors

To return typed errors, declare them alongside the events. Put checks before the first effect to expose the same errors to static callers.

```hence
error InsufficientBalance(address, UInt, UInt)
error InsufficientAllowance(address, UInt, UInt)
```

In `transfer`, check the sender's balance.

```hence
require amount <= sender.balance else InsufficientBalance(sender, sender.balance, amount)
move(sender, to, amount)
```

In `transferFrom`, place the two checks in the order you want their errors to take priority.

```hence
require amount <= limit(owner, spender) else InsufficientAllowance(spender, limit(owner, spender), amount)
require amount <= owner.balance else InsufficientBalance(owner, owner.balance, amount)
move(owner, to, amount)
```

The equations in `move` describe simultaneous changes. The checks read the opening balances. If both checks fail, this version returns `InsufficientAllowance`. Reverse them to return `InsufficientBalance` instead. Omitting a check keeps the implicit debit safe. Failed transfers commit no writes or logs.

### Static entry

A static caller can observe which check ran first. Suppose the caller of `transfer` has a zero balance and sends one unit. With the check above, `STATICCALL` fails with `InsufficientBalance(caller, 0, 1)`. If you move the check below `move`, the first attempted effect raises a static violation with empty return data. An ordinary call returns the typed error in both versions. Getters remain available.

For local writers, the compiler may move the static check to entry only when that preserves the observable result. For a direct local move, the first mandatory store or event can enforce the static exception. A debit failure before that operation uses a shared transient write followed by an empty revert. This keeps the exception on that path, including the full loss of the child gas budget in static mode. A malformed argument still reverts before reaching the probe. When the source declares a typed error before its first effect, the compiler keeps that earlier error observable. The [instruction checker](../Hence/IR/Auto/Deferred.lean) verifies that the prefix cannot write or emit a log. It checks every branch, the full revert payload and the first static violation. The [Cancun test](../scripts/test_source_book.py) observes those bytes from a second contract, including when both checks fail or the caller has sufficient allowance. For writers with a deferred check, the receipt proof accounts for the executed path. The optional `--gas` report does not yet give a separate upper bound for the entire frame of such a writer.

Verification regenerates the Lean target from the exact file bytes. Even a renamed local requires a new package. Lean checks the parser result in the kernel and compares the generated interface with the parsed constructor inputs, method signatures, mutability, event fields, indexed flags and error declarations. The [source proof](../Hence/IR/Auto/SourceBook.lean) checks the result of the parsed static writer on every admitted book. The package also proves `PairWrites.StaticPaths` on the runtime with the same first-effect condition. The earlier admission lemma alone covers malformed arguments and eager static failures. The additional obligations cover the typed failures that precede an effect. Validity of the input book, storage representation, unlocked entry and sufficient gas for a typed revert are still required.

For every getter, Lean also compares its complete body against the parsed rules for every mathematical account book, caller, decoded argument list and static flag. `totalSupply`, `balanceOf` and `allowance` must return the same word without changing state or emitting events. Invalid arguments or a result too large for the ABI must revert with empty data. The validator checks slot names, argument positions, method counts and any extra rules before accepting this proof.

For the constructor, Lean checks every creator and initial amount that fit the ABI against the parsed initializer, starting with all fields zero. For an ordinary write, Lean compares the generated endpoint with the interpreter for every admitted request on an account book whose balances sum to its supply and whose supply and permissions fit their storage words. The return values, ordered events, revert reason and error arguments must agree. Every resulting field must satisfy the simultaneous equations and the invariant. A revert must preserve every field. This check runs again for a changed specification, including changes to the order of guards.

For this deterministic profile, Lean also proves that each constructor and ordinary write has exactly one resulting state. If the recipient balance is implicit, the sum invariant fixes its value once all other balances and the supply are known. A transfer from an account to itself leaves its balance unchanged because the debit and the unknown refer to the same key. For [local Auto](conformance.md#unique-results), a range of admissible answers without a rule selecting one outcome also fails the uniqueness check.

A [differential test](../tests/SourceBook.lean) also compares interpreter plans, Fixed admission and generated endpoints on a finite sample. The certificate records native assumptions in `trust.json`. For call histories, `assumptions.json` specifies the required coverage of accessed pairs and separation of their storage keys.

### Proving conservation before choosing an implementation

```sh
hence prove examples/fixed/Token.hence --conserves-supply --out Supply.lean --engine alpha
```

For each valid constructor amount `n`, the proof establishes successful initialization. After any finite history of calls, both the supply and the sum of the balances still equal `n`. This excludes a method that quietly mints matching amounts of supply and balance while preserving the equality between them. The sum covers **all** addresses, including those receiving their first transfer. A call that reverts leaves the previous state in the history.

Lean checks the exact source bytes and every endpoint of the parsed account book. The proof works with either allowance policy and with typed errors. It imports only DSL modules, including the [account book interpretation](../Hence/DSL/Fixed/Source.lean). It needs no EVM image or storage assumptions.

### Reusing one proof across implementations

Keep `Supply.lean` as the approved model proof. Check it directly, then apply it to the direct package built above and to a second implementation with a transient guard.

```sh
token=examples/fixed/Token.hence
hence prove "$token" --conserves-supply --out Supply.lean --check --engine alpha
hence build "$token" .work/guarded-token --guarded --trust native --engine alpha
for pkg in .work/token .work/guarded-token; do
  hence prove "$token" --conserves-supply --out Supply.lean --check --engine alpha \
    --package "$pkg" --trust native
done
```

The checker compares the file with a local reconstruction byte for byte and runs only its own copy. It checks the model with the Lean kernel on every replay and leaves the file untouched. Changing the allowance policy invalidates the saved proof even if the new policy also conserves supply.

For these commands, `--trust native` applies only to implementation verification. The checker replays the original delivery theorem and links that implementation to the same source proof. The combined theorem must use exactly the package's extra trusted facts. The two implementations may differ in code and gas use.

### Checking the deployed token

```sh
hence prove examples/fixed/Token.hence --conserves-supply --engine alpha \
  --package .work/token --trust native --out Delivered.lean
```

With a fresh output path and no `--check`, the CLI checks and exports a combined proof for the exact creation and runtime bytes. It accepts both direct and guarded local entry. The theorem covers successful creation at a non-precompile address followed by any finite history of direct calls, including reverts. Changing even whitespace in the approved source requires a new package.

To recheck the export independently, run `lake build` in a Hence source checkout and then `lake env lean --trust=0 /path/to/Delivered.lean` with the path to your export.

The exported `Hence.Request.delivered` retains the package theorem and adds two distinct results.

| Result | Guarantee | Allowance assumptions |
| --- | --- | --- |
| `StoredSupply` | Slot 0 and the sum of all slots at `1 + address` equal the first word of the constructor arguments. | None |
| `SupplyDelivery` | The full account book follows one source history, including its allowance values, and retains the initial supply. | Distinct keys for the tracked pairs (`LP.Separate`) and coverage of every pair accessed (`PairHistory.Covers`) |

The [projection rule](../Hence/IR/Auto/Batch/PairProjection.lean) reads the allowance table from the actual storage before each call. The verifier checks that replacing this table preserves the ordinary slots, the invariant and the measured quantity. Even if two pairs shared a storage key, a delegated transfer could only redistribute balances. This proves conservation. It gives no guarantee about who was authorized to spend in that case. No extra EVM instructions are needed.

The [general history rule](../Hence/IR/Auto/Batch/PairHistory.lean) still applies to any property proved for every canonical constructor and call history, under the storage assumptions of the full account book. The companion `Delivered.lean.trust.json` records extra trusted facts and the digest of the exported file.

### Verifying one full allowance history

For a finite sequence of direct calls, Lean can discharge both allowance assumptions. Supply a JSON array of inputs in order. The [sample](../examples/fixed/Token.scope.json) includes approvals and delegated transfers.

```sh
hence prove examples/fixed/Token.hence --conserves-supply --engine alpha \
  --package .work/token --trust native \
  --requests examples/fixed/Token.scope.json --out History.lean
```

Each object needs a 20-byte hex `from` address and hex `data`. An optional `value` is a uint256 integer or hex string, defaulting to zero. The checker rejects extra fields, including supplied results. An empty array covers creation alone.

The extra theorem `RequestedHistory` binds the exact sequence to the same deployment, EVM receipts and source transitions. It keeps repeated calls, invalid calldata, reverts and any bytes after the ABI arguments. The result holds for any gas budget, static flag and transaction boundary at each position. It does not predict one set of return values or guarantee that every call succeeds.

The [history rule](../Hence/IR/Auto/Batch/PairReplay.lean) uses each deployed method's ABI and pair access pattern to infer which keys may be needed. Lean proves coverage and checks storage separation once on those pairs, with one additional `native_decide` fact in `History.lean.trust.json`. This gives no claim about separation for other pairs. To check a different sequence against the same model proof, replace `--out History.lean` with `--out Supply.lean --check` and provide the new request file.

Only the storage check removes duplicate pairs. The history retains every call in its original position. A failed delegated transfer may still read an allowance, so that pair counts too. With 1,000 owners approving one spender each, Lean checks the 1,000 distinct ordered pairs that occur. It does not enumerate all one million combinations. The proof encodes calldata in big-endian chunks of up to 256 bytes with explicit lengths to retain zero bytes and avoid elaborating a separate numeral for each byte.

To measure the key check from a checkout, generate an input file at a fresh path. The timer includes Lean startup, source elaboration and key verification. The second command runs the full package check on the same inputs.

```sh
python3 scripts/test_book_property.py --measure-sparse .work/calls.json --sparse-calls 1000
hence prove examples/fixed/Token.hence --conserves-supply --engine alpha \
  --package .work/token --trust native --requests .work/calls.json --out History1000.lean
```

The fixture has 991 approvals in a ring and nine control calls. The checker expects 994 distinct ordered pairs. The controls include a duplicate, a self approval, a read outside the ring, a delegated transfer without a grant, invalid input and a long calldata suffix. The test compares the compact encoding of these controls with their literal bytes in Lean.

## External calls and trust

[Collection.lean](../examples/fixed/Collection.lean) reads its own token balance and requests a transfer from the caller's account. The constructor receives the token address.

```lean
import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Peer
open Hence DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  view balanceOf(address) : uint256
  external transferFrom(address, address, uint256) : bool
}

contract Collection (s, msg) {
  state token, last : UInt
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view stored() : uint256 => s.last
  view balance() : uint256 => readFrom s.token Asset.balanceOf(msg.self)
  external collect(n : uint256) => do
    requireTrue s.token Asset.transferFrom(msg.sender, msg.self, n)
    update s { last = n }
}
```

`readFrom` performs a static call. The expression `msg.self` refers to the collection contract. A successful `collect(50)` requires `transferFrom` to return `true` and records 50 in `last`. Two successful calls for 50 and 20 leave `stored()` equal to 20. The field tracks only the latest request.

There are three ways to reason about an external contract.

1. **Interface** specifies the request and the response format. An arbitrary token could return `true` without moving any funds.
2. **Assumption** lets you rely on an explicit property of a successful single-word `view` response. See [Assumed.lean](../Hence/DSL/Fixed/Assumed.lean). The conclusion depends on that assumption.
3. **Verified bytecode** can be linked to the caller with `link-roles --peer` or a project. [Pool.json](../examples/fixed/Pool.json) names the [SharePool](../examples/fixed/SharePool.lean) client and its providers. Check the report for code at each address, the request scope and the history assumptions. The `--token` flag selects the specialized `Token.code` model. Use `--peer` to link a `Token.lean` package.

A fully guarded Fixed contract rejects reentrant calls, including `view` calls, while the lock is held. The `--direct-entry` optimization is available for proven local methods with no external calls. An ABI check alone gives no safety guarantee for arbitrary callbacks or flash loans.

For eligible `requireTrue` calls the compiler can [publish the completed update](reentrancy-guide.md) before the external call. The callee can read the new state and perform a nested transition. Check that your protocol allows this order. A failed call restores the journal at entry. The [flash loan example](flash-policy.md) allows the borrower to invoke one named handler during a specific phase.

## Arithmetic

Write an invariant directly over the state. For example, a vault can track its remaining capacity with `invariant s.capacity - s.used = s.remaining`. Hence also requires `s.used ≤ s.capacity`. A vault with capacity 3, usage 5 and zero remaining capacity fails this invariant.

Subtraction, division and remainder in an invariant add proof obligations. Every subtraction needs enough units and every divisor must be positive. The obligations apply to the whole invariant, even under multiplication by zero, negation or a disjunction. They add no EVM instructions. To allow an empty pool, express its price bound without division, for example `invariant s.reserve ≤ s.maxPrice * s.shares` if an empty pool must have zero reserves.

In executable code use `-=` for a debit or bind a checked result. A failed check reverts. [Amounts.lean](../examples/fixed/Amounts.lean) includes both a checked binding and a computed view.

```lean
view left(a : uint256) : uint256 => do
  let v ← checked (s.base - a)
  return v
```

`--post` checks every subtraction and division on successful calls. `--sends` checks subtraction in every argument of every listed transfer. Division is unavailable in `--sends`. A proof of `token.transfer(msg.sender, total - result.total)` also proves that the total did not increase.

## Importing Lean helpers

Fixed uses `UInt` for state and internal amounts. A wire argument or return value still uses its ABI type, such as `uint256`. The generated Lean record represents each amount with `Nat`. In ordinary Lean, `(3 - 5 : Nat) = 0` and `(3 / 0 : Nat) = 0`. Fixed checks the elaborated expressions before accepting those definitions as contract code.

For an operation that can fail, use `checked` in the contract or return an `Option Nat` from a helper. When an operation is always defined, supply a proof in the library.

```lean
import Hence.DSL.Fixed.Contract

def debit (balance amount : Nat) : Option Nat :=
  Hence.DSL.Checked.sub balance amount

def half (amount : Nat) : Nat :=
  Hence.DSL.UInt.divFloor amount 2 (by decide)

def rebate (paid fee : Nat) (h : fee ≤ paid) : Nat :=
  Hence.DSL.UInt.subExact paid fee h
```

`UInt.remainder` also requires a positive divisor. A proof has no runtime representation. A checked debit can fail, so bind its result with `let rest ← debit s.balance amount` in a `do` block.

Fixed follows dependencies through transparent definitions, abbreviations and imported modules. A helper that contains raw subtraction, division or remainder is rejected even when its caller passes safe inputs. Move the operation into the invariant or use one of the forms above. Opaque helpers and unsupported axioms are rejected. The compiler also checks expanded `init`, `methods` and state predicates during replay. Acceptance at this boundary does not guarantee that the compiler can synthesize bytecode for every Lean definition.

## Build the example

```sh
src=examples/fixed/Collection.lean
out=.work/Collection
hence build "$src" "$out" --engine fixed --trust native
hence verify "$src" "$out" --engine fixed --trust native
```

This run trusts Lean's native evaluator. To bind a client to known runtime bytes, see [linked contracts](network.md).

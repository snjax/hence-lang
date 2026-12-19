# The Hence language

Hence describes state transitions and their constraints. Start with [Auto](amm.md) for a text specification with an inferred result. Use **Fixed** for calls to other contracts. A single Lean file can define state, invariants, the ABI, events and errors. In these examples, Hence generates the proofs and Lean checks them against the actual bytecode.

[Bytecode conformance](conformance.md) explains how each profile handles trailing calldata, storage preservation and reentrancy.

| Use case | Source | Profile |
| --- | --- | --- |
| Counters, limits, balances, allowances and interface calls | [Fixed in Lean](../examples/fixed/README.md) | `fixed` |
| State publication before a call, closed call graphs | [Reentrancy](reentrancy.md) | `fixed` (alias `cei`) |
| Local transitions with scalars and entities in text DSL | [Auto](../examples/auto/README.md) | `auto` |
| Exchange of ETH and tokens, routes through the second pool | [Exchange on DSL.Service](../examples/historical/Exchange.md) | `market` or `market-slices` |

Profiles differ in syntax and verification coverage. Both Auto and specialized protocol profiles use the `.hence` extension. See the [CLI reference](../scripts/hence.md) for the full list.

## Your first Fixed contract

[Count.lean](../examples/fixed/Count.lean) stores a single number. Any address can increment it and read the result.

```lean
import Hence.DSL.Fixed.Contract
open Hence DSL.Fixed DSL.Fixed.Concise

contract Count (s, _msg) {
  state total : Nat
  view count() : uint256 => s.total
  external increase(n : uint256) => update s { total += n }
}
```

Run these commands at the repository root. Choose a fresh build directory. **Only load Lean source files you trust.** Lean can execute commands in a `.lean` file even during `explain` and `verify`.

```sh
python3 scripts/hence.py explain examples/fixed/Count.lean --engine fixed
python3 scripts/hence.py build examples/fixed/Count.lean .work/Count --engine fixed --trust native
python3 scripts/hence.py verify examples/fixed/Count.lean .work/Count --engine fixed --trust native
```

`explain` identifies `count()` and `increase(uint256)`. The `build` command creates a package. The `verify` command reconstructs the claim from your local source, checks the files in the package and replays verification. With `--trust native`, you also trust Lean's native evaluation.

- `state` declares a stored field. The initial value of `total` is zero. A `view` declaration exposes a read through the ABI.
- `external` declares a method that can change state. Write each parameter name and type once. Here `increase` has no return value.
- `s` is the state at entry. The second parameter holds the current call context. The counter leaves it unused, hence the name `_msg`.
- `uint256` specifies an ABI word. The mathematical type `Nat` contains all nonnegative integers. If the result cannot fit in a storage word, the call reverts instead of wrapping around.

## Transition and invariant

The constructor in [SpendingLimit.lean](../examples/fixed/SpendingLimit.lean) initializes `available` and `total`. The remaining field, `spent`, defaults to zero.

```lean
import Hence.DSL.Fixed.Contract
open Hence DSL.Fixed DSL.Fixed.Concise

contract SpendingLimit (s, msg) {
  state available, spent, total : Nat
  invariant s.available + s.spent = s.total
  error Insufficient(address, uint256, uint256)
  error AboveLimit(uint256)
  error Zero()

  constructor(amount : uint256) => return {available := amount, total := amount}

  view remaining() : uint256 => s.available
  external spend(n : uint256) => do
    require (0 < n) else Zero()
    require (n ≤ s.available) else Insufficient(msg.sender, s.available, n)
    require (n ≤ 10) else AboveLimit(n)
    update s { available -= n, spent = ? }
}
```

`update` describes one simultaneous change. Each right-hand side can use the values at entry. For example, `update s { left = s.right, right = s.left }` swaps the two fields. Unmentioned fields retain their values. Use `let` for intermediate results, as in [Buckets.lean](../examples/fixed/Buckets.lean).

The expression `available -= n` requires exact subtraction. The placeholder in `spent = ?` asks Hence to infer the new value from the invariant. If 12 units are available and 3 have been spent, `spend(5)` leaves 7 available and 8 spent. The compiler recognizes specific equation forms. A nonlinear constraint may need reformulation or fall outside the profile.

The order of `require` checks determines the revert data when gas is sufficient. With 5 units left, `spend(11)` returns `Insufficient(msg.sender, 5, 11)`. With 12 left, it returns `AboveLimit(11)`. Removing the balance check still leaves the built-in underflow check in `-=`, which reverts with empty data. Put additional properties in [SpendingLimit.rules](../examples/fixed/SpendingLimit.rules).

## Addresses, tables and events

[Token.lean](../examples/fixed/Token.lean) stores balances in `Nat[address]` and allowances in `Nat[address, address]`. The constructor allocates the initial supply to the deployer with `singleBalance msg.sender initial`. All other balances and allowances start at zero. The invariant `sumsTo s.balances s.supply` equates the sum of balances with the supply.

```lean
  external transferFrom(owner : address, dst : address, n : uint256) : bool =>
    update s { balances[owner] -= n, balances[dst] += n, limits[owner, msg.sender] -= n unless max }
    emit Transfer(owner, dst, n)
```

`msg.sender` identifies the immediate caller of this frame. Each nested call has its own sender. In `transfer` the sender owns the debited account. In `transferFrom` the sender spends the owner's allowance. When `owner = dst`, the owner must still have sufficient funds and the balance stays unchanged. Finite allowances decrease. The `unless max` clause preserves an allowance of `2^256 - 1`. The `: bool` form returns `true` on success. The declaration `event Transfer(indexed address, indexed address, uint256)` specifies the topics and data for `emit`.

Check `LP.Separate` for the pairs used in the allowance table. Distinct pairs must occupy distinct slots. A separation check for the keys used in a particular history covers only those keys.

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
  state token, last : Nat
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view stored() : uint256 => s.last
  view balance() : uint256 => readFrom s.token Asset.balanceOf(msg.self)
  external collect(n : uint256) => do
    requireTrue s.token Asset.transferFrom(msg.sender, msg.self, n)
    update s { last = n }
}
```

`readFrom` performs a static call. The expression `msg.self` refers to the collection contract. Before updating `last`, `requireTrue` checks that `transferFrom` returns `true`. The token sees the collection contract as its caller, so the user must approve that contract.

There are three ways to reason about an external contract.

1. **Interface** specifies the request and the response format. An arbitrary token could return `true` without moving any funds.
2. **Assumption** lets you rely on an explicit property of a successful single-word `view` response. See [Assumed.lean](../Hence/DSL/Fixed/Assumed.lean). The conclusion depends on that assumption.
3. **Verified bytecode** can be linked to the caller with `link-roles --peer` or a project. [Pool.json](../examples/fixed/Pool.json) names the [SharePool](../examples/fixed/SharePool.lean) client and its providers. Check the report for code at each address, the request scope and the history assumptions. The `--token` flag selects the specialized `Token.code` model. Use `--peer` to link a `Token.lean` package.

A fully guarded Fixed contract rejects reentrant calls, including `view` calls, while the lock is held. The `--direct-entry` optimization is available for proven local methods with no external calls. An ABI check alone gives no safety guarantee for arbitrary callbacks or flash loans.

For eligible `requireTrue` calls the compiler can [publish the completed update](reentrancy.md) before the external call. The callee can read the new state and perform a nested transition. Check that your protocol allows this order. A failed call restores the journal at entry. The [flash loan example](flash-policy.md) permits a single callback during a named phase.

## The Auto DSL

[Count.hence](../examples/auto/Count.hence) defines the same counter in a standalone file. Refer to fields by name, declare getters with `external view` and specify the range of `total` with `uint256`.

```text
contract Count {
  state total: uint256

  external view count() = total
  external increase(n: Nat) { total += n }
}
```

```sh
python3 scripts/hence.py build examples/auto/Count.hence .work/CountAuto --engine auto
python3 scripts/hence.py verify examples/auto/Count.hence .work/CountAuto --engine auto
```

In [FixedUnits.hence](../examples/auto/FixedUnits.hence), `entity Wallet(owner: address) { units: Nat }` declares a family of accounts. The expression `Wallet(msg.sender)` selects the caller's account. The ABI encodes `to: Wallet` as an address. After a debit, the `sum(Wallet.units)` invariant determines `to.units = ?`. Auto checks these local operations. See the CLI reference for profiles that support interface calls.

## DSL.Service and Exchange

[Exchange.hence](../examples/historical/Exchange.hence) describes pricing and relationships with other contracts. The pool inherits share accounting from [LiquidityToken.hence](../examples/historical/LiquidityToken.hence). In [ExchangeActions.hence](../examples/historical/ExchangeActions.hence), the ETH receiver and an ABI method share an internal `transition`.

```text
  transition ethInput(minTokens: Nat, deadline: Nat, recipient: address) {
    require deadline >= block.timestamp && msg.value > 0 && minTokens > 0
    let reserve: Nat = call token.balanceOf(self)
    let eth = self.balance - msg.value
    let tokens = inputPrice(eth, reserve, msg.value)
    require tokens >= minTokens
    require call token.transfer(recipient, tokens)
    emit TokenPurchase(msg.sender, msg.value, tokens)
    return tokens
  }

  receive() {
    ethInput(1, block.timestamp, msg.sender)
  }
  external payable ethToTokenSwapInput(minTokens: Nat, deadline: Nat) =
    ethInput(minTokens, deadline, msg.sender)
```

At entry, `self.balance` already includes the payment. Subtract `msg.value` to recover the previous reserve. Use `call` to query the linked contract and `require call` to require success. The `receive()` entry handles empty calldata. The `payable` modifier allows an ETH payment. The adjacent `ethOutput` transition returns change with `send`.

```sh
python3 scripts/hence.py build examples/historical .work/MarketSlices --engine market-slices --trust native
python3 scripts/hence.py verify examples/historical .work/MarketSlices --engine market-slices --trust native
```

The `market-slices` profile supports edits within recognized Exchange patterns. Coverage is **partial**. The [finite history theorem](../Hence/Market/Universal.lean) has premises about code, initial state, participants and funds. The storage representation depends on separation of the affected keys. See `coverage.networks` for the exact conditions. A `--replay` run checks one history. [ThreePool](../examples/historical/ThreePool.md) has its own models and assumptions.

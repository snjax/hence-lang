# Calling a token

A user calls `collect(50)` after approving the collection contract. The user is the caller of `collect`. The token sees the collection contract as the caller of `transferFrom`. Mixing up the two addresses spends the wrong allowance.

The **Fixed** profile accepts a plain `.hence` file for the account book below. The later examples use embedded Lean. Only load trusted Lean sources, which can execute code even during verification.

## Building the token from a specification

[Token.hence](../examples/fixed/Token.hence) declares the six ERC-20 methods, the two events and a constructor that issues the initial supply to its caller. The compiler recognizes the shape of each transition after resolving the bindings. Names and source order determine the ABI. The checks follow the declared effects.

```sh
hence build examples/fixed/Token.hence .work/token --trust native
hence verify examples/fixed/Token.hence .work/token --trust native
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

To return a typed error, declare the errors alongside the events. Put the balance check first in `move` so both transfer methods use it. Check the permission in `transferFrom` before calling `move`.

```hence
error InsufficientBalance(address, UInt, UInt)
error InsufficientAllowance(address, UInt, UInt)
```

```hence
require amount <= src.balance else InsufficientBalance(src, src.balance, amount)
```

```hence
require amount <= limit(owner, spender) else InsufficientAllowance(spender, limit(owner, spender), amount)
move(owner, to, amount)
```

If both checks fail, this version returns `InsufficientAllowance`. To give `InsufficientBalance` priority, move its check out of `move` and into each caller. In `transferFrom`, put it above the permission check. Explicit checks run in source order before implicit solvency checks. Omitting a check keeps the underlying debit safe. Failed transfers commit no writes or logs.

Fixed checks the ABI first and then blocks static entry to writers. A `STATICCALL` to a writer fails with empty data before any typed check, even for a transfer of zero. Getters remain available. This ordering is specific to Fixed. The general interpreter checks the static flag on the first attempted effect, so an earlier typed check can fail first there. The [end-to-end test](../scripts/test_source_book.py) exercises nested static calls on Cancun and checks both orders of typed errors in ordinary calls.

Verification regenerates the Lean target from the exact file bytes. Even a renamed local requires a new package. Lean checks the parser result in the kernel and compares the generated interface with the parsed constructor inputs, method signatures, mutability, event fields, indexed flags and error declarations. The [admission proof](../Hence/IR/Auto/SourceBook.lean) covers every argument list and static flag for each unlocked local call. Both entry checks agree on invalid ABI data, static rejection and when to run the method. Lean checks each generated endpoint against the [account book semantics](../Hence/DSL/Fixed/Source.lean) by definitional equality.

This specialized interpretation of the source is part of the trust boundary. A [differential test](../tests/SourceBook.lean) compares the parsed rules under the Fixed static policy with the generated endpoints on a finite sample. Universal equivalence with the general relational interpreter remains open. The certificate records native assumptions in `trust.json`. For call histories, `assumptions.json` specifies the required coverage of accessed pairs and separation of their storage keys.

### Proving conservation before choosing an implementation

```sh
hence prove examples/fixed/Token.hence --conserves-supply --out Supply.lean
```

For each valid constructor amount `n`, the proof establishes successful initialization. After any finite history of calls, both the supply and the sum of the balances still equal `n`. This excludes a method that quietly mints matching amounts of supply and balance while preserving the equality between them. The sum covers **all** addresses, including those receiving their first transfer. A call that reverts leaves the previous state in the history.

Lean checks the exact source bytes and every endpoint of the parsed account book. The proof works with either allowance policy and with typed errors. It needs no EVM image or storage assumptions. It uses the specialized [account book interpretation](../Hence/DSL/Fixed/Source.lean). The separate build and verification steps above check deployment and execution under the reported storage assumptions.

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

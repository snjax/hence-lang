# Language guide

Start with a `.hence` file and the Auto profile for local state. Use [Fixed](fixed.md) for external calls. Fixed contracts live in Lean files and have a different syntax. The examples below use Auto.

## State and values

```hence
state free, reserved, fees: Nat
constructor() { free = 10000 }
invariant free + reserved + fees == 10000
```

A `Nat` is a nonnegative integer. Uninitialized balances start at zero. The constructor runs once. The invariant must hold after deployment and after every successful change. A computed result must fit its chosen representation. A subtraction that needs more units than are available cannot wrap around to a large balance.

## Updates

| Write | Meaning |
|---|---|
| `let u = Wallet(msg.sender)` | Give the current caller's account a local name. |
| `reserved += amount` | Increase the balance by exactly this much. |
| `free -= amount + fee` | Debit both amounts. Insufficient funds cause a revert. |
| `admin = next` | Replace the administrator. |
| `fees = ?` | Infer the resulting balance from the invariant. |
| `owed = ? { exact <= owed * scale && owed * scale < exact + scale }` | Constrain the result directly, here to the smallest integer that covers the exact value. |

Think of the updates as constraints on one transition. The compiler chooses the storage layout and instruction order. In [Allocation](index.md) it can omit a slot. In a [self-transfer](transfers.md) two names can refer to the same wallet. Fields outside the declared changes must keep their values.

The alpha recognizes specific forms of constraints. If it cannot derive a supported implementation, the build can fail even when your equations have a mathematical solution.

## Transition invariants

A state invariant checks one state. A transition invariant relates the state at entry to the state after a successful call. For a pool with reserves `x`, `y` and share supply `s`, write

```hence
invariant 0 < x
invariant 0 < s
invariant nondecreasing
  ratio(x * y, s * s) error(y) < 1
```

The last invariant protects the exact fraction `xy / s²`. A method that changes X or the supply must specify `y = ?`. Hence chooses the smallest integer reserve that preserves the fraction. An exact result cannot be rounded up again. A read or an update to an unrelated field leaves the fraction unchanged. The constructor establishes the initial reference value.

Auto supports one such invariant on a local scalar contract. The numerator is a positive factor times the unknown. The factor and denominator can be products of positive constants and fields with explicit positivity invariants. Each updated field gets one unconditional write. If a literal or constant upper bound `y <= cap` leaves no solution, the call reverts. See [minting shares](pool.md#minting-shares) for the full example and the two inequalities checked by Lean.

## Caller and ABI

The [Guardian](../examples/auto/Guardian.hence) contract hands ownership to a new address. The constructor accepts the initial owner explicitly. Subsequent calls check the immediate sender of the current EVM frame.

```hence
contract Guardian {
  state admin: address
  event Reassigned(indexed address, indexed address)
  error Unauthorized(address)

  constructor(initial: address) { admin = initial }

  external view owner() = admin

  external nominate(next: address) {
    require msg.sender == admin else Unauthorized(msg.sender)
    require next != zero
    admin = next
    emit Reassigned(admin, next)
  }
}
```

If Alice owns the contract and Bob calls `nominate(Carol)`, the error is `Unauthorized(Bob)`. If Alice calls through a router, `msg.sender` is the router. Alice must call directly or grant ownership to the router first.

- `external` exposes a function. The only argument in `nominate(address)` is the next owner.
- `external view` reads state. `owner()` returns an ABI address.
- `require ... else` selects a typed error. The second guard has no error and reverts with empty data.
- `indexed` places an event argument in a log topic. A reverted call leaves no event.

```sh
bin/hence explain examples/auto/Guardian.hence --engine auto
```

## Numeric boundaries

Use `Nat` in the model and inspect `abi.json` for the encoded types. In [ExactOut](amm.md#exactout-in-hence) both inputs are ABI `uint256` values. Two guards bound them to 112 bits each, leaving room for the product and the rounding adjustment. The proof must still cover rejection outside that range.

For a result that needs division, state the whole acceptable interval. A one-sided lower bound leaves the compiler free to charge too much. See the [swap pricing example](pool.md#swaps-at-fixed-supply).

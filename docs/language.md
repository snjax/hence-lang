# Language guide

Start with a `.hence` file and the Auto profile for local state. Use [Fixed](fixed.md) for external calls. Fixed contracts live in Lean files and have a different syntax. The examples below use Auto.

## State and values

```hence
state free, reserved, fees: UInt
constructor() { free = 10000 }
invariant free + reserved + fees == 10000
```

A `UInt` is a mathematical nonnegative integer. Its arithmetic never wraps. At the ABI boundary it maps to `uint256`. The older DSL spelling `Nat` remains a compatibility alias with the same arithmetic rules. For Lean functions used by Fixed contracts see [importing Lean helpers](fixed.md#importing-lean-helpers).

Uninitialized balances start at zero. The constructor runs once. The invariant must hold after deployment and after every successful change. A computed result must fit its chosen representation.

`a - b` requires `b ≤ a`. Integer division `a / b` requires `b > 0` and rounds down. Both `3 - 3` and `3 / 4` yield zero. Neither `3 - 5` nor `3 / 0` has a value. Even `0 * (3 - 5)` is undefined.

An undefined calculation in a view or an update reverts the call. An undefined invariant fails the specification. The compiler must prove the invariant holds on deployment and after every successful transition. You can still use `require` to choose a specific error.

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

A contract invariant holds after deployment and each successful call. A method invariant constrains the result of a single action. For an [exact-output conversion](amm.md#exactout-in-hence), the result must cover the full payout at the stated rate.

```hence
external quote(amountOut: UInt, rate: UInt)
  where fits(uint112, amountOut, rate)
     && rate > 0
{
  invariant scaledOut * WAD >= amountOut * rate
  minimize scaledOut
}
```

`where` restricts the inputs at entry. Invalid inputs revert. `scaledOut` denotes the final value of the field. The right-hand side uses the arguments of the current call. With `WAD = 10^18`, the two lines inside the method select the least integer covering the scaled payout. This gives both bounds without prescribing any division instructions.

Auto supports this method form for one writable `UInt` field multiplied by a positive constant or a `UInt` argument. A zero scale reverts, even when the target is zero. The lower bound must be independent of that field. Changing the chosen field or dropping the bound is a source error. See [redeeming shares](incidents.md#hundred-finance) for a variable scale.

### Preserving a fraction

A transition invariant can also compare a quantity across a call. In a constant product pool with reserves `x`, `y` and share supply `s`, write

```hence
invariant nondecreasing(x * y / s^2)

external mint(dx: UInt, m: UInt)
  where dx * s <= x * m
{
  x += dx
  s += m
  minimize y
}
```

The outer fraction in `nondecreasing` is exact. Lean checks it by cross multiplication. Ordinary `UInt` division still rounds down. The constructor sets the initial reference value. Each successful mint preserves at least the entry value of the fraction. `minimize y` selects the smallest admissible final reserve. The updates are simultaneous.

Auto supports one such fraction on a local scalar contract. Numerator and denominator are products of positive constants and fields with explicit positivity invariants. The minimized field must be a single factor of the numerator. Each updated field gets one unconditional write. A read or an update to an unrelated field leaves the fraction unchanged. If no integer fits the declared cap, the mint reverts. See [minting shares](pool.md#minting-shares) for the full example.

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

Use `UInt` in the model and inspect `abi.json` for the encoded types. In [ExactOut](amm.md#exactout-in-hence) both inputs are ABI `uint256` values. The domain bounds them to 112 bits each, leaving room for the product and the rounding adjustment. The proof must still cover rejection outside that range.

For a result that needs division, state the whole acceptable interval. A one-sided lower bound leaves the compiler free to charge too much. See the [swap pricing example](pool.md#swaps-at-fixed-supply).

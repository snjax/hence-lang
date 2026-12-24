# Language guide

Write a machine-readable whitepaper for your protocol. Define the state, public interface and rules for each action. Lean can prove [economic properties](no-arbitrage.md) from these rules before you compile anything.

An AI agent can generate and optimize the implementation. The verifier checks the resulting bytes against the same specification. A new build can reuse the economic proofs as long as it meets the same assumptions and preserves the observations they rely on.

**This guide is about the profiles of alpha.3.** Their commands need `--engine alpha` or the name of a profile. Without it, `hence` uses Core, which has a [language](core-language.md) of its own.

Start with a `.hence` file and the Auto profile for local state. Use [Fixed](fixed.md) for external calls. Its general interface embeds contracts in Lean. The [account book](fixed.md#building-the-token-from-a-specification) also accepts a `.hence` specification. The examples below use Auto.

## State and values

```hence
state free, reserved, fees: UInt
constructor() { free = 10000 }
invariant free + reserved + fees == 10000
```

A `UInt` is a nonnegative integer with no upper bound. Its arithmetic never wraps. The default ABI encoding is `uint256`. The older DSL spelling `Nat` remains a compatibility alias with the same arithmetic rules. For Lean functions used by Fixed contracts see [importing Lean helpers](fixed.md#importing-lean-helpers).

Uninitialized balances start at zero. The constructor runs once. The invariant must hold after deployment and after every successful change. The compiler must prove that the chosen storage representation can hold every required result.

If a build fails, Auto can sometimes show a call whose result exceeds the proposed storage width. For example, adding the largest `uint256` input to a balance of one requires 257 bits. A path starting with `constructor()` shows how to reach the example under the DSL rules. If the message says reachability is unconfirmed, Lean checked the call from a state satisfying the invariants, but the bounded search found no path to that state from deployment.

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
| `burned = min ?` | Choose the smallest number of shares that covers the withdrawal. |
| `paid = max ?` | Choose the largest payout the redeemed shares can cover. |
| `owed = ? { exact <= owed * scale && owed * scale < exact + scale }` | Constrain the result directly, here to the smallest integer that covers the exact value. |

Think of the updates as constraints on one transition. The compiler chooses the storage layout and instruction order. In [Allocation](index.md) it can omit a slot. In a [self-transfer](transfers.md) two names can refer to the same wallet. Fields outside the declared changes must keep their values.

For `= ?`, write enough constraints to determine a single result. In [Allocation](../examples/auto/Allocation.hence), `free + reserved + fees == 10000` determines the missing value. If you replace `==` with `<=`, the first call to `allocate(0, 1)` leaves `free = 9999` and `reserved = 0`. Both `fees = 0` and `fees = 1` now satisfy the invariant. The Auto verifier rejects a package that picks either answer.

To reproduce the ambiguous case, edit a copy of `Allocation.hence` as above and run `hence explain Allocation.hence`. The diagnostic includes the call and the two values.

```text
Ambiguous specification. Lean confirmed two valid states after allocate(0, 1) as the first call by the deployer (0x10000).
  fees = 0 or fees = 1
```

One rounded result can determine another in the same transition. In [Rebate](../examples/auto/affine/Rebate.hence), the fee is one eleventh of the gross amount, rounded down. The rebate is one third of that fee, also rounded down. The order of the two `?` lines has no effect.

```hence
invariant fee * 11 <= gross
invariant gross < (fee + 1) * 11
invariant rebate * 3 <= fee
invariant fee < (rebate + 1) * 3

external collect(amount: UInt) {
  require amount <= 50000 - gross
  gross += amount
  rebate = ?
  fee = ?
}
```

At a gross amount of 32 the fee is 2 and the rebate is 0. One more unit raises them to 3 and 1. For these positive constant divisors Auto can reconstruct both fields from `gross` alone. The compiler combines the two divisions when their product fits one word. For larger products it keeps both divisions. The verifier checks the original bounds and uniqueness on every successful transition.

A different mistake can leave no solution. In [Sharing](../examples/auto/affine/Sharing.hence), remove the guard that requires a multiple of three. The first call to `distribute(1)` passes the remaining guards. It sets `received` to one, while the invariant requires `fee * 3 == received`. No unsigned integer fee works.

```text
Impossible transition. Lean confirmed that distribute(1) passes its guards as the first call by the deployer (0x10000).
  received = 1
No final state satisfies the updates and invariants. Check the accounting equations and rounding rules.
```

Auto looks for both problems before displaying a plan in `hence explain` and after a failed `hence build`. Lean rechecks the exact source, deployment and every call in the displayed path. For ambiguity it checks both final states. For impossibility it proves that the forced field values contradict the invariants for every final state.

The search starts with small arguments and values near the initial reserves. A withdrawal may need an earlier deposit. For small contracts with only unsigned scalar state and no transient lock, Auto also tries one successful setup call and displays the whole path, such as `constructor() → book(1) → release(1)`. This extra search covers up to eight fields and eight methods, with at most 48 setup attempts and three distinct new states.

Both searches handle up to two implicit scalar fields per call, up to four inputs, a no-argument constructor, no peer replies and sources up to 4096 bytes. If the search times out or fails to prove a problem, the normal plan or compiler error stands.

The build can also fail if the prover cannot establish [uniqueness](conformance.md#unique-results) or the compiler cannot implement the equations. A failed proof alone does not establish that two results are possible.

## Transition invariants

A contract invariant holds after deployment and each successful call. A method invariant constrains the result of a single action. For an [exact-output conversion](amm.md#exactout-in-hence), the result must cover the full payout at the stated rate.

```hence
external quote(amountOut: UInt@uint256, rate: UInt@uint256)
  where rate > 0
{
  invariant scaledOut * WAD >= amountOut * rate
  scaledOut = min ?
}
```

`where` restricts the inputs at entry. Invalid inputs revert. `scaledOut` denotes the final value of the field. The right-hand side uses the arguments of the current call. With `WAD = 10^18`, the two lines inside the method select the least integer covering the scaled payout. This gives both bounds without prescribing any division instructions.

The direction depends on what the caller fixes. [ShareBurn](incidents.md#hundred-finance) fixes the withdrawal and asks for the fewest shares to burn. [Redemption](../examples/auto/curves/Redemption.hence) fixes the number of shares and asks for the largest payout.

```hence
external redeem(units: UInt, assets: UInt, shares: UInt)
  where units <= shares
{
  invariant paid * shares <= units * assets
  paid = max ?
}
```

If the pool holds 999 assets against two shares, one share pays 499. Paying 500 would break the invariant. Paying 498 would satisfy the inequality but violate `max ?`. With 1,000 assets the payout is exactly 500.

| Method invariant | Assignment | What Lean checks |
| --- | --- | --- |
| `z * d >= n` | `z = min ?` | `n <= z * d < n + d` |
| `z * d <= n` | `z = max ?` | `z * d <= n < z * d + d` |

Auto supports one writable `UInt` field `z` multiplied by a positive constant or a `UInt` input `d`. A zero input scale reverts, even when the target is zero. The target `n` must be independent of `z`. Put the assignment immediately after the invariant. The parser rejects a missing bound or a choice in the wrong direction.

### Local choices and curves

Use `let` when a choice is needed only during a call. In [the three-token pool](no-arbitrage.md#one-curve-six-swaps), the same liquidity function prices all six trades.

```hence
let d = min ? { d >= liquidity(x, y, z) }
let dy = max ? { dy > 0 && liquidity(x+dx, y-dy, z) >= d }
```

Each choice binds a read-only `UInt`. Later choices can refer to it. A scaled minimum rounds up. A maximum can combine positive scales and fixed charges, as in `let paid = max ? { paid * unitOut + fee <= dy }`. A zero scale, an undefined operand or an empty feasible set reverts. Unsupported constraints fail during translation.

Two charges can depend on the same quantity. This quote buys as many units as the budget covers, including a fee per unit.

```hence
external quote(base: UInt, fee: UInt, budget: UInt) {
  let units = max ? { units*base + units*fee <= budget }
  return units
}
```

With a base price of 5, a fee of 2 and a budget of 20, the quote returns 2. For a minimum that covers a target of 20, `let units = min ? { units*base + units*fee >= target }` gives 3. Either rate can be zero. Their sum must be positive even for a zero target or an unused choice.

Auto handles two full-width input rates and a one-word budget or target. When the sum reaches `2^256`, no positive purchase fits the budget. One unit covers any positive target. These results also hold when the intermediate sum exceeds the ABI width. More general sums can parse and still fail during compilation.

A caller can cap a rounded payment. In a vault with 3 assets and 2 shares, minting one share costs 2 assets. A limit of 1 makes the call revert with both balances unchanged. Put the limit after the minimum so the price is independent of the caller's budget.

```hence
let due = min ? { due * issued >= n * assets }
require due <= limit && due <= cap - assets
issued += n
assets += due
```

This formula requires an existing share supply. Define a separate initial price if the vault can start with no shares.

The source parser recognizes implicit curves of the form `a*d*w + d^k == b*sum*w`. Here `w` is a positive integer multiple of the product of all reserves, `sum` adds those reserves in declaration order, `0 < a < b <= 2*a` and `k` is 2, 3 or 4. For a maximum, exactly one reserve has the form `y-dy`. The Stable backend supports [changing the curve coefficients and fee rules](../examples/pools/projects/Guide.md#changing-the-economics-of-stable) in [FullStable.hence](../examples/pools/projects/FullStable.hence). It specializes the implementation and proofs to those values. Other equation shapes can parse successfully and still fail preflight.

### Preserving a fraction

A transition invariant can also compare a quantity across a call. In a constant product pool with reserves `x`, `y` and share supply `s`, write

```hence
invariant nondecreasing(x * y / s^2)

external mint(dx: UInt, m: UInt)
  where dx * s <= x * m
{
  x += dx
  s += m
  y = min ?
}
```

The outer fraction in `nondecreasing` is exact. Lean checks it by cross multiplication. Ordinary `UInt` division still rounds down. The constructor sets the initial reference value. Each successful mint preserves at least the entry value of the fraction. `y = min ?` selects the smallest admissible final reserve. The updates are simultaneous.

Auto supports one such fraction on a local scalar contract. Numerator and denominator are products of positive constants and fields with explicit positivity invariants. The chosen field must be a single factor of the numerator. This form supplies a lower bound, so only `= min ?` is available. Each updated field gets one unconditional write. A read or an update to an unrelated field leaves the fraction unchanged. If no integer fits the declared cap, the mint reverts. See [minting shares](pool.md#minting-shares) for the full example.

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
hence explain examples/auto/Guardian.hence --engine auto
```

### A fixed set of counterparties

[CreditLines](../examples/auto/CreditLines.hence) gives each borrower a separate limit for each admitted lender. The borrower decides how much a lender can draw. A draw uses the caller's own limit.

```hence
const prime = 0x70997970c51812dc3a010c7d01b50e0d17dc79c8
const reserve = 0x3c44cdddb6a900fa2b585dd299e03d12fa4293bc
entity Borrower(owner: address) { limit[prime, reserve]: UInt }

external authorize(lender: address, amount: UInt) {
  let borrower = Borrower(msg.sender)
  borrower.limit[lender] = amount
}

external draw(borrower: Borrower, amount: UInt) {
  borrower.limit[msg.sender] -= amount
}

external view primeLimit(borrower: Borrower) = borrower.limit[prime]
```

If Alice grants Prime 19 units and Reserve 7, a draw of 13 by Prime leaves 6 and 7. A third address cannot draw even zero. An attempt to grant it a limit also reverts with empty data.

The list admits one to eight distinct address constants. Write each address as `0x` followed by 40 hexadecimal digits. Assignments can select a column by address at runtime. Expressions including getters currently require a named constant. Using an undeclared column fails at build time.

The compiler stores each column as a separate field. Its proof covers every borrower address, including a borrower that is also a lender. Use this form when the protocol fixes the counterparties. An open spender list, such as ERC-20 allowances, has different semantics.

### A relation between arbitrary addresses

Use a `relation` when either counterparty can be any account. Both keys have an entity type. Each method exposes the inputs in its signature. `msg.sender` comes from the current call.

```hence
entity Member(owner: address) { available: UInt }
relation quota(Member, Member): UInt

external view remaining(grantor: Member, delegate: Member) = quota(grantor, delegate)

external authorize(limit: UInt, delegate: Member) {
  let me = Member(msg.sender)
  quota(me, delegate) = limit
  return true
}
```

If Alice calls `authorize(19, Bob)`, the entry for Alice and Bob becomes 19. The entry for Bob and Alice stays zero unless Bob has already changed it. Alice may also authorize herself. All untouched pairs and the `available` field retain their values.

To spend a grant, write `quota(grantor, me) -= amount`. A debit must be covered by the grant at entry. A protocol can explicitly exempt the largest representable grant from debits, as in ERC-20 implementations that support infinite approval.

```hence
external draw(grantor: Member, amount: UInt) {
  let me = Member(msg.sender)
  if quota(grantor, me) != 2^256 - 1 {
    quota(grantor, me) -= amount
  }
  return true
}
```

The [complete contract](../examples/auto/Limits.hence) includes both spending policies, revocation and a caller-specific getter. The [indexed storage profile](../scripts/hence.md#indexed-auto-bytecode) proves that distinct address pairs cannot overwrite each other and specifies what happens if storage runs out of IDs.

[Token](../examples/fixed/Token.hence) combines a relation with `invariant sum(Account.balance) = supply`. Its `transferFrom` debits an allowance and moves the same number of tokens in one transition. When the owner is also the recipient, the allowance still decreases unless it is unlimited. If either check fails, both balances and the allowance stay unchanged. Use `--engine auto` to check this source with indexed storage.

## Numeric boundaries

Use `where` for protocol rules such as a positive exchange rate. The ABI describes how a caller supplies each value. An annotation on an external input leaves arithmetic and invariants unchanged.

| External input | ABI type | Value in the model |
| --- | --- | --- |
| `x: UInt` or `x: UInt@uint256` | `uint256` | The supplied word |
| `x: UInt@{uint256, uint256}` | `(uint256,uint256)` | `high * 2^256 + low` |

[WideBid.hence](../examples/auto/WideBid.hence) compares two amounts. Each argument occupies two consecutive calldata words, most significant first.

```hence
external quote(amountOut: UInt@{uint256, uint256}, rate: UInt@{uint256, uint256})
  where rate > 0 && amountOut <= rate
{
  accepted = amountOut
}
```

The canonical signature is `quote((uint256,uint256),(uint256,uint256))`. In `abi.json` each input is a static tuple with two components. For example, `[1, 0]` represents `2^256`, which exceeds every value encoded as `[0, low]`. A short request reverts. Extra bytes after the last word have no effect.

You can write `invariant accepted < 2^512` or use the equivalent decimal constant. Auto limits the size of a folded constant to 20,480 bits to bound compilation work. The arithmetic in the invariant has no such limit.

In [ExactOut](amm.md#exactout-in-hence) two one-word arguments can produce a two-word result. In [ShareBurn](incidents.md#hundred-finance) a two-word product leads to a one-word result. Lean checks both the arithmetic and the storage mapping. Reading a value through a one-word return type reverts if it cannot fit.

Auto currently supports up to seven input words, including static pairs. Pair annotations apply to external inputs only. The compiler can assign a pair and compare it with another pair or a stored value using `<`, `<=`, `>` and `>=`. For two one-word factors it can store the full product or round the quotient up for `min ?` and down for `max ?`. Other operations, such as multiplying two 512-bit inputs, can fail to compile. A failed proof prevents publication.

For a result that needs division, a lower bound alone allows overcharging and can leave `= ?` ambiguous. Use `= min ?` for the least admissible charge or give both bounds explicitly. See the [swap pricing example](pool.md#swaps-at-fixed-supply).

# Core language

**Pending.** This page describes the source language of the [beta engine](beta.md). In development the engine has verified two small contracts, a [set of limits](../examples/auto/Limits.hence) and a [token](../examples/fixed/Token.hence). It is not released. For alpha.3, use the [language guide](language.md).

A `.hence` file states what a contract does, as mathematics. It says nothing about storage slots, word sizes, loops or how a formula is computed. The compiler finds an implementation, and the verifier proves that the bytecode does what the file says.

## A complete contract

Buyers deposit a token and take it back.

```hence
contract Escrow {
  interface ERC20 {
    transfer(to: address, amount: UInt): bool?
    transferFrom(from: address, to: address, amount: UInt): bool?
  }
  endpoint Asset using ERC20

  entity Buyer(owner: address) { deposit: UInt }
  state asset: Asset
  state held: UInt
  invariant sum(Buyer.deposit) = held
  // The escrow accepts at most 10^30 units.
  invariant held <= 10^30

  event Paid(address, UInt)
  error NotEnough(UInt)

  constructor(token: Asset) { asset = token }

  external pay(amount: UInt) {
    let me = Buyer(msg.sender)
    require call asset.transferFrom(msg.sender, self, amount)
    me.deposit += amount
    held = ?
    emit Paid(msg.sender, amount)
  }

  external withdraw(amount: UInt) {
    let me = Buyer(msg.sender)
    require amount <= me.deposit else NotEnough(me.deposit)
    require call asset.transfer(msg.sender, amount)
    me.deposit -= amount
    held = ?
  }

  external view depositOf(buyer: Buyer) = buyer.deposit
}
```

Put each field of an `entity` on its own line if there are several. A file can hold several contracts. The last one is the contract being built. It can create the others with `create Name(...)`. `import "Token.hence"` at the top of a file makes the contracts of another file available. The path is relative to the file with the import. A contract that you create has to be valid too. With `extends Name` it takes over everything another contract declares, including the constructor, and `except (a, b)` leaves some names out. If both declare a constructor, the source is rejected. Comments start with `//`.

## Values

| Type | Values |
| --- | --- |
| `UInt` | Any natural number. Arithmetic is exact and never wraps |
| `uint8` … `uint256` | Numbers below the limit. Use them where the limit is part of the protocol |
| `address`, `bool`, `bytes32`, `String[n]` | As in the ABI. `n` is the greatest length in bytes |
| `enum Side { buy, sell }` | A finite set |
| `UInt[Side]` | One value for each member of a finite set |

* `a - b` needs `b <= a`, and `a / b` rounds down and needs `b > 0`. Otherwise the expression has no value and the call reverts.
* A `UInt` travels as `uint256`. A result that does not fit reverts. The [`abi` section](#external-signatures) changes the external type.
* If a `UInt` in the state can grow without limit, the build fails and shows how. Then declare the limit that the protocol wants as an `invariant`, and `require` it where the number grows. For a field of type `uint256`, a change above the limit reverts.
* Conditions use `==`, `!=`, `<`, `<=`, `>`, `>=`, `!`, `&&` and `||`. A value can depend on one: `if c then a else b`.
* `msg.sender`, `self` (this contract), `zero` (the zero address) and `block.timestamp` can be used in every method.
* `const`, `function` and `enum` give names to values and formulas. `sum k in Side { x[k] }` and `product k in Side { x[k] }` run over a finite set. Nothing runs over all accounts, except `sum` in an invariant.

## State

* `state a, b: UInt` declares fields. All state is zero before the constructor runs.
* `entity Buyer(owner: address) { deposit: UInt }` gives every address its own record. `Buyer(msg.sender)` names one. An address `a` is not a record, so write `Buyer(a).deposit`. A record can be used as an address without conversion.
* `relation limit(Buyer, Buyer): UInt` stores a value for each pair. More keys are allowed, and `{ ... }` declares several fields.

An `invariant` holds after the constructor and after every successful call:

| Form | Meaning |
| --- | --- |
| `invariant a + b <= 100` | A condition on the fields |
| `invariant sum(Buyer.deposit) = held` | The total over all accounts |
| `invariant each b: Buyer, b.deposit <= 100` | A condition for every account |
| `invariant each k in Side { x[k] <= 100 }` | A condition for every member of a finite set. After `each b: Buyer,` it covers every member for every account |
| `invariant nondecreasing(assets / shares)` | The exact fraction never falls |

If a call could break an invariant, the build fails. An invariant never makes a call revert by itself, unless it determines an unknown as described below.

## Methods

All changes in a method happen at the same time, at the end. **Every expression reads the state from before the call**, even after an assignment. The only exception is a call with `during`, described [below](#calls-to-other-contracts). A failure undoes everything.

| Statement | Meaning |
| --- | --- |
| `let x = a * b` | Name a value |
| `require c`, `require c else Error(x)`, `require c else "text"` | Revert unless the condition holds |
| `x = v`, `x += v`, `x -= v` | Change a field. Several credits and debits of one field add up. All debits together must be covered by the old value. An assignment excludes any other change of that field |
| `if c { ... } else { ... }` | Choose a branch |
| `each k in Side { ... }` | Repeat for every member of a finite set |
| `let xs = each k in Side { ... return e }` | Compute one value for each member |
| `emit Paid(a, n)`, `return v` | Log an event, return a value. `return (a, b)` returns several |

`external name(...)` can change state and `external view name(...)` cannot. A short form is `external view total() = a + b`. `external payable name(...)` accepts ether, read as `msg.value`, and `receive() { ... }` handles a plain transfer. A condition after `where` rejects requests outside the domain of the method. `transition name(...)` is a part shared by several methods. Declare it before the methods that use it.

## Unknown values

State which value you want, not how to find it.

```hence
contract Quotes {
  curve root(a: UInt) = r { r^2 == a }

  external view units(budget: UInt, price: UInt) {
    let n = max ? { n * price <= budget }
    return n
  }

  external view side(area: UInt) {
    let s = min ? { root(area) <= s }
    return s
  }
}
```

* `let n = max ? { ... }` is the greatest number that satisfies the condition, and `min ?` the least. Here `side(10)` is 4. If there is no such number, as for a zero price, the call reverts. State the condition without a rounded division where you can, such as `n * price <= budget` instead of `n <= budget / price`. The compiler solves this form directly.
* `field = ?` is the only value that the invariants allow. If there is none, the call reverts. In the escrow, a payment above the limit fails this way. `field = min ?` takes the least. An `invariant` line inside the method adds a condition for this choice. If several values are possible and you did not say which one, the build fails.
* `curve` defines a value by an equation whose left side grows with that value. Compare the curve with a number: `root(area) <= s` means that `s` has reached the curve.

## Calls to other contracts

`call asset.transfer(to, n)` calls a method of an `interface`, and `value n` after it sends ether along. Mark methods that change nothing with `view`. The call reverts if the other contract reverts or returns malformed data, or if the address has no code. The compiler does not check for missing code yet. `require call` also needs the result `true`. With the return type `bool?`, empty return data counts as `true`, as for some older tokens.

An `endpoint` says what is known about the other contract:

* `endpoint Asset using ERC20`: only the ABI. The contract may do anything, including calling back.
* `endpoint Asset using ERC20 assumed Name` and `certified Name`: a stated behavior or a verified package. The rules for these two forms are not final.

While a call is running, every entry to your contract reverts, views included. To allow some, name them: `call receiver.onLoan(n) during (repay)`. The changes made so far are then stored before the call, and `repay` works with them. After such a call, expressions read the state that it left.

`send(to, n)` pays ether. `self.balance` is the balance at entry, including `msg.value`.

## External signatures

The types of the protocol give every method and event an external signature. Numbers and members of a finite set travel as `uint256`. The first three addresses of an event are indexed. To match an interface that already exists, write the difference in an `abi` section at the end of the contract:

```hence
contract Trades {
  enum Coin { DAI, USDC, USDT }
  state sold: UInt[Coin]
  invariant each k in Coin { sold[k] <= 10^30 }
  event Trade(address, Coin, UInt)

  external sell(i: Coin, amount: UInt) {
    require sold[i] + amount <= 10^30
    sold[i] += amount
    emit Trade(msg.sender, i, amount)
  }
  external view decimals() = 18

  abi {
    sell(int128, uint256)
    decimals(): uint8
    event Trade(indexed address, int128, uint256)
  }
}
```

A line names a method, `constructor`, an event or a method `Name.method` of an interface, with the type of every value. For an event it also decides which values are indexed. A number of type `(uint256, uint256)` uses two words, the high one first.

## When a call reverts

A call reverts only for a reason that the source implies: a false `require`, a debit that is not covered, an expression without a value, an unknown without a solution, a result that does not fit its type, malformed calldata, unexpected ether, a change inside a static call, a denied reentry or a failed external call. It also reverts when the caller provides too little gas. `hence explain` will list the conditions of every method.

Every method also needs a proved gas bound below the transaction limit, 16,777,216 by default. No statement runs over all accounts, so the cost of a call cannot grow with their number.

# When a call reverts

A call succeeds, or it reverts and changes nothing: no field, no log, no ether, no other contract. Every reason follows from the source, and Hence lists all of them. `hence explain` does so for a source, before anything is compiled:

```hence verified
interface ERC20 {
  transferFrom(from: address, to: address, amount: UInt): bool
}

contract Sale {
  endpoint Asset using ERC20
  entity Buyer(owner: address) { points: uint256 }
  state token: Asset
  state left, end: uint256
  error SoldOut(UInt)

  constructor(asset: Asset, amount: uint256) {
    token = asset
    left = amount
    end = now + 7 * 86400
  }

  external buy(count: UInt, price: uint128) {
    require now < end else "the sale is over"
    require count <= left else SoldOut(left)
    let bonus = count / price
    left -= count
    Buyer(caller).points += bonus
    receive count * price of token
    return bonus
  }
}
```

```text explain
buy(uint256,uint128) returns (uint256)
  can revert if
    the calldata does not match the signature
    ether is sent
    it runs inside a static call and has an effect
    another contract calls it while a call of this contract is running
    line 19: end <= now ["the sale is over"]
    line 20: left < count [SoldOut(left)]
    line 21: price == 0, so the quotient is undefined
    line 22: left at entry does not cover all debits, here count
    line 23: the new Buyer(caller).points is not below 2^256
    line 24: count * price does not fit uint256 in call transferFrom
    line 24: token.transferFrom fails or returns malformed data
    line 24: !transferFrom(…)
```

The list follows the lines of the source. If several reasons hold in one call, [another order](#the-first-reason-counts) decides which one the caller gets.

The report of a package has the same list for the bytecode. It leaves out what a proof excludes, here line 22, because `count <= left` stands above it. The theorem says that a call with enough gas reverts for no reason outside of the list.

A reason that you don't want is a hint. If no call can get there, the source often lacks a fact that you have in mind. State it as an [invariant](invariants.md), and the engine uses it. If the reason stays, the package is still correct, and the list is only longer than necessary.

Meaning: [`Cause`](../../Hence/Core/Spec/Reverts.lean) has every reason, [`Method.rows`](../../Hence/Core/Spec/Reverts.lean) collects those of a method, and [`Explained`](../../Hence/Core/Spec/Explained.lean) says that none is missing.

## All reasons

Before the first statement a call can fail for these reasons:

| The list says | Because |
| --- | --- |
| `the calldata does not match the signature` | Arguments are missing, or one does not fit its type. See [ABI](abi.md) |
| `ether is sent` | The method is not `payable` |
| `it runs inside a static call and has an effect` | Another contract calls the method from a `view` of its own |
| `another contract calls it while a call of this contract is running` | The contract is closed while it waits for another one. See [Calls to other contracts](calls.md). Existing code without a lock does not have this reason |

A call whose first four bytes belong to no method reverts too, and so does a plain payment to a contract without `receive()`. With [`receive any()`](methods.md#plain-ether) neither of them reverts.

Each statement adds its own reasons:

| The list says | Because | To avoid it |
| --- | --- | --- |
| `end <= now` | The opposite of a `require` or a `where` | |
| `a < b, so the difference is undefined` | There are no negative numbers | `require b <= a` with an error above it |
| `b == 0, so the quotient is undefined` | A quotient or a remainder by zero | `require b > 0`, or an invariant |
| `… at entry does not cover all debits` | `-=` takes more than the field had before the call | `require` with an error |
| `the new … is not below 2^256` | The value does not fit the type of the field | A limit as an invariant |
| `… does not fit uint256 in …` | A result, or a value for another contract, an event or an error, is too large for its type | A limit |
| `no greatest n satisfies …` | A search with `?` has no result. See [Unknown values](unknowns.md) | |
| `no value of … satisfies the invariants` | `x = ?` has no solution | |
| `token.transfer fails or returns malformed data` | The other contract reverts, has no code, or answers with something else than the interface says | |
| `… does not accept the ether, or there is too little of it` | `send` fails | |
| `… does not accept the ether with 2300 gas, or there is too little of it` | The same for code that names so little gas for the receiver. A contract that does more than a few steps when ether arrives, such as filling a new place in its storage, cannot take such a payment | Only in [code that exists already](calls.md#ether) |
| `… cannot be created` | The constructor of the new contract reverts | |

`when` behind a reason names the branches that lead there, as in `price == 0, so the quotient is undefined when count > 5`.

Meaning: [`Revert.condition`](../../Hence/Core/Spec/Reverts.lean) writes these sentences.

## The first reason counts

If several reasons hold, the first one decides what the caller gets:

1. The arguments and the ether.
2. The statements in the order of the text, with calls to other contracts in their places.
3. The changes of the fields. They come last, because [all of them happen at once](methods.md#all-changes-happen-at-once).

So `left -= count` with too large a `count` loses against a `require` further down. Only `during` behind a [call](calls.md) or a payment checks the changes above it at once, since they are stored before it.

An expression without a value counts where it stands. This method never gives its error, because `price - cost` has no value first:

```hence
contract Margin {
  error Loss()
  external view margin(price: UInt, cost: UInt) {
    let left = price - cost
    require price > cost else Loss()
    return left
  }
}
```

```text explain
    line 4: price < cost, so the difference is undefined
    line 5: price <= cost [Loss()]
```

Write the `require` above the `let`. The second reason of the list then covers both.

Meaning: [`Method.flow`](../../Hence/Core/Spec/Meaning.lean) goes through the statements, and [`commit`](../../Hence/Core/Spec/Meaning.lean) comes at the end.

## The data of a revert

A [`require`](methods.md#conditions) can name a reason for the caller behind `else`. In a contract that Hence compiles nothing else gives data. Code that exists already can also have [a reason for a failed call](calls.md#call-a-method).

| Statement | Data |
| --- | --- |
| `require c else NotEnough(n)` | The error with its values, declared as `error NotEnough(UInt)` |
| `require c else NoNotice()` | The four bytes of the error, declared as `error NoNotice()` |
| `require c else "text"` | `Error(string)`, as in Solidity |
| `require c`, and every other reason | None |

The parentheses belong to an error, also without values:

<!-- around: contract A {
  error NoNotice()
  state x: UInt
HERE
} -->
```hence refused part
external f() {
  require x > 0 else NoNotice
}
```

```text
Rejected  source
    line 3: expected (
```

* **A failed call to another contract gives no data,** and what that contract said is lost. So `require call token.transfer(to, n) else NotPaid()` gives `NotPaid()` if the token answers `false`, and no data if the token reverts.
* **An error whose values have no value gives no data.** The same holds if one does not fit its type.

Meaning: [`Reason.eval`](../../Hence/Core/Spec/Meaning.lean) computes the data.

## Gas

Every method has a proved bound, and `build` prints it. A call that gets less gas can fail, and this is the one reason that the list does not have.

The bound covers the code of the contract itself. The price of the transaction comes on top, and so does what other contracts use that the method calls or creates.

Every bound has to fit into one transaction, together with 40 gas for each byte of the longest arguments. The limit is 16,777,216 gas unless you [build with another one](../cli.md#build-a-package). No statement runs over all records, so the cost of a call cannot grow with their number.

Two failures take all the gas that the call got: a method that changes something is called inside a static call, or a contract creates another one at an address that is already in use. [What you have to trust](../trust.md) has the exact statement.

Meaning: [`Package.claim`](../../Hence/Core/Exec/Statement.lean) is the bound of a call, and [`Package.Acts.spent`](../../Hence/Core/Sound/Calls.lean) says that no call uses more.

## Methods with many cases

The engine proves every way through a method on its own. Two things multiply the ways:

* **Branches in a row.** Ten independent `if` make 1,024 ways. If a branch only chooses a number, write `let x = if a > 5 then 1 else 0`. This makes no further way.
* **Records that can be the same.** If a method pays into the accounts of several people, any two of them may be one person: 5 cases for three people, 52 for five, 203 for six, 4,140 for eight. A condition such as `require a != b` rules cases out.

Both numbers together make at most 1,024 cases for one method or constructor. A method with more is refused at once, and the report names the lines. Near this limit a proof can take an hour and a half on four threads, and 13 GB of memory. Let such a method handle fewer people in one call, or let each person claim on their own.

Meaning: none, this is a limit of the engine. [`Method.most`](../../Hence/Core/Exec/Crowded.lean) has the number.

# ABI

Wallets, explorers and other contracts use a Hence contract like every other one. Methods, events and errors have the encoding of Solidity, and the package holds the usual `abi.json`. The types of the source give every signature. The `abi` section adds public values, and signatures that have to be different:

```hence verified
contract Market {
  enum Coin { dai, usdc }
  entity Member(owner: address) { points: uint256 }
  state reserve: uint256[Coin]
  state feeRate: UInt
  invariant feeRate <= 100

  event Traded(address, Coin, UInt)

  external trade(coin: Coin, amount: UInt) {
    reserve[coin] += amount
    Member(caller).points += 1
    emit Traded(caller, coin, amount)
  }

  abi {
    view balances = reserve, points = Member.points
    view feeRate, decimals = 18
    feeRate(): uint8
    trade(int128, uint256)
    event Traded(indexed address, indexed int128, uint256)
  }
}
```

This contract has the methods `trade(int128,uint256)`, `balances(uint256)`, `points(address)`, `feeRate()` and `decimals()`. Without its last three lines, `trade` would be `trade(uint256,uint256)` and `feeRate()` would answer with a `uint256`. Such lines are for signatures that others expect: the pools of Curve, for example, number their coins with an `int128`.

## How values travel

| Type in the source | In the ABI | The `abi` section can choose |
| --- | --- | --- |
| `UInt` | `uint256` | `uint8` to `uint256`, `int8` to `int256`, [`bytes1` to `bytes32`](types.md#bytes-and-texts), or two words, `(uint256, uint256)`, with the high one first |
| `uint8` to `uint256` | The same | Another `uintN`, `intN` or `bytesN` |
| A member of an `enum` | `uint256`, counted from 0 | `uint8` to `uint256`, `int8` to `int256`, `bytes1` to `bytes32` |
| `address`, `bool`, `bytes32` | The same | |
| A record, such as `Member` | The type of its key, here `address` | As for this type |
| An [`endpoint`](calls.md) | `address` | |
| `UInt[Coin]`, `address[3]` | A list of fixed length, such as `uint256[2]` | |
| `String[n]` | `string` | |
| A text in quotes behind `return` | `string` | `bytes32` |

The type in the ABI changes only how a value travels, and never what is computed. **A value that does not fit makes the call revert.** This holds for a result above `uint8`, for a member that the `enum` does not have, and for a negative number: the language has none, so `int128` carries only the values from 0 to 2^127 - 1.

Arguments of other forms have no type yet: `bytes`, lists whose length the caller chooses, and lists of strings. Strings cannot stand in events and errors, nor in calls to other contracts:

```hence refused
contract Names {
  event Named(address, String[20])
  external choose(name: String[20]) { emit Named(caller, name) }
}
```

```text
Rejected  unsupported
    line 3: strings in an event are not supported
```

Meaning: [`Wire`](../../Hence/Core/Spec/Syntax.lean) is the form in the ABI, and [`Slot.accepts`](../../Hence/Core/Spec/Syntax.lean) says which values fit.

## Calldata

The first four bytes of a call choose the method, as in Solidity. Then its arguments follow. The call reverts if arguments are missing, if a value does not fit its type, or if no method has these four bytes, unless the contract has [`receive any()`](methods.md#plain-ether).

* **Bytes behind the arguments are ignored.**
* **Every encoding of a string that `abi.decode` of Solidity accepts is fine:** gaps, another order and shared bytes. The bytes that fill the last word have no meaning. The call reverts if a string reaches behind the end of the calldata, or is longer than its type allows.
* **A call without any data** goes to [`receive()`](methods.md#plain-ether) or `receive any()`.

The arguments of a constructor stand behind the creation code and follow the same rules.

Meaning: [`Abi.input`](../../Hence/Core/Exec/Abi.lean) reads a call, [`Abi.create`](../../Hence/Core/Exec/Abi.lean) a creation, and [`Abi.encode`](../../Hence/Core/Exec/Abi.lean) writes the results.

## Public values

```ebnf
ABI         = "abi" "{" { "view" Shown { "," Shown } | Signature } "}" .
Shown       = name | Outside "=" Expression .
```

Nobody can read a field by calling the contract, unless you say so. `view x` makes a method `x()`, and `view name = value` gives it another name or computes something.

| You write | Method |
| --- | --- |
| `view owner` | `owner()` |
| `view fee = feeRate, decimals = 18` | `fee()` and `decimals()` |
| `view open = now < end` | `open()`, which answers with a `bool` |
| `view points = Member.points` | `points(address)`. The key of the record becomes a parameter |
| `view allowance` for a `relation allowance(address, address): uint256` | `allowance(address,address)` |
| `view balances = reserve` for a `state reserve: uint256[Coin]` | `balances(uint256)` |

A `view` cannot show all fields of a record at once. Give each of them a `view`, or write a method that returns several values:

<!-- around: contract A {
  entity Member(owner: address) {
    points: uint256
    joined: uint64
  }
HERE
} -->
```hence refused part
abi { view member = Member }
```

```text
Rejected  source
    line 1: Member is a whole record and not a value. Name one of its fields, such as Member.joined
```

```hence part
external view member(m: Member) { return (m.points, m.joined) }
```

Every value of a contract can be read from its storage anyway. A field without a `view` is not secret.

Meaning: a `view` becomes a [`Method`](../../Hence/Core/Spec/Syntax.lean) with one `return`.

## Signatures of your choice

```ebnf
Signature   = ( "event" name | name [ "." name ] [ "as" Outside ] | "constructor" ) Types
            | name Types "=" "upgrade" .
Types       = "(" [ [ "indexed" ] ABIType { "," [ "indexed" ] ABIType } [ "," ] ] ")"
              [ ":" ( Word | "(" [ ABIType { "," ABIType } [ "," ] ] ")" ) ] .
Outside     = name | reserved .                                    // Every word except constructor
Word        = name [ "[" number "]" ] [ "?" ] .
ABIType     = Word | "(" name "," name ")" .
```

A line with a signature lists the ABI types of one method. The results can be left out if they stay as they are.

| Line | What it changes |
| --- | --- |
| `trade(int128, uint256)` | The arguments of `trade` |
| `feeRate(): uint8` | The result of a method or of a `view` |
| `supportsInterface(bytes4)` | A number that travels as its four bytes |
| `open as create(uint256)` | The name of the method `open` outside of the contract |
| `product(uint256, uint256): ((uint256, uint256))` | One result of two words. The outer parentheses are the list of results |
| `name(): bytes32` | A written text as a `bytes32` |
| `constructor(uint64)` | The arguments of the constructor |
| `event Traded(indexed address, int128, uint256)` | The values of an event |
| `Feed.latest(): (uint80, int256)` | A method of an [interface](calls.md#interfaces-and-endpoints) |
| `ERC20.transfer(address, uint256): bool?` | An empty answer of the other contract counts as `true` |
| `setImplementation(address) = upgrade` | The name of the method that [upgrades](upgrades.md#who-may-upgrade) |

`bool?` is for tokens such as USDT that return nothing if a transfer succeeds. An address without code still fails:

```hence verified
interface ERC20 {
  transfer(to: address, amount: UInt): bool
  transferFrom(from: address, to: address, amount: UInt): bool
}

contract Relay {
  endpoint Asset using ERC20

  external forward(token: Asset, to: address, amount: UInt) {
    receive amount of token
    pay amount of token to to
  }

  abi {
    ERC20.transfer(address, uint256): bool?
    ERC20.transferFrom(address, address, uint256): bool?
  }
}
```

The type has to carry the same kind of value:

<!-- around: contract A {
  state owner: address
HERE
} -->
```hence refused part
external change(next: address) { owner = next }
abi { change(uint256) }
```

```text
Rejected  source
    line 2: address cannot travel as uint256
```

Meaning: [`travel`](../../Hence/Core/Spec/Resolve.lean) has the choices for each type, and [`Abi.results`](../../Hence/Core/Exec/Answer.lean) reads an answer with `bool?`.

## Another name outside

Other contracts can need a method with a name that Hence reserves, such as `state` or `create`. Behind `as` stands the name that they use, and a `view` can have such a name directly:

```hence verified
contract Sale {
  enum Phase { open, closed }
  state phase: Phase
  state sold: uint256
  invariant sold <= 1000

  external buy(n: UInt) {
    require phase == open && sold + n <= 1000
    sold += n
  }
  external end() { phase = closed }

  abi {
    view state = phase
    buy as create(uint256)
  }
}
```

This contract has the methods `state()`, `create(uint256)` and `end()`. Every word can stand there except `constructor`, and `receive()` without arguments is refused, because the report uses this name for ether without calldata. The source keeps the name of the declaration, for example in `during (buy)`.

A method of an [interface](calls.md#interfaces-and-endpoints) can have another name in the same way, as in `Feed.phase as state(): uint8`.

Meaning: the field `abi` of a [`Method`](../../Hence/Core/Spec/Syntax.lean). `Method.canonical` puts it into the signature, from which the selector follows.

## Methods with the same name

Two methods can have the same name if their types in the ABI differ, as `find(uint256)` and `find(address)`. A line in the `abi` section finds a method by its name and the number of its values. So it holds for both of these methods, and cannot change one alone.

```hence refused
contract Twice {
  external find(n: UInt) { return n }
  external find(small: uint256) { return small }
}
```

```text
Rejected  source
    line 3: method find(uint256) is declared twice
```

A `view` is a method too, so `view price` and `external price()` exclude each other.

Meaning: [`Method.canonical`](../../Hence/Core/Spec/Syntax.lean) is the signature, and [`Abi.static`](../../Hence/Core/Exec/Abi.lean) checks that no two methods share their first four bytes.

## Events

```ebnf
Event       = "event" name Inputs .
Inputs      = "(" [ Input { "," Input } [ "," ] ] ")" .
Input       = [ name ":" ] Type .
```

An event lists the types of its values. Names are allowed and appear in `abi.json`:

<!-- around: contract A {
HERE
  external f(to: address, n: UInt) { emit Paid(caller, to, n) }
} -->
```hence part
event Paid(from: address, to: address, amount: UInt)
```

**The first three values that travel as an `address` are indexed.** A record with an address as its key and an `endpoint` count as well. Programs can search the logs of the chain for an indexed value, such as all payments to one address.

To index other values, write the event with its ABI types into the `abi` section, and `indexed` in front of up to three of them. Then only this line counts, and an address without the word is not indexed either:

<!-- around: contract Market {
  event Listed(UInt, address, UInt)
HERE
  external list(id: UInt, price: UInt) { emit Listed(id, caller, price) }
} -->
```hence part
abi {
  event Listed(indexed uint256, indexed address, uint256)
}
```

An indexed value has to fit into one word. Of a longer one the log would keep only a hash.

[Methods](methods.md#events) describes `emit`.

Meaning: [`Event`](../../Hence/Core/Spec/Syntax.lean) has a mark for each value.

## Errors

```ebnf
Error       = "error" name Inputs .
```

`error NotEnough(needed: UInt)` declares an error for [`require … else`](reverts.md#the-data-of-a-revert). Its values travel as their types say, and the `abi` section cannot change them. Errors with a text need no declaration.

Meaning: [`ErrorDecl`](../../Hence/Core/Spec/Syntax.lean), and [`Reason.eval`](../../Hence/Core/Spec/Meaning.lean) for the values.

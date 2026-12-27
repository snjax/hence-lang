# Types

A type says which values a field, an argument or a result can have, and how the value travels in the ABI.

```hence verified
contract Tickets {
  enum Class { economy, business }
  entity Guest(owner: address) { seats: uint8[Class] name: String[32] }
  state owner: address
  state price: uint256[Class]
  state open: bool

  constructor(prices: uint256[Class]) {
    owner = caller
    price = prices
    open = true
  }

  external payable buy(class: Class, name: String[32]) {
    require open && paid == price[class]
    Guest(caller).seats[class] += 1
    Guest(caller).name = name
  }

  external close() {
    require caller == owner
    open = false
  }

  external view seats(guest: Guest) { return guest.seats }
}
```

## All types

| Type | Values | Empty value | In the ABI |
| --- | --- | --- | --- |
| `UInt` | Every natural number, of any size | `0` | `uint256` |
| `uint8`, `uint16`, … `uint256`, in steps of 8 | The numbers below 2^8, 2^16, … 2^256 | `0` | The same |
| `address` | The addresses | `zero` | The same |
| `bool` | `true` and `false` | `false` | The same |
| `bytes32` | 32 bytes | `bytes32("")` | The same |
| `String[n]` | Texts of at most `n` bytes | `""` | `string` |
| The name of an `enum` | Its members | The first member | `uint256` |
| The name of an `entity` | Its records | The record with the empty key | The type of the key |
| The name of an [`endpoint`](calls.md) | Addresses of such contracts | `E(zero)` | `address` |
| `T[Side]`, `T[3]` | One value of the type `T` for each member of the `enum`, or a list of 3 | All of them empty | `T[2]`, `T[3]` |

The empty value is what a field has before anything is assigned to it.

There is no other type. Numbers with a sign, `bytes` of any length and lists whose length the caller chooses do not exist:

```hence refused
contract Profit {
  external view add(a: int256, b: int256) = a + b
}
```

```text
line 2: no number has a sign, so there is no type int256. Declare UInt, and write int256 in the abi section if the value travels as this type
```

The [`abi` section](abi.md) can choose another type for the way, such as `uint8` for a member of an `enum`, as Solidity has it. This never changes what a value is.

Meaning: [`Ty`](../../Hence/Core/Spec/Syntax.lean) has the types and [`Ty.bound`](../../Hence/Core/Spec/Syntax.lean) their limits. [`Wire`](../../Hence/Core/Spec/Syntax.lean) is the way in the ABI.

## Numbers

`UInt` is a number without a limit, and `uint256` is one with a limit. The difference shows where a value is stored or leaves the contract:

| Place | `UInt` | `uint8` to `uint256` |
| --- | --- | --- |
| A field | Never makes a call revert. The build has to prove that it fits the storage | A value that does not fit reverts |
| An argument | Every `uint256` is accepted | A larger number reverts |
| A result, an event, an argument of a call | A value of 2^256 or more reverts | A value that does not fit reverts |

Between these places all arithmetic is exact, whatever the types are. If `a` and `b` are `uint8`, then `a + b` can be 400. [Fields](state.md#fields) says when to take which type.

**A name for a value has no limit.** A `let` and the parameters of a `function`, `transition` or `curve` can have the type `UInt`, but none with a limit, because nothing would check it there:

<!-- around: contract Fees { external view f(amount: UInt) {
HERE
return fee } } -->
```hence refused part
let fee: uint8 = amount / 100
```

```text
uint8 sets no limit here. Write UInt, and state the limit in a `require` or an invariant
```

The key of a record or a relation is a `UInt` or a `uint256`, and both mean the numbers below 2^256.

Meaning: [`Ty.has`](../../Hence/Core/Spec/Syntax.lean) says which numbers a type has. [`Typed`](../../Hence/Core/Spec/Meaning.lean) demands it of every field and [`accepts`](../../Hence/Core/Spec/Syntax.lean) of arguments, results and events.

## Addresses

An `address` is no number. Nothing adds two of them, and none is compared with `0`: the empty address is `zero`. `0x` with 40 hexadecimal digits is an address, and `self` is the one of this contract.

An address does not become a number, and a number does not become an address.

Meaning: `address` in [`Ty`](../../Hence/Core/Spec/Syntax.lean), the numbers below 2^160.

## Bytes and texts

`bytes32` holds 32 bytes, such as a hash that somebody else has computed. `bytes32("USD")` is the text in quotes with zeros behind it, as in Solidity. A `bytes32` can be stored, compared and used as a key. It is no number: nothing adds two of them, and the empty one is `bytes32("")` and not `0`.

`0x` with 64 hexadecimal digits is a `bytes32`:

```hence verified
contract Roles {
  const MINTER = 0x9f2df0fed2c77648de5860a4cc508cd0818c85b8b8a1ab4ceeef8d981c8956a6
  relation granted(bytes32, address): bool
  state supply: uint256

  constructor() { granted(MINTER, caller) = true }

  external mint(n: UInt) {
    require granted(MINTER, caller) else "no minter"
    supply += n
  }

  external view isMinter(role: bytes32) = role == MINTER
}
```

With any other number of digits it is a number, which is no `bytes32`.

Shorter types such as `bytes4` exist only in the ABI. Declare a `UInt` and choose the type in the [`abi` section](abi.md):

```hence verified
contract Answer {
  external view supportsInterface(id: UInt) = id == 0x01ffc9a7 || id == 0x80ac58cd
  abi { supportsInterface(bytes4) }
}
```

The bytes `0x01ffc9a7` are the number `0x01ffc9a7`: the first byte counts most. In its word of the ABI a `bytes4` stands at the left end, with zeros behind it, and a number at the right end. The compiler moves it, so you never see the difference. A call with something else than zeros behind the bytes reverts.

`String[n]` is a text of at most `n` bytes. The limit is a part of the protocol: a longer argument reverts. In the storage it has at most 992 bytes. A text can be compared with `==`, and it can be assigned where the limit is not smaller. Nothing else is possible with it: no length, no order, and no joining of two texts.

<!-- around: contract Names { state name: String[8]
  HERE } -->
```hence refused part
external rename(to: String[16]) { name = to }
```

```text
expected String[8], found String[16]
```

Texts can be fields, arguments and results of methods, and arguments of the constructor. They cannot yet be used in calls to other contracts, in `create`, in events and errors, and in a contract with an [upgrade](upgrades.md). There are no lists of texts.

A result that is a written text can travel as `bytes32`, if the [`abi` section](abi.md) says so.

Meaning: [`pack`](../../Hence/Core/Spec/Syntax.lean) gives every text a number of its own.

## Enumerations

`enum Side { buy, sell }` declares a finite set. A member is written `buy`, or `Side.buy`. Members of different sets need different names, because all of them share the names of the contract.

* A field starts with the first member.
* A written number can stand for a member, counted from 0: `side = 1` is `side = sell`. Any other number cannot, so take the member itself as the argument.
* A member is not a number. For a number, write `if side == buy then 0 else 1`, or a [constant for each member](expressions.md#constants).
* As an argument it travels as `uint256`, and a number without a member reverts.

An `enum` is also what `sum`, `product` and `each` run over, see [Finite sets](expressions.md#finite-sets).

Meaning: `index` in [`Ty`](../../Hence/Core/Spec/Syntax.lean), the numbers below the size of the set.

## One value for each member

`UInt[Side]` has one number for each member of `Side`. `x[buy]` is one of them, and so is `x[s]` for an argument `s: Side`.

A numeric list length or a text capacity must be between 1 and 65,536 inclusive. The limit on stored text is smaller. A relation key or an entity key must be a single value. To index positions separately, use a relation such as `relation seat(address, UInt): UInt`.

`address[3]` is a list with a fixed length. Its members are `x[0]`, `x[1]` and `x[2]`. The index is a number or a [`const`](expressions.md#constants), and not a value of the call:

<!-- around: contract Owners { HERE } -->
```hence refused part
external view one(list: address[3], i: UInt) = list[i]
```

```text
the index of a list has to be written out, such as x[0]. To choose with a value, use an enum in place of the length
```

With `enum Seat { first, second, third }` and `list: address[Seat]`, the caller can choose the member, and `sum k in Seat { … }` can run over it. Both travel as `address[3]`. So prefer an `enum` and take a list only where you name every index.

`[a, b, c]` writes such a value out, for a list or for an `enum` with three members:

```hence verified
contract Weights {
  enum Asset { gold, silver }
  state weight: uint256[Asset]

  constructor() { weight = [3, 1] }
  external set(to: uint256[Asset]) { weight = to }
  external view all() = weight
}
```

Two values with different sets do not fit, even if the sets have the same size. There are no lists of lists. For two sets, use a [`relation`](state.md#tables-with-several-keys).

Meaning: `count` in [`Slot`](../../Hence/Core/Spec/Syntax.lean), and [`flat`](../../Hence/Core/Spec/Syntax.lean) writes the members out.

## What fits where

A value is used where its own type is expected. The other cases are:

| Value | Also fits where |
| --- | --- |
| `UInt` or a smaller number | Any other number type is expected. The limit is checked at run time |
| A record of `entity Buyer(owner: address)` | An `address` is expected. The other direction is written `Buyer(a)` |
| An endpoint | An `address` is expected. An address fits a plain endpoint, or is written `E(a)`. No address becomes a [`certified` or `assumed`](calls.md) endpoint |
| `String[8]` | `String[16]` is expected |
| A written number | A member of an `enum` is expected |
| A written list `[a, b]` | An `enum` with as many members is expected |

Everything else is an error that names both types:

<!-- around: contract Mixed { state owner: address
  HERE } -->
```hence refused part
external f(n: UInt) { owner = n }
```

```text
expected address, found a number
```

Conditions are of the type `bool` and nothing else. So `require n` for a number is an error, and `n != 0` is what you want.

Meaning: none, the reader checks the types before anything has a meaning. See [`Globals.fits`](../../Hence/Core/Spec/Resolve.lean).

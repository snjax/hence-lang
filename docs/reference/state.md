# Contracts and state

The state of a contract is a set of named values. The source names them and says what holds between them. It does not say where they are stored: the compiler chooses the place, and the certificate covers it.

```hence verified
contract Registry {
  entity Owner(account: address) {
    names, credit: uint256
  }
  entity Name(id: UInt) {
    holder: address
    until: uint256
  }
  relation allowed(Owner, Owner): bool
  state fee, total: uint256
  invariant sum(Owner.names) == total

  constructor(first: uint256) { fee = first }

  external payable register(id: UInt) {
    let name = Name(id)
    require name.holder == zero && paid == fee
    name.holder = caller
    name.until = now
    Owner(caller).names += 1
    total += 1
  }

  external allow(other: Owner, yes: bool) {
    allowed(Owner(caller), other) = yes
  }
}
```

## Contracts in a file

```ebnf
Contract    = "contract" name [ "extends" name ] "{" { Declaration } "}" .
```

A file holds one or more contracts. **The last one is the contract that is built.** The others can be created by it, called by it as [`certified`](calls.md), extended or [upgraded](upgrades.md).

The declarations of a contract can stand in any order, with one exception: a [`transition`](methods.md#transitions) stands above the methods and transitions that use it. No name is declared twice.

An `interface` and an `assumption` can also stand outside of the contracts. Then all contracts of the file can use them. [Source files](source.md) describes `import`.

Meaning: [`Hence.Core.Spec`](../../Hence/Core/Spec/Syntax.lean) is one contract.

## Fields

```ebnf
State       = "state" Fields .
Fields      = name { "," name } ":" Type .
```

`state fee, total: uint256` declares two fields of one type. Before the constructor runs, every field is empty: a number is `0`, a `bool` is `false`, an address is `zero`, and the [table of all types](types.md#all-types) has the others.

A field of type `T[Side]` or `T[3]` has one value for each member of the `enum`, or for each index from 0. `reserve[usdc]` or `limit[2]` is one of them.

**`uint256` or `UInt`?** If a value does not fit a `uint256`, the call reverts. A `UInt` is a number without a limit, so nothing reverts, and the build has to prove that the field always fits a word of the storage. Take `UInt` if an invariant gives the limit, as in `invariant total <= 10^30`, or follows from it. Take `uint256` if there is no limit in the protocol. A smaller type such as `uint8` is right if this limit is a part of the protocol.

**A total that only a rule reads costs nothing as `UInt`.** With `invariant sum(Owner.units) == total` the entries give the value of `total`. If no result, event, condition or call uses it, it gets no slot of the storage. Then it needs no limit either, and no call pays for it. As `uint256` it has a slot, because a call has to revert when the total passes the limit, and only the stored value shows that. It also has one if the entries are `UInt` and nothing but the stored total shows that they fit a word. The report lists the fields without a slot under [`computed`](../cli.md#a-verified-package).

Meaning: [`Table`](../../Hence/Core/Spec/Syntax.lean) is a field, [`State.empty`](../../Hence/Core/Spec/Flow.lean) the state before the constructor, and [`Typed`](../../Hence/Core/Spec/Meaning.lean) says that every field has a value of its type.

## Records

`entity Owner(account: address) { … }` declares one record for every address. They all exist from the beginning, and all their fields are empty. No record is created or deleted.

* `Owner(caller)` names a record, and `Owner(caller).names` a field of it. `let me = Owner(caller)` gives the record a shorter name.
* A method can take a record as an argument, as in `external allow(other: Owner, …)`. In the ABI it is the key, here an `address`.
* A record can be used as its key without conversion: `name.holder = Owner(caller)`. The other direction needs the name of the entity, because an address is not a record.
* The key is an `address`, a number, a `bytes32`, a `bool` or a member of an `enum`. For a number write `UInt`. There is one record for each number below 2^256.
* A record has exactly one key. For more, use a [`relation`](#tables-with-several-keys).

**A record as a value is its key.** A field can remember a record, two records can be compared, and a method can take or return one. The field holds only the key, so `Player(best).points` reads the points of the record as they are now:

```hence verified
contract Contest {
  entity Player(who: address) { points: uint256 }
  state best: Player

  external score(n: UInt) {
    let me = Player(caller)
    let points = me.points + n
    if points > Player(best).points { best = me }
    me.points = points
  }

  external view leader() = best
  external view leads(p: Player) = p == best
}
```

In the ABI `leader()` returns an `address`. A `view` in the `abi` section shows [one field](abi.md#public-values) of every record, and not a whole record.

Since every record exists, "is it there?" is a question about its fields, as in `require name.holder == zero`. If a contract numbers its records, the fact that the next one is still empty may need an [invariant of its own](invariants.md).

Meaning: Every field of an entity is a [`Table`](../../Hence/Core/Spec/Syntax.lean) with one key.

## Tables with several keys

```ebnf
Relation    = "relation" name "(" Type { "," Type } [ "," ] ")" ( ":" Type | "{" { Fields } "}" ) .
```

`relation allowed(Owner, Owner): bool` holds one value for each pair. A key is a type, an `entity` or an `enum`, and there can be more than two of them. With braces a relation has several fields:

```hence verified
contract Allowances {
  entity Holder(owner: address) { balance: uint256 }
  relation allowance(Holder, Holder) { amount: uint256 until: uint256 }

  external approve(to: Holder, amount: uint256, until: uint256) {
    allowance(Holder(caller), to).amount = amount
    allowance(Holder(caller), to).until = until
  }

  external spend(from: Holder, amount: UInt) {
    require now <= allowance(from, Holder(caller)).until else "too late"
    allowance(from, Holder(caller)).amount -= amount
    from.balance -= amount
    Holder(caller).balance += amount
  }
}
```

If a key is an `entity`, the argument has to be a record: `Holder(caller)` and not `caller`.

Meaning: A relation is a [`Table`](../../Hence/Core/Spec/Syntax.lean) with several keys.

## Constructor

```ebnf
Constructor = "constructor" Parameters [ "payable" ] Block .
```

`constructor(PARAMETERS) { STATEMENTS }` runs once, when the contract is created. It starts with empty fields and follows the same rules as a [method](methods.md): all changes happen together, and the invariants hold afterwards. A contract without it starts with empty fields, so its invariants have to hold for them.

`payable` stands behind the parameters, as in `constructor(owner: address) payable { … }`. Without it a creation with ether fails.

**A field that only the constructor sets can live in the code.** The compiler can write its value into the runtime during deployment, so a call reads it without an access to the storage. You do not mark such a field, and there is no keyword for it. A table can stand in the code too if it has at most eight entries, such as one for each member of a small `enum`.

Such a field keeps its slot in four cases: in a contract with [upgrades](upgrades.md), because the next version may change it, in one that is built with [`--library`](../cli.md#build-a-package), in one that would be too long for the chain with such fields in the code, and where a proof stays open otherwise. In the last two cases the report of `build` says so.

```hence verified
contract Toll {
  state owner: address

  constructor(who: address) { owner = who }

  external payable pass() { }

  external collect(amount: UInt) {
    require caller == owner
    send(owner, amount)
  }
}
```

The report of the build names each such field, the number of its bytes and their places:

```text build
Fields that the constructor writes into the code
…
  owner of Toll: 20 bytes at …
```

The code of the deployed contract then differs from the file in the package. The [command line page](../cli.md#fields-in-the-code) says how to compare them.

A constructor returns nothing. It cannot yet call another contract, send ether or create a contract:

```hence refused
contract Refund {
  constructor() payable { send(caller, paid) }
}
```

```text
line 2: a constructor does not support a payment of ether yet. Write it into a method that works only once
```

A method that works only once needs a field that says so, as in `require treasury == zero`.

The arguments stand behind the creation code, as in Solidity. If they are too short or do not fit their types, the creation fails. Bytes behind them are ignored.

The certificate covers every creation with the creation code of the package, whatever the arguments are. It says nothing about a contract with the same runtime code that was created in another way.

Meaning: [`Spec.create`](../../Hence/Core/Spec/Meaning.lean) runs the constructor in the empty state.

## A contract that can exist

If the conditions of a constructor contradict each other, nobody can create the contract, and it would satisfy every specification. So `hence build` looks for arguments, a payment and a sender for which the constructor succeeds. It runs this creation on the bytes of the package, and the report shows it as `example`. If there is none, the build ends:

```hence unproved
contract Never {
  state n: uint256
  constructor(m: uint256) {
    require m > 5 && m < 3
    n = m
  }
}
```

```text
Rejected  example
  constructor, line 3, creation
    no creation of Never that succeeds was found. None of the arguments, payments and senders that were tried creates it. …
```

The search can also miss values that are hard to guess. Then name them yourself:

<!-- hence file=Contract.hence
contract Contract {
  state a, b: uint256
  constructor(x: uint256, y: uint256) { a = x b = y }
}
-->
```sh
hence build Contract.hence package --example '{"arguments": [1000, 7], "value": 0, "sender": 3735928559}'
```

The arguments are numbers in the order of the signature. An `address[3]` takes three of them, and a `UInt[Side]` one for each member.

**A method can have the same mistake.** If its conditions contradict each other or the invariants, it always fails, and the certificate is true but useless. So the report shows for each method a call that succeeds, with the calls that come before it. If none was found, the build prints a warning and still accepts the contract, because the search can miss calls that need special numbers or answers.

Meaning: none, the example is an additional check and no part of the specification.

## Take over another contract

`contract Desk extends Shop { … }` starts with all declarations of `Shop`, the constructor included, and adds its own. Both contracts stand in the same file, or `Shop` is imported.

```hence verified
contract Counter {
  state total: uint256
  external add(n: UInt) { total += n }
}

contract Pausable extends Counter {
  state paused: bool
  external pause() { paused = true }
  external addUnlessPaused(n: UInt) {
    require !paused
    total += n
  }
}
```

A declaration cannot be replaced: if both contracts have a constructor or a method with the same signature, the source is rejected.

Meaning: none, the reader joins the declarations. See [`inherited`](../../Hence/Core/Spec/Source.lean).

## Where the values are stored

The source never names a slot. **The compiler can put several small fields into one slot,** if they have the same keys and take at most 256 bits together. It does so where it expects cheaper calls. If a proof stays open that way, or the code would be too long for the chain, it gives each field a slot of its own, and the report says so. The option [`--apart`](../cli.md#build-a-package) does that at once. The same holds for a contract that can be [upgraded](upgrades.md) and for its next version: an upgrade cannot take over shared slots yet. If an invariant determines a field from others, as in `free + used == 10000`, the compiler may store no value for it and compute it wherever it is read. Neither changes what the contract does.

The limits of the fields decide how many bits they take. Two fields up to and including 2^128 miss a common slot by one value each, see [Specifications that cost little gas](../little-gas.md#use-the-limits-of-the-protocol).

A frequently read timestamp can also share a word even when it accepts every `uint256`. In [Times](../../bench/studies/Times.hence), `until` shares a word with the rate. A value below 2^65 − 1 fits directly. The reserved value 2^65 − 1 means that a second word holds the full timestamp, including when the timestamp itself equals that value. Replacing it with a short time clears the second word. There is no extra input condition.

A constructor can compute a [deadline](expressions.md) that needs more than 256 bits. For a supported scalar the compiler can store both words in the code. It checks that the constructor supplies both parts on every successful path. This optimization does not extend to arbitrary precision mutable state.

A program that reads the storage directly finds the places in `hints.json` of the package: `places` names the entry of each field, and `layout` the slots of the entries. Where fields share a slot, `shift` is the lowest bit of a field. Its value reaches up to the next field in this slot, and the bits above the last field are zero. The certificate says that the fields have these places, and that no call changes any other storage of the contract. The report lists the fields without a place under `computed`.

A table can occupy a range of consecutive slots. For example, the compiler can store `rate(Coin, Coin)` at `base + 256 * i + j` when both keys use one byte. Reserving a range costs no gas. Only the slots the contract actually touches incur storage costs. The verifier checks the range for every possible key, including keys that never occur in a test.

If an invariant bounds each key separately, the compiler can place several keys in the same word. In [3pool](../../examples/core/ThreePool.hence), the invariant `(reserve[k] + accrued[k]) * unit[k] <= 10^30` allows up to `10^30` raw units for DAI and `10^18` for USDC and USDT. The DAI pair fits in two 128-bit fields. The four remaining balances fit in four 64-bit fields. The compiler chooses these widths without adding a limit to a swap.

In `hints.json`, `reserve.@1` means the reserve for key 1. Lean checks that every key has a place, that the field is wide enough and that no fields overlap. The proof for a write also covers every neighbour. The compiler tries this for a single enumeration with two to four keys on fresh deployments. An existing pool needs a separate [migration proof](upgrades.md) to move its balances.

A pair of addresses is too wide for this scheme. The compiler uses a tagged hash for such tables. A fixed bit separates hashed slots from direct slots. The report states the [collision bound](../trust.md#the-hash-function) for the hashed part.

Meaning: none, this belongs to the bytecode and not to the specification.

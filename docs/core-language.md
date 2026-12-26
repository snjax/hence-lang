# Core language

This page describes the source language of Hence. It is a [beta](beta.md). [Contracts that verify](../examples/core/README.md) range from a token to the market of Uniswap V1 with its factory.

A `.hence` file states what a contract does, as mathematics. It says nothing about storage slots, word sizes, loops or how a formula is computed. The compiler finds an implementation, and the verifier proves that the bytecode does what the file says.

## A complete contract

Buyers deposit a token and take it back.

```hence
interface ERC20 {
  transfer(to: address, amount: UInt): bool
  transferFrom(from: address, to: address, amount: UInt): bool
}

contract Escrow {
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

  external fund(amount: UInt) {
    let me = Buyer(caller)
    receive amount of asset
    me.deposit += amount
    held = ?
    emit Paid(caller, amount)
  }

  external withdraw(amount: UInt) {
    let me = Buyer(caller)
    require amount <= me.deposit else NotEnough(me.deposit)
    pay amount of asset
    me.deposit -= amount
    held = ?
  }

  abi {
    view depositOf = Buyer.deposit
    // Some tokens return nothing.
    ERC20.transfer(address, uint256): bool?
    ERC20.transferFrom(address, address, uint256): bool?
  }
}
```

The fields of an `entity` can share a line or have a line each. A file can hold several contracts. The last one is the contract being built. It can create the others with `create Name(...)`, but not in its constructor yet. A constructor cannot call other contracts or send ether either. Use a method that works only once instead, with a test such as `require treasury == zero`. A contract can create only those that are declared before it or imported. `hence build` builds the package of each of them too and puts it into the folder `created` of the package. If you give one with `--callee`, that one is used and stays as it is, and it has to say the same as the contract in your source. With `extends Name` it takes over everything another contract declares, including the constructor, and `except (a, b)` leaves some names out. If both declare a constructor, the source is rejected. Comments start with `//`.

`import "tokens/ERC20.hence"` at the top of a file adds the contracts and interfaces of another file. The path is relative to the file with the import. A contract that you create has to be valid too. An interface declared outside of the contracts can be used by all of them.

## Values

| Type | Values |
| --- | --- |
| `UInt` | Any natural number. Arithmetic is exact and never wraps |
| `uint8` … `uint256` | Numbers below the limit, in arguments, results and fields. Use them where the limit is part of the protocol |
| `address`, `bool`, `bytes32`, `String[n]` | As in the ABI. `n` is the greatest length in bytes. `0x` with 40 hexadecimal digits is an address, with any other length a number. The values of `bool` are `true` and `false`. An empty address is `zero` and an empty `bytes32` is `bytes32("")`: neither can be compared with 0 |
| `enum Side { buy, sell }` | A finite set. Its members are written `buy` or `Side.buy`. A field of this type has the first member until something else is assigned, also before the constructor |
| `UInt[Side]` | One value for each member of a finite set, such as `x[buy]` |
| `address[3]` | A list of fixed length, from `x[0]` to `x[2]`. It can be an argument, also of the constructor. `each`, `sum` and `product` need an `enum` instead, such as `address[Seat]` with three members. There are no lists whose length the caller chooses |

* `a - b` needs `b <= a`, and `a / b` rounds down and needs `b > 0`. Otherwise the expression has no value and the call reverts.
* A `UInt` travels as `uint256`. A result that does not fit reverts. The [`abi` section](#abi) can choose another type.
* A `let` and the parameters of a `function`, `transition` or `curve` only name a value. `uint8` to `uint256` would set no limit there and are refused. Write `UInt`, and state the limit in a `require` or an invariant.
* An argument has to be of the kind that its parameter names: a number is no `bool` and no `address`. A parameter of a `function` or `curve` can stand without a type and then takes any value.
* If a `UInt` in the state can grow without limit, the build fails and names the field. Then declare the limit that the protocol wants as an `invariant`, and `require` it where the number grows. For a field of type `uint256`, a change above the limit reverts. An amount of ether needs this too, as in `state held: uint256` for `held += paid`: the engine does not know how much ether exists.
* For token amounts without a limit in the protocol, store `uint256` and use `UInt` for arguments and formulas. The list of reasons to revert then says that a new amount may not fit. A sum needs no limit of your own. A quotient [often does](troubleshooting.md#a-correct-contract-is-refused).
* A reward that grows with the time needs limits all the same, as in `f.staked * (perToken + perSecond * (now - last) * 10^18 / staked - f.paidPerToken) / 10^18`. Without them the build can refuse it, or run for many minutes without an answer. Limit what is multiplied, such as `invariant staked <= 2^112`, `invariant perSecond <= 2^64` and `invariant perToken <= 2^192`, and `require` the same where these fields change. This [farm](../tests/core/unseen/Farm.hence) does it. For tokens with 18 decimals these limits allow about 18 reward tokens per second and 5 * 10^15 staked tokens.
* Conditions use `==`, `!=`, `<`, `<=`, `>`, `>=`, `!`, `&&` and `||`. A value can depend on one: `if c then a else b`. [Which operator comes first](#order-of-operators) is fixed. `a && b` looks at `b` only if `a` is true, and `a || b` only if `a` is false. So `b > 0 && a / b > 1` always has a value.
* `caller`, `now` (the time of the block in seconds), `self` (this contract) and `zero` (the zero address) can be used in every method. `paid` is the ether sent with the call. If you give one of the names `caller`, `now` or `paid` to a value of your own, it means your value. `msg.sender`, `block.timestamp` and `msg.value` are the same three values.
* The call reverts if `start` in `now - start` is later than the block. If no call gives `start` a value later than its own block time, this cannot happen, because block times never decrease. The proof finds such fields by itself: they receive `now`, zero, the value of another such field, or something smaller, such as `now - 10` or `now / 2`. The report leaves out every reason to revert that needs one of them to be in the future. It says how many it leaves out, and `--json` shows them as `backwards`. The theorem about the code does not depend on the order of block times: the code still checks each of these cases.
* The report can still list such a reason in three cases: if the field also receives another value, such as `now + 100` or an argument, behind a call that lets others in with [`during`](#calls-to-other-contracts), and in a version that replaces an earlier one with `upgrade from`.
* The proof of an invariant does not use the order of block times. With `invariant until <= from + 100`, a method that writes `from = now` therefore needs `require from <= now`, also if `from` never receives another value than `now`. Without it, the build shows an example in which `from` is later than the block.
* The theorem holds for every block time, however late, so nothing limits `now + 60 * 86400`. A `UInt` in the state cannot take such a sum without further help, and the build says so. Either declare the field as `uint256`: then the call reverts if the sum does not fit. Or give `hence build` and `hence verify` the option `--clock N`. It also helps if a product with a time, such as `rate * (now - start)`, has to fit. The certificate then assumes block times below 2^N seconds, also where it says for which reasons a method can revert. `N` is 32 or more, and 64 is far beyond the life of any chain. The report repeats the number as `clock`. With certified callees or two versions of a contract it names the lowest one.
* A `String[n]` can be an argument or a result of a method, an argument of the constructor, and a field in the storage. The build still refuses strings in calls to other contracts and in their answers, in `create`, in events and errors, and in a contract that is [upgraded](#upgrades). There is no notation for an array of strings.
* `const NOTICE = 10 * 86400` names a value, without a type. It is a number, an address, a text, `true`, `false` or a member of an `enum`. A number can be computed with `+`, `-`, `*`, `/` and `^`, also from constants declared above it. `const unit[Side] = [1, 10^12]` gives one value to each member of a finite set.
* `function` names a formula. It can have parameters, also records, as in `function due(p: Payee) = income * p.weight / weights - p.released`. It can use fields, `now`, `caller`, `paid` and `self.balance`, and other functions in any order, but not itself. The formula can be a condition, as in `function open() = now < end`. Its value is a value like any other, so `function price() = a / b` rounds down. To round up, write `(a + b - 1) / b`. A function holds no `let`, no `?` and no call. A [transition](#shared-formulas-and-statements) can.
* `sum k in Side { x[k] }` and `product k in Side { x[k] }` run over a finite set. Nothing runs over all accounts, except `sum` in an invariant.
* To count, add up ones: `sum k in Seat { if approved(p, owner[k]) then 1 else 0 }` is the number of owners who have approved the payment `p`. A counter beside the table is less help: nothing ties it to the approvals, so an invariant such as `each p: Payment, p.approvals <= 3` is refused.
* There is no hash function yet. A contract that has to compare hashes can ask another one: `interface Hasher { view hash(x: UInt): bytes32 }`. The same holds for signatures, so a `permit` for a token cannot be written.

### Order of operators

Parentheses always decide. Without them, the operator that stands higher in this table takes its operands first:

| Operators | Several of them in a row |
| --- | --- |
| `x[i]`, `x.field`, `f(x)` | From the left |
| `!` | `!a.b` is `!(a.b)`, and `!p == q` is `(!p) == q` |
| `^` | From the right: `a ^ b ^ c` is `a ^ (b ^ c)` |
| `*`, `/`, `%` | From the left: `a / b * c` is `(a / b) * c`, so it rounds before it multiplies |
| `+`, `-` | From the left: `a - b + c` is `(a - b) + c` |
| `==`, `!=`, `<`, `<=`, `>`, `>=` | An error: write `a < b && b < c` for `a < b < c`, and `(a < b) == p` with parentheses |
| `&&` | From the left |
| `\|\|` | From the left |
| `if c then a else b` | Everything after `else` belongs to it: `if c then a else b + 1` adds 1 only in the second case |

An `if` can also stand after an operator, as in `n + if c then a else b`. Its last part again reaches as far as it can, up to the closing parenthesis, comma or brace, or up to `then` or `else`. No number is negative, so `-a` is an error.

Line breaks and spaces have no meaning, also for the order.

`hence build` and `hence verify` show how they read the conditions of a source, with all parentheses:

```text
How the source was read, with all parentheses
  Payout.hence, line 10: min ? { (cost * ((3 * part) + rest)) >= (3 * part * cash) }
```

The list has every `invariant`, `require`, `where`, `if` and `{ ... }` behind a `?`, every condition of an `assumption` or a `property`, and the equation of a `curve`, if the source has fewer parentheses than the reading. Imported files are included. A chain such as `a + b + c` or `p && q && r` and a power of two numbers such as `10^18` get none, because the order does not matter there.

A value is listed only if it multiplies a rounded quotient and leaves out parentheses. `let fee = amount / 1000 * 3` appears as `= (amount / 1000) * 3`: it can be almost 3 too low, while `amount * 3 / 1000` is less than 1 too low. This covers the values behind `=`, `+=`, `-=` and `return`. A quotient that has a name of its own, as in `let part = amount / 1000`, is not followed.

The JSON report has the list under `readings`, and `hence prove` prints the reading below the claim. In a checkout, `lake env lean --run scripts/core_spec.lean --readings Payout.hence` prints it without a build. Compare it with what you meant: a certificate is about the source as it was read. The list is only a help for this. No proof depends on it, and it is not part of what the certificate guarantees.

### Names

These words cannot be names: `let`, `require`, `if`, `then`, `else`, `return`, `emit`, `send`, `call`, `create`, `each`, `in`, `where`, `external`, `view`, `payable`, `constructor`, `transition`, `function`, `curve`, `state`, `entity`, `relation`, `endpoint`, `interface`, `enum`, `const`, `event`, `error`, `invariant`, `receive`, `contract`, `abi`, `during`, `except`, `indexed`, `true`, `false`, `zero`, `self`, `msg`, `block`.

Every other word is free, also `value`, `from`, `to` and `paid`, with two exceptions: a declaration cannot be called `sum` or `nondecreasing`, and a transition cannot be called `value`, `from`, `to` or `of`, because these words can continue the statement before it.

A `let` or a parameter of a method cannot repeat a name that is in use there: that of another `let`, a parameter, a constant, a member of an `enum`, a `state` field or a `relation`.

## State

* `state a, b: UInt` declares fields. All state is zero before the constructor runs.
* `entity Buyer(owner: address) { deposit: UInt }` gives every address its own record. `Buyer(caller)` names one. An address `a` is not a record, so write `Buyer(a).deposit`. A record can be used as an address without conversion.
* The key of a record can also be a number or a `bytes32`. With `entity Payment(id: UInt) { to: address amount: UInt }`, the third payment is `Payment(3)`, and `Payment(3).to` its receiver. A method can take the record itself: `external cancel(p: Payment)` has the signature `cancel(uint256)`. Such a record can be used as its number: `emit Cancelled(p)`. As a key, `uint256` means the same as `UInt`: if a key can reach 2^256, the build fails. Smaller types such as `uint8` are refused, because nothing would check them.
* `relation limit(Buyer, Buyer): UInt` stores a value for each pair. Read and change it as `limit(from, Buyer(caller)) -= n`, where `from` is an argument of type `Buyer`. More keys are allowed. `relation allowed(Buyer, Buyer) { amount: UInt until: uint256 }` declares several fields, such as `allowed(from, to).until`.

A contract that nobody can create would satisfy every specification. The build therefore looks for arguments, a payment and a sender with which the constructor succeeds, runs this creation on the created bytes and shows it in the report as `example`. If it finds none, it refuses the contract with the reason `example`. Either the conditions of the constructor or the invariants contradict each other, or the values are hard to guess. In the second case, name them yourself:

```sh unrun
hence build Contract.hence package --example '{"arguments": [1000, 7], "value": 0, "sender": 3735928559}'
```

Arguments are numbers in the order of the signature. An `address[3]` takes three of them, and a `UInt[Side]` one for each member.

A method can have the same mistake: if its conditions contradict each other or the invariants, it always fails, and the certificate is true but useless. The report therefore shows a successful call of each method under `methods`, with the calls that come before it. `build` searches these calls and keeps them in `hints.json`. `verify` does not search: it runs the calls from the package again and leaves out each one that does not do what it says. Called contracts do not exist in these calls. Each of them is played by a simple one that gives one answer for each method and may call back once. One method can answer something else after another one was called, as a balance does after a transfer; the example says so under `later`. If there is no successful call, `example` is `null`, and `uncalled` in the report says what this means. The script prints the same as a warning. The package is still accepted, since the search can miss calls that need special numbers or answers.

The certificate covers every creation with exactly the creation code of the package and any bytes behind it. If the bytes encode arguments that the constructor accepts, the contract gets these arguments. If they are too short, outside of their types or name a string that does not lie inside of them, the creation fails. Surplus bytes are ignored, as by Solidity. The certificate says nothing about a contract with the same runtime code that was created in another way. The report repeats this under `creations`.

An `invariant` holds after the constructor and after every successful call:

| Form | Meaning |
| --- | --- |
| `invariant a + b <= 100` | A condition on the fields |
| `invariant sum(Buyer.deposit) = held` | The total over all buyers |
| `invariant each b: Buyer, b.deposit <= 100` | A condition for every account |
| `invariant each k in Side { x[k] <= 100 }` | A condition for every member of a finite set. After `each b: Buyer,` it covers every member for every account |
| `invariant nondecreasing(assets / shares)` | No call lowers the exact fraction. No other division can stand in it, also not in a function that it calls, because that one would round: `nondecreasing(assets / shares * price)` is an error, write `nondecreasing(assets * price / shares)`. `0 / 0` is not compared with anything: once all shares are gone, the next price can be lower. `(assets + 1) / (shares + 1)` has no such gap |

An invariant depends only on the fields of the contract. It cannot mention `caller`, `now`, `paid`, `self` or `self.balance`. So the ether of the contract cannot be compared with what it owes yet. State the total that it owes, such as `invariant sum(Buyer.deposit) = held`, and check yourself that no payment leaves without lowering it.

`sum` adds up one field over all records and counts each of them once. There is one record for each value of the key: for `Buyer(owner: address)` one for every address, for `Order(id: UInt)` one for every number below 2^256. `each` speaks about the same records. The sum cannot pick one member of a field such as `units: UInt[Class]`, so `sum(Saver.units[senior])` is refused. Give each class a field of its own instead, `entity Saver(owner: address) { senior, junior: uint256 }`, and a line for each, such as `invariant sum(Saver.senior) = seniorIssued`.

A sum stands alone before `=`, so a limit such as `sum(Member.shares) <= supply` is refused. Keep the sum in a field and limit that field: `invariant sum(Member.shares) = issued` and `invariant issued <= supply`. Each method that changes `shares` then changes `issued` too, for example with `issued = ?`.

To compare two totals, such as `invariant fills <= sizes`, the proof often needs to know that the comparison holds for each record. State this as well: `invariant each o: Order, o.filled <= o.size`. With this line the build proves [this example](../tests/core/small/FillsBelowSizes.hence), and [without it](../tests/core/small/FillsWithoutRule.hence) it refuses the call that fills an order.

If a call could break an invariant, the build fails. An invariant never makes a call revert by itself, unless it determines an unknown as described below.

If a contract numbers its records, the proof does not know that the record under the next number is still empty. If another invariant needs that, say it:

```hence
contract Deals {
  entity Deal(id: UInt) { buyer: address amount: uint256 }
  state count, held: uint256
  invariant sum(Deal.amount) = held
  // The numbers from count on are free.
  invariant each d: Deal, count > d || d.amount == 0

  external payable open() {
    let d = Deal(count)
    d.buyer = caller
    d.amount = paid
    held += paid
    count += 1
  }
}
```

Without the second invariant the build says that `open` can break the first one.

An equation between single fields, such as `free + reserved + fees == 10000`, determines each of them from the others. The compiler may then leave out the storage slot of one field and compute its value wherever the contract reads it, if that lowers the estimated gas. The meaning of the contract does not change. Programs that read its storage directly do not find the field there, so the report lists it under `computed`, together with the invariant.

## Methods

All changes in a method happen at the same time, at the end. **Every expression reads the state from before the call**, even after an assignment. The only exception is a call with `during`, described [below](#calls-to-other-contracts). A failure undoes everything.

| Statement | Meaning |
| --- | --- |
| `let x = a * b` | Name a value |
| `require c`, `require c else Error(x)`, `require c else "text"` | Revert unless the condition holds |
| `x = v`, `x += v`, `x -= v` | Change a field. Several credits and debits of one field add up. All debits together must be covered by the old value. An assignment excludes any other change of that field, see below |
| `if c { ... } else { ... }` | Choose a branch. Another `if` can follow `else` directly. A name from a `let` in a branch ends with this branch |
| `each k in Side { ... }` | Repeat for every member of a finite set |
| `let xs = each k in Side { ... return e }` | Compute one value for each member |
| `emit Paid(a, n)`, `return v` | Log an event, return a value. `return (a, b)` returns several |

`external name(...)` declares a method, and `external total() = a + b` is a short form. A method that changes nothing, emits nothing and calls only views is a `view` in the ABI. With `external view name(...)` the source is rejected if this is not so. `external payable name(...)` accepts ether, read as `paid`, and `receive() { ... }` handles a plain transfer. A condition after `where` rejects requests outside the domain of the method.

Every statement can stand in a branch, also `let`, `return`, `emit`, a payment and another `if`. `return` is the last statement of its block and needs a value, so a method without a result cannot end early. If one way through a method returns values, every way has to, with the same types. `each k in Side { ... }` holds everything but `return`.

An assignment and another change of the same field cannot both happen in one call. If one way through a method certainly has both, as in `x = 0` and further down `if n > 5 { x = n }`, the source is rejected with both lines. Write `if n > 5 { x = n } else { x = 0 }` instead. If it depends on the values, as for `Member(a).units = 1` and `Member(b).units = 2`, the build has to prove that the two do not meet, for example from `require a != b`.

### Shared formulas and statements

A `function` shares a formula, a `transition` statements:

```hence from=tests/core/small/Club.hence
contract Club {
  const NOTICE = 10 * 86400

  entity Member(owner: address) {
    units: uint256
    asked: uint256
  }
  state issued, pool: uint256
  invariant sum(Member.units) = issued

  event Left(address, UInt)
  error NoNotice()
  error TooEarly(UInt)

  function end(m: Member) = m.asked + NOTICE
  function waiting(m: Member) = now < end(m)

  // What these units are worth, rounded down.
  transition worth(units: UInt) {
    let amount = max ? { amount * issued <= units * pool }
    return amount
  }

  transition burn(m: Member, units: UInt) {
    m.units -= units
    issued -= units
  }

  external payable join() {
    Member(caller).units += paid
    issued += paid
    pool += paid
  }

  external ask() { Member(caller).asked = now }

  external quote(units: UInt) = worth(units)

  external leave() {
    let me = Member(caller)
    require me.asked > 0 else NoNotice()
    require !waiting(me) else TooEarly(end(me))
    let amount = worth(me.units)
    burn(me, me.units)
    me.asked = 0
    pool -= amount
    send(caller, amount)
    // Fields still have their values from before the call.
    emit Left(caller, me.units)
    return amount
  }
}
```

* Declare a transition above the methods and transitions that use it. Its parameters need types.
* It stands alone, as `burn` does, or is the whole right side: `let x = worth(n)`, `let (a, b) = split(n)`, `total += worth(n)` or `return worth(n)`. It cannot stand inside a formula or a `require`, so give its result a name first.
* Its `return` ends only the transition.
* It knows the fields, constants, `caller`, `now` and `paid`, but not the names of the method. Both can use the same names for their own values.
* Its changes belong to the method and happen with all others at the end.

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
* An unknown needs a `let` or a field of its own. `if c then a else max ? { ... }` is an error, and so is `1 + min ? { ... }`. Give the unknown a name, and use the name in the next line. If it has no solution, the call reverts, also if the next line would not need it. To avoid that, put its `let` into a branch of an `if` statement.
* The same holds in a `require` and in a `function`. For a field of a record choose a number first, `let n = max ? { ... }`, and then write `me.units = n`. To use such a number in several methods, let a [transition](#shared-formulas-and-statements) return it, as `worth` does.
* `field = ?` is the only value that the invariants allow. If there is none, the call reverts. In the escrow, a payment above the limit fails this way. `field = min ?` takes the least. An invariant that does not mention the field determines nothing here: the conditions of the method have to keep it, and the code does not test it. If a call can break it, the build fails and shows such a call. An `invariant` line inside the method adds a condition for this choice. If several values are possible and you did not say which one, the build fails.
* `field = ?`, `min ?` and `max ?` for a field stand outside of every `if`, once for each field. Let the branches change the other fields, and write `field = ?` below them. A transition that contains it can be used once in a method, and not in a branch.
* `curve` defines a value by an equation whose left side grows with that value. Compare the curve with a number: `root(area) <= s` means that `s` has reached the curve.

## Calls to other contracts

`call asset.transfer(to, n)` calls a method of an `interface`, and `value n` after it sends ether along. Mark methods that change nothing with `view`. The call reverts if the other contract reverts or returns malformed data, or if the address has no code. `require call` also needs the result `true`.

For ERC-20 tokens there is a short form. The interface has to contain the method that it uses:

| Statement | Same as |
| --- | --- |
| `receive n of token` | `require call token.transferFrom(caller, self, n)` |
| `receive n of token from a` | `require call token.transferFrom(a, self, n)` |
| `pay n of token` | `require call token.transfer(caller, n)` |
| `pay n of token to a` | `require call token.transfer(a, n)` |

Calls run in the order in which they are written. The short forms and `send` cannot name an error. For a token, write `require call token.transfer(to, n) else NotPaid()`.

An endpoint is an address with a name. `==` and `!=` compare it with another endpoint, a record, `caller`, `self` and `zero`, also in the constructor: `require token != other && token != self`. `view asset` in the `abi` section returns its address.

An `endpoint` says what is known about the other contract:

* `endpoint Asset using ERC20`: only the ABI. The contract may do anything, including calling back.
* `endpoint Source using Feed certified PriceFeed`: the contract is a verified package of the specification `PriceFeed`. What its invariants say about its answers is proved, not assumed.
* `endpoint Source using Feed assumed PositivePrice`: you accept a statement about its answers that nobody has proved.

```hence
interface Feed { view price(): UInt }
assumption PositivePrice of Feed { price() > 0 }

contract Tickets {
  endpoint Source using Feed assumed PositivePrice
  state feed: Source
  state sold, income: uint256
  invariant sold <= income

  constructor(source: Source) { feed = source }

  external payable buy(count: UInt) {
    let price = call feed.price()
    require paid == count * price
    sold += count
    income += paid
  }
}
```

Without the assumption a price of zero would break `sold <= income`, and the build would fail. An assumption can be declared next to an interface or inside a contract. Each of its conditions speaks about one answer. Names in the call stand for its arguments, as in `quote(n) <= 2 * n`. The source is rejected if no answer that fits is found. For a method with arguments this is a search over sample arguments, not a proof.

The certificate lists every assumption it uses. For a method without arguments it adds an answer that fits, as a `witness` that the assumption can be met. For other methods it adds a `sample`: arguments that were tried and an answer that fits them. From the first answer that breaks one it promises nothing. Everything before that answer stays guaranteed.

For a certified endpoint, give the driver the package of the other contract:

```sh unrun
hence build BoundShop.hence package --callee PriceFeed.hence feed-package
```

Repeat `--callee` for every certified contract, also for those that your callees rely on. All packages are proved together in one run. The certificate then holds under one condition, which the report lists under `deployment`: the contract behind the endpoint was created with the creation code of its package. The certificate cannot see this, so check the transaction that created that contract. The same runtime code is not enough, because other creation code can install it with a state that the specification never reaches. If somebody deploys your contract with a wrong address, only that deployment loses the guarantee.

An answer counts as proved only as far as the specification of the callee goes. If that callee has asked a third contract, nothing is known about what it heard there.

While a method is waiting for a call, every entry to your contract reverts, views included. This rules out reentrancy unless you allow it. Only if the waiting method is a view itself, other views still answer. To allow some, name them: `call receiver.onLoan(n) during (repay)`. The changes made so far are then stored before the call, so they have to satisfy the invariants at that point, and `repay` works with them. After such a call, expressions read the state that it left. The proof knows that the invariants hold in it, and that a field has its old value if no allowed method writes it, nor any method that calls of these allow in turn. If `repay` writes `fees`, a condition on `fees` from before the call has to be tested again. An allowed method can make calls of its own. While several calls are open, the latest one decides which methods may be entered.

`send(to, n)` pays ether. `self.balance` is the balance at entry, including `paid`. So `self.balance - paid`, the balance before the call, always has a value.

## A vault

Most of this page meets in a vault. People deposit a token and get shares, and every share is the same part of the assets:

```hence from=examples/core/Vault.hence
  entity Holder(owner: address) { shares: UInt }
  state asset: Asset
  state assets, supply: UInt
  invariant sum(Holder.shares) = supply
  invariant assets <= limit && supply <= limit * virtual
  invariant nondecreasing((assets + 1) / (supply + virtual))

  external deposit(amount: UInt) {
    let minted = max ? { minted * (assets + 1) <= amount * (supply + virtual) }
    require minted > 0 else "too little"
    require assets + amount <= limit && supply + minted <= limit * virtual else "full"
    receive amount of asset
    assets += amount
    supply += minted
    Holder(caller).shares += minted
    emit Deposit(caller, amount, minted)
    return minted
  }
```

The [whole file](../examples/core/Vault.hence) also has `redeem` and a method that pays in a gain. You find it in the examples that `hence examples` copies.

* **Rounding.** `minted` is the greatest number of shares that is worth no more than the deposit. With `min ?` and `>=` the vault would give away a part of a share, and the build would refuse it. [Troubleshooting](troubleshooting.md#a-condition-of-the-proof-is-open) shows how this looks.
* **The first deposit.** An empty vault has no price. `(assets + 1) / (supply + virtual)` always has one, as if one unit of the token and `virtual` shares, which belong to nobody, were there from the beginning. The vault declares `const virtual = 10^6`. Use the same formula for `minted`, for `redeem` and for the price in the invariant. A share is then a millionth of what it would be with one virtual share, so show six more decimals than the token has.
* **The inflation attack.** Whoever holds the first shares can raise their price with a gift. `minted` is rounded down, so a later depositor loses up to almost the price of one share, and a part of it goes to the attacker. With one virtual share, `(assets + 1) / (supply + 1)`, this can pay: deposit 1, give 4, four others deposit 5, 7, 8 and 10 for one share each, redeem for 6. No invariant excludes it, because that vault does what its specification says. With 10^6 virtual shares the attacker gains less than one unit of the token, under these premises: the vault was empty at the start, others make fewer than 10^6 deposits, and they neither redeem nor give. This bound is proved for steps written by hand from the formulas of the vault, not for this file, and the certificate does not contain it.
* **A least number of shares.** An argument `least` of `deposit`, with `require minted >= least`, protects against a price that changes while the transaction waits. Alone it does not stop the attack: whoever asks the vault for the number after the gift gets the low one and accepts it.
* **Limits.** Both fields can grow, so the vault declares `const limit = 10^30` and requires it where they grow. `supply` can become `virtual` times as large as `assets`, and so its limit is `limit * virtual`.
* **What the vault believes.** The vault counts `amount` after the token has answered `true`. It does not ask for its own balance. A token that keeps a fee, or changes balances by itself, can leave it with less than `assets`. The certificate promises nothing about the token, unless the endpoint is `certified`.

## ABI

The types give every method, event and error its signature. The `abi` section adds public values and lists the signatures that have to be different:

```hence
contract Market {
  enum Coin { dai, usdc }
  entity Member(owner: address) { points: UInt }
  state reserve: uint256[Coin]
  state feeRate: UInt
  invariant feeRate <= 100
  event Traded(address, Coin, UInt)

  external trade(i: Coin, amount: UInt) {
    reserve[i] += amount
    emit Traded(caller, i, amount)
  }

  abi {
    view balances = reserve, points = Member.points
    view fee = feeRate, decimals = 18
    fee(): uint8
    trade(int128, uint256)
    event Traded(indexed address, indexed int128, uint256)
  }
}
```

* `view name = value` lets everybody read a value. If the value is a whole table, its keys become parameters: here `balances(uint256)` and `points(address)`. A table is one field of an `entity` or a `relation`, such as `Member.points`. A whole record `Member` is not a value, so give each of its fields a view, or write a method: `external view member(m: Member) { return (m.points, m.joined) }`. `view x` is short for `view x = x`.
* A signature lists all types of one method, `constructor` or `event`. The number of values tells methods of the same name apart. `Interface.method(...)` does the same for a method of another contract.
* The types only change how a value travels. A `UInt` or a member of an `enum` can use any `uintN` or `intN`. If a value does not fit, the call reverts. A `UInt` can also use `(uint256, uint256)`, two words with the high one first. `string` can become `bytes32` in the result of a method that returns a written text. After `Interface.method(...)`, the result `bool?` accepts an empty answer as `true`.
* A call may encode its strings in any way that `abi.decode` of Solidity accepts: gaps, another order and shared bytes are fine, and the bytes after the last one of a string have no meaning. The call reverts if a position is 2^64 or more, if a string reaches behind the end of the calldata, or if it is longer than its type allows. Arguments cannot be arrays of strings.
* Without a signature, the first three addresses of an event are indexed. With one, exactly the values marked `indexed` are.

## Properties

An invariant is a part of the protocol: it can determine unknown values, and it limits which code is acceptable. A `property` only states what you expect to follow. It stands in a file of its own that imports the contract:

```hence verified file=examples/auto/Rules.hence
import "ShareLedger.hence"

property FairPrice of ShareLedger {
  nondecreasing(assets / issued)
}

property Backed of ShareLedger {
  each member: Member, member.units <= issued
}
```

A property has the same forms as an `invariant`. It never determines a `?`, never makes a call fail and does not change the contract. `hence prove FILE.hence` proves it from the specification alone, without any bytecode. The proof covers:

* the state right after the constructor;
* the state after every change that a method stores, whoever calls it, whatever other contracts answer, and in every state that the invariants and the property allow;
* the state that a method stores before a call with `during`, and every entry that arrives during that call;
* for `nondecreasing`, every single one of these changes, compared with the state just before it.

The proof does not cover states between two statements of a method. Nobody can see them: they are not stored yet. Lean checks the proof in its kernel, except for answers of Z3 or cvc5 and results of compiled code. The report counts them, and `--json` names them under `solvers` and `native`. The step from the text of the file to the specification always runs as compiled code, and the parser is trusted.

Such a proof says something about a contract only together with a verified package. Alone it does not show that the contract can exist. If the conditions of the constructor contradict each other, as in `require n > 5 && n < 3`, there is no state to look at, and every claim is proved. The proof also leaves out each call that would break an invariant, since the specification gives it no result. The compiler refuses both contracts. Without `--package` the script repeats this under its results, and with `--json` in the field `limits`.

With `--package PACKAGE` the property is also stated for the bytecode of a package that `hence build` made. The command verifies the package again and joins both results in one theorem: the claims hold for the state in the storage of the deployed contract, after its creation, before and after every transaction, and whenever a transaction to another contract calls it. The conditions are those of the certificate itself, including its bound on colliding hashes. The contract has to be the same in both. It cannot yet create other contracts, use a `certified` one or have assumptions about others. Without `--package` its properties can still be proved from the specification alone. A package that was built with `--clock N` needs the same option here, and then the claims hold as long as block times are below 2^N seconds. For a claim with `except` the theorem about the bytecode says nothing about single changes; the proof from the specification does.

If the proof fails, the report names the method. If it finds numbers and calls that break the claim, it prints both:

```text
Reversed of ShareLedger: open
  nondecreasing(issued / assets)
    fails in mint(uint256,uint256), ShareLedger.hence, line 24
      caller = 0, n = 1, limit = 1, due = 1
      issued 2 → 3, assets 1 → 2, Member.units[caller] 0 → 1
      these calls break it: constructor() by caller 3; then mint(2167613558, 1000000000000000001) by caller 4
```

Here the report goes on with an example in `withdraw` and one in `redeem`. The search looks at every method and shows each example that it finds. If there is one, the longer proofs do not start, so a method that is not listed can break the claim too.

The proof looks at one call at a time. It knows about the state before the call only what the invariants and the property itself say. So it can be that no sequence of calls leads to the numbers in the first two lines. That is why the report says `fails` only if it also has calls from the constructor on that break the claim. They are tried at random for a few seconds, and they start from a state of their own, so their numbers differ from those above. Without such calls the claim can be true or false, and the numbers are only a hint:

```text
Held of Deals: open
  sum(Deal.amount) = held
    is not proved in open(uint256), Deals.hence, line 8. One call would break it from this state, but no calls from the constructor on were found that do
      caller = 0, n = 0
      held 1, Deal.amount[count] 1 → 0, count 0 → 1
```

Here a deal has an amount although the counter has not reached its number. If your contract cannot get into such a state, add that fact as another line of the property. With `each d: Deal, count > d || d.amount == 0` this one is proved.

`nondecreasing(assets / issued) except (spoil)` leaves out the changes made by the method `spoil`. The report always prints the exceptions with the claim. It also lists the assumptions about other contracts that the proof needed.

## Upgrades

A contract can let one address replace its code. The next version states how the old storage becomes the new one, and one certificate then covers both versions and the step between them.

`upgradeable by manager` in the first version `Savings` says that the address in its field `manager` may replace the code. The second version says what every state of the first one becomes. `old.x` is the field `x` of the first version:

```hence from=examples/core/upgrade/SavingsV2.hence
import "Savings.hence"

contract SavingsV2 {
  upgrade from Savings {
    Member.points = old.Member.points
    supply = old.total
    basisPoints = 100 * old.percent
    admin = old.manager
    successor = zero
  }
  …
}
```

Every field of the new version needs a line, also if its name stays the same. A line depends only on the old state, not on the caller or the time, and an upgrade has no `require`. A field with a value for each account takes over a whole field with the same types or starts with `0`, because nothing can run over all accounts. A field that starts with `0` gets a place of its own. The certificate proves that the first version never writes there, so every entry is still zero when the upgrade comes. This holds under the same condition on hash collisions as the rest of the certificate, and that condition includes the hashes of the new field. An `enum` with the same name has to begin with the members that it had before. The report lists the old fields that no line reads, because the new version does not know their values, and the methods that it no longer has. Nothing clears the storage of such a field. Its slots keep the last values of the first version, unless a new field has the same slot, and the certificate says that the second version never changes them.

An upgrade is correct if three things hold for every state that the old invariants allow:

- every line has a value, so nothing is divided by zero and no subtraction falls below zero;
- the new state satisfies the new invariants;
- every view that both versions have gives the same answer before and after, or fails both times.

`upgrade from Savings except (bonus)` allows the answer of `bonus` to change.

The engine proves this from the two sources, without looking at the bytecode. If a line is wrong, the build names the line, the invariant or the view that fails.

Build the versions one after the other. The second build needs the package of the first one:

<!-- sh: hence examples && cp examples/core/upgrade/Savings*.hence . -->
```sh
hence build Savings.hence out/v1
hence build SavingsV2.hence out/v2 --callee Savings.hence out/v1
```

To upgrade, deploy the second package like any other contract. The manager then calls `upgradeTo(address)` on the first contract with the address of the new one. The contract keeps its address, its ether and its storage. The call converts the storage in the same transaction, and it fails as a whole if anything goes wrong. The constructor of the second version runs only for its own deployment and has no part in the upgrade.

The certificate of the second version covers every history that starts with the creation of the first one, with any code of others before, between and after the calls. It says that:

- the first version follows its source until the upgrade, and the second one follows its source afterwards;
- only the manager can upgrade, and only once;
- no field is missing in the state of either version: two valid states with the same storage have the same value in every field;
- the gas bound under `upgrade` in the report is enough for the whole upgrade, and `gasAfterUpgrade` of each method and of `receive()` is enough for a call after it. Such a call goes through the first version, so it needs more than `gas`, which is the bound for a contract that was created with the second package.

As for every contract, nothing is assumed about the code of others but that it cannot change the code and the storage of this account. An upgrade adds one condition, which the report lists under `deployment`.

**Deploy the second version yourself with the creation code of its package, or check before the upgrade that its account has had this code since an earlier transaction.** Other creation code can install the same bytes and use `SELFDESTRUCT`. If the upgrade is in the same transaction, the account disappears at its end. The upgraded contract then does nothing, and whoever created the account can put other code at its address and take the contract over. A [test](../scripts/test_core_upgrade.py) shows this on Anvil. The method that upgrades cannot see how the account was created.

In the two safe cases the account keeps its code under the rules of Cancun. The certificate shows that this code cannot remove or replace itself.

The report also shows an example under `upgrade`: arguments with which the first version can be created, and the account that can then upgrade it. This upgrade was run on the model of the EVM.

The manager can also name an address with other code. The method checks only that this code records itself as the next version. An account that delegates to the second version ([EIP-7702](https://eips.ethereum.org/EIPS/eip-7702)) has other code too, and its owner can change it at any time. So whoever may upgrade can install any code and is trusted with the whole contract. The report of the first version says this too, and its certificate claims nothing about the contract after such a step. A property that is proved for `Savings` holds as long as `Savings` runs.

Every contract with `upgradeable by` has the method `upgradeTo(address)`. The `abi` section can give it another name:

<!-- around: contract Named {
  state manager: address
  constructor() { manager = caller }
  upgradeable by manager
HERE
} -->
```hence part
abi {
  setImplementation(address) = upgrade
}
```

A version without `upgradeable by` is the last one. It still has the method, because the upgrade itself runs its code, but every later call of it fails.

The following is refused for now:

- a second version that can be replaced again, so there are at most two versions;
- a string in the storage of either version;
- a new field whose first key is longer than an address, such as `uint256`, if the first version stores its hashed fields under addresses or shorter keys;
- a version that calls other contracts or needs a loop, in either place;
- a record that keeps some of its fields for each account and drops others;
- `--library` for a version that replaces another one.

## When a call reverts

A call reverts only for a reason that the source implies: a false `require`, a debit that is not covered, an expression without a value, an unknown without a solution, a result that does not fit its type, malformed calldata, unexpected ether, a change inside a static call, a denied reentry or a failed external call. It also reverts when the caller provides too little gas. `hence explain` lists the conditions of every method.

### The data of a revert

| Reason | Data |
| --- | --- |
| `require c else NotEnough(n)` | The error with its values. Declare it with `error NotEnough(UInt)`, or without values as `error NoNotice()`. The parentheses are needed, also in `else NoNotice()` |
| `require c else "text"` | `Error(string)`, as in Solidity |
| Any other | None |

* A failed call to another contract reverts without data, and what that contract said is lost. So `require call token.transfer(to, n) else NotPaid()` gives `NotPaid()` if the token answers `false`, and no data if the token reverts.
* If the values of an error have no value themselves or do not fit their types, the call reverts without data.

If several reasons hold, the first one counts: the calldata and the ether, then the statements in the order of the text, with calls to other contracts in their places. Changes come last. So `x -= n` with too large an `n` loses against a `require` further down. Only a call with `during` checks the changes above it at once.

An expression without a value counts where it stands. `require a - b > 0 else TooSmall()` gives no data if `b` is greater than `a`, and neither does a `let left = a - b` above the `require`. Write `require a > b else TooSmall()` first.

Every method also needs a proved gas bound below the transaction limit, 16,777,216 by default. Its longest arguments have to fit too, with 40 gas for each byte. No statement runs over all accounts, so the cost of a call cannot grow with their number.

The engine proves every way through the branches of a method on its own, and branches in a row multiply: ten independent `if` make 1,024 ways. If the branches only choose numbers, write `let x = if a > 5 then 1 else 0` instead. Such a value makes no further way.

Entries that can be the same multiply as well. If a method pays into the accounts of several people, any two of them may be one person, and the engine proves each combination: 5 for three people, 52 for five, 203 for six, 4,140 for eight. A condition such as `require a != b` rules combinations out.

Both numbers together make at most 1,024 cases for one method or constructor. A method with more is refused at once, and the report names the lines. Near this limit a proof can take an hour and a half on four threads, and 13 GB of memory. Let such a method handle fewer people in one call, or let each person claim on their own.

# Invariants

An invariant is a condition on the fields that holds between any two calls. It is what the contract promises to everybody, whatever they call and in which order.

```hence verified
contract Club {
  enum Class { junior, senior }
  entity Member(owner: address) { units: uint256 since: uint256 }
  state issued: uint256
  state limit, used: UInt[Class]

  invariant issued <= 10^24
  invariant sum(Member.units) == issued
  invariant each m: Member, m.units == 0 || m.since > 0
  invariant each k in Class { limit[k] <= 10^24 && used[k] <= limit[k] }

  constructor() {
    limit[junior] = 100 * 10^18
    limit[senior] = 1000 * 10^18
  }

  external join(class: Class, units: UInt) {
    require now > 0 && used[class] + units <= limit[class] && issued + units <= 10^24
    Member(caller).units += units
    Member(caller).since = now
    used[class] += units
    issued += units
  }
}
```

## What an invariant promises

Every invariant holds

* after the constructor,
* after every successful call, whoever makes it,
* before a call with [`during`](calls.md), when the changes so far are stored and others may enter.

**An invariant is no check at run time.** It never makes a call revert, with [one exception](#an-invariant-that-determines-a-field). If a call could break it, the source contradicts itself, and the build refuses it with an example:

```hence unproved
contract Course {
  state members, seats: uint256
  invariant members <= seats

  constructor(n: uint256) { seats = n }
  external join() { members += 1 }
}
```

```text
Rejected  condition
  join(), line 6, success …
    The call can break the invariant in line 3: members <= seats
    For example with
      caller = 0
      members …
```

Decide what the contract is meant to do in this case. Mostly this is a condition for the caller, `require members < seats`.

Inside of a method the invariant does not need to hold after each line. [All changes happen at once](methods.md#all-changes-happen-at-once), so there is no state between two lines.

Meaning: [`Valid`](../../Hence/Core/Spec/Meaning.lean) says that a state satisfies all types and invariants. [`commit`](../../Hence/Core/Spec/Meaning.lean) has no answer for a change that leads to another state.

## Conditions on the fields

`invariant c` takes any [condition](expressions.md#conditions) on the fields. It can use constants, `if`, `sum k in Side { … }` and every `function` that only reads fields.

It cannot use the caller, the payment or the time, because these change without a call of a method:

```hence refused
contract Sale {
  state end: uint256
  invariant now <= end
}
```

```text
line 3: an invariant depends only on the fields of the contract, and now is not one of them
```

A rule about the current call is a `require`. What the contract can say about its ether is [below](#the-ether-that-the-contract-owes).

**A condition without a value is broken.** Before the first call every field is empty, so `total / count <= 100` divides by zero there. Write `count == 0 || total / count <= 100`, or `total <= 100 * count`, which has a value in every state.

Meaning: [`Rule.holds`](../../Hence/Core/Spec/Syntax.lean), and [`Rule.Holds`](../../Hence/Core/Spec/Meaning.lean) says when it is true.

## A condition for every record

`invariant each m: Member, c` says that `c` holds for every record of an `entity`. In `c`, `m.units` is a field of the record, and `m` its key.

`invariant each k in Class { c }` is the same for the members of an `enum`. Both together cover every member for every record:

<!-- around: contract Limits {
  enum Class { junior, senior }
  entity Member(owner: address) { units: UInt[Class] }
  HERE
} -->
```hence part
invariant each m: Member, each k in Class { m.units[k] <= 100 }
```

`each` stands at the beginning and covers the whole condition. For a part of a condition over an `enum`, count: `sum k in Class { if ok[k] then 1 else 0 } == 2`.

An entry of a `relation` has several keys, and `each` gives a name to every one of them, in the order of the `relation`:

<!-- around: contract Credit {
  entity Pool(id: UInt) { most: uint256 }
  relation line(Pool, address) { limit: uint256 drawn: uint256 }
  HERE
} -->
```hence part
invariant each p: Pool, who: address, line(p, who).drawn <= line(p, who).limit
invariant each p: Pool, who: address, line(p, who).limit <= p.most
```

The second line also uses a field of the pool. One such field for all entries is a good way to bound them.

A name behind `each` has to be new: it cannot be that of a constant, a field, a `relation` or a member of an `enum`.

A rule about two records at a time, such as "no two members have the same number", cannot be written yet. Often a field between them helps:

```hence refused
contract Book {
  entity Buyer(owner: address) { bid: uint256 }
  entity Seller(owner: address) { ask: uint256 }
  invariant each b: Buyer, s: Seller, b.bid <= s.ask
}
```

```text
line 4: a rule about two records cannot be written yet, only one about the entries of a table with the keys b, s. A field between the records can help, as in each a: A, a.x <= most and each b: B, most <= b.y
```

Meaning: [`Rule.every`](../../Hence/Core/Spec/Syntax.lean). For an `enum` the reader writes one invariant for each member.

## The sum over all records

`invariant sum(Member.units) == issued` says that the units of all members together are `issued`. One field of all records stands in the parentheses, and an expression on the other side of `==`.

* Each record counts once. There is one for every value of the key, also if nobody has used it.
* `sum(limit)` for a `relation limit(A, B): UInt` adds up all its entries, and `sum(limit.amount)` one of its fields.
* If the field has one value for each member of an `enum`, all of them are added. For the sum of one class use [the general form](#the-sum-over-a-part-of-the-records), `sum m in Member { m.units[Class.junior] } == juniors`.

The sum stands alone on one side of `==`. The only other form is [a sum that the ether covers](#the-ether-that-the-contract-owes). For a limit, limit the total:

```hence refused
contract Shares {
  entity Member(owner: address) { units: uint256 }
  invariant sum(Member.units) <= 10^24
}
```

```text
line 3: a sum over records stands in an invariant, alone on one side of ==, as in sum(Member.shares) == total, or alone before <= self.balance. For a limit, keep the sum in a field and limit that field, total <= 100
```

No code computes the sum. Each method that changes `units` has to change `issued` too, either by an amount or with `issued = ?`. A sum also says that no record has more than the total. So with `Member(caller).units -= n`, the debit `issued -= n` is always covered.

Meaning: [`Rule.sum`](../../Hence/Core/Spec/Syntax.lean), and [`Adds`](../../Hence/Core/Spec/Meaning.lean) defines the sum over all objects.

## The ether that the contract owes

`invariant sum(Saver.balance) <= self.balance` says that the contract always has the ether that belongs to its savers. This contract forgets that it has paid:

```hence unproved
contract Purse {
  entity Saver(who: address) { balance: uint256 }
  invariant sum(Saver.balance) <= self.balance

  external payable put() { Saver(caller).balance += paid }

  external take() { send(caller, Saver(caller).balance) }
}
```

```text
take(), line 7, success 3.3
    The call can leave less ether than it owes, against the invariant in line 3: sum(Saver.balance) <= self.balance
```

The second `take` would pay with the ether of the others. With the missing line Hence proves that the ether of every saver is always there:

```hence verified
contract Purse {
  entity Saver(who: address) { balance: uint256 }
  invariant sum(Saver.balance) <= self.balance

  external payable put() { Saver(caller).balance += paid }

  external take(amount: uint256) {
    Saver(caller).balance -= amount
    send(caller, amount)
  }
}
```

* **On the left stands an amount or one sum.** An amount is any expression on the fields, such as `held + fees` or `if settled then 0 else highest`. To add something to a sum, keep the sum in a field: `invariant sum(Saver.balance) == held` and `invariant held + fees <= self.balance`.
* **There is one such line in a contract.** It names everything that the contract owes, since the same wei cannot pay two debts.
* **It is always a lower limit.** Anybody can send ether to a contract without a call, so it can have more than it knows about.
* **It holds whenever others look.** That is before and after each call, and also while the contract calls somebody and leaves methods open with [`during`](calls.md#while-a-call-is-running). So what goes out with such a call has to leave the books before it.
* **`paid` is there from the first line of the method.** A constructor starts with what is paid to it. If it accepts nothing, the amount has to be 0 at the beginning.

The proof uses the line too. If the contract owes `amount` to a saver, it has it, and `send` fails only if the receiver refuses.

Such a certificate rests on one more assumption, and the report names it: no transaction is sent by an account that holds the code of the contract. [Trust](../trust.md#what-has-to-be-right) says why this is so on Ethereum. A contract with [upgrades](upgrades.md) cannot have this line yet.

Meaning: [`Backs`](../../Hence/Core/Spec/Meaning.lean) says that some ether is enough, and [`Package.At`](../../Hence/Core/Sound/Calls.lean) that the contract has it.

## The sum over a part of the records

With names for the keys, a sum can take any expression, and `each` in front of it gives one sum for every record:

```hence verified
contract Pools {
  entity Pool(id: uint256) { total: uint256 }
  relation units(Pool, address): uint256
  invariant each p: Pool, sum who in address { units(p, who) } == p.total

  external join(p: Pool) {
    units(p, caller) += 1
    p.total += 1
  }

  external move(from: Pool, to: Pool) {
    units(from, caller) -= 1
    from.total -= 1
    units(to, caller) += 1
    to.total += 1
  }
}
```

Each pool has a total of its own here. If `move` forgot one of its four lines, Hence would refuse the contract, and so it would if a line named the wrong pool.

* Behind `in` stands an `entity`, or the type that the key has in its declaration.
* `if` counts or adds only some records, as in `each o: Owner, sum t in Token { if t.owner == o && t.owner != zero then 1 else 0 } == o.count`.
* Sums can stand in each other: `sum p in Pool { sum who in address { units(p, who) } } == all`.

Three limits have to do with the records that nobody has used. There are more of them than anybody can count, and their fields are `0`:

**An unused record adds nothing.** So the expression has to be `0` if all its fields are `0`. In the count above `t.owner != zero` is needed for this reason. Without it every number that no token has would count for the owner `zero`.

**An unused record has a value.** `units(p, k) * (10 / k)` is refused for a number `k`: `k = 0` is a key like any other, and there it divides by zero. So the sum would have no value in any state. Write `if k == 0 then 0 else 10 / k`.

**Every field in the sum has all of its keys.** `units(p, who) * p.price` is refused, because a new price would change the summands of all people at once. Write `p.price` on the other side of `==`.

A method may change several summands of one sum. It can also leave one of them or the total to the rule, as in `p.total = ?`.

The list of reasons to revert does not use these sums yet. It can name `Owner(caller).count at entry does not cover all debits`, although the rule excludes it.

Meaning: [`Rule.sum`](../../Hence/Core/Spec/Syntax.lean) has the keys in front of the sum, those of the sum, the summand and the total. [`Rule.Holds`](../../Hence/Core/Spec/Meaning.lean) says that for all keys in front the summand has a value for every key of the sum, and that these values add up to the total.

## A fraction that never falls

`invariant nondecreasing(assets / shares)` compares the state after a call with the state before it: no call lowers the fraction. It is the usual promise of a share price.

```hence verified
contract Pot {
  entity Holder(owner: address) { shares: uint256 }
  state assets, issued: uint256
  invariant sum(Holder.shares) == issued
  invariant nondecreasing((assets + 1) / (issued + 1))

  external payable enter() {
    let n = max ? { n * (assets + 1) <= paid * (issued + 1) }
    Holder(caller).shares += n
    issued += n
    assets += paid
  }

  external leave(n: UInt) {
    let out = max ? { out * (issued + 1) <= n * (assets + 1) }
    Holder(caller).shares -= n
    issued -= n
    assets -= out
    send(caller, out)
  }
}
```

The fraction is compared exactly, without rounding. So no other division can stand in it:

<!-- around: contract Price { state assets, shares, price: uint256
  HERE } -->
```hence refused part
invariant nondecreasing(assets / shares * price)
```

```text
nondecreasing compares one exact fraction, but a division inside of it rounds. Write a * c / b for a / b * c, and a / (b * c) for a / b / c
```

`0 / 0` is not compared with anything. Once all shares of `nondecreasing(assets / shares)` are gone, the next price can be lower. If the shares are zero and the assets are not, the fraction counts as greater than every number. Then no call can create the first share, because every price would be lower. `(assets + 1) / (shares + 1)` has neither problem.

`nondecreasing(epoch)` works for a single number. The constructor has no state before it, so the rule begins with the first call.

Meaning: [`Rule.grows`](../../Hence/Core/Spec/Syntax.lean), and [`Rule.Keeps`](../../Hence/Core/Spec/Meaning.lean) compares the two states.

## What the build knows about earlier calls

For the build, the invariants are all that is known about the state before a call. It considers every state that satisfies them, also one that no order of calls can reach. So a fact about the contract that follows only from its history has to be written down.

The usual case are records with a number. Here the money of all deals is `held`:

```hence unproved
contract Deals {
  entity Deal(id: UInt) { buyer: address amount: uint256 }
  state count, held: uint256
  invariant sum(Deal.amount) == held

  external payable open() {
    let d = Deal(count)
    d.buyer = caller
    d.amount = paid
    held += paid
    count += 1
  }
}
```

```text
    The call can break the invariant in line 4: sum(Deal.amount) == held
    For example with
      caller = 0
      Deal.amount[0] 1 → 0, …
```

In this example the deal with the next number already has an amount, which `open` overwrites. That never happens, but the source does not say so. One line does:

<!-- hence verified
contract Deals {
  entity Deal(id: UInt) { buyer: address amount: uint256 }
  state count, held: uint256
  invariant sum(Deal.amount) == held
  invariant each d: Deal, count > d || d.amount == 0

  external payable open() {
    let d = Deal(count)
    d.buyer = caller
    d.amount = paid
    held += paid
    count += 1
  }
}
-->
<!-- around: contract Deals {
  entity Deal(id: UInt) { buyer: address amount: uint256 }
  state count, held: uint256
  HERE } -->
```hence part
invariant each d: Deal, count > d || d.amount == 0
```

Three more facts that a source often has to state:

* **A limit.** A `UInt` that can grow without end does not fit the storage. `invariant issued <= 10^24` limits it, and the total of a sum limits every record in it.
* **A comparison of two totals.** `invariant filled <= ordered` mostly needs the same for each record, `invariant each o: Order, o.filled <= o.size`.
* **The order of two times.** The build does not know that a time in a field lies in the past, see [Time](expressions.md#time).

If an invariant is only there to help and nobody has to rely on it, it still belongs to the contract. A rule that should follow without helping is a [property](../checking/properties.md).

Meaning: [`Package.At`](../../Hence/Core/Sound/Calls.lean) says what is known about the account between two calls.

## An invariant that determines a field

With `x = ?`, the invariants determine the new value of a field, and here they can make a call revert: if they allow no value, it fails without data. [Unknown values](unknowns.md#a-field-that-the-invariants-determine) has the rules.

An equation such as `invariant free + used == 10000` determines each of its fields from the others. The compiler may then store only one of them, see [Where the values are stored](state.md#where-the-values-are-stored).

Meaning: [`Solution`](../../Hence/Core/Spec/Meaning.lean).

# Expressions

An expression says which value is meant. It changes nothing, and it reads every field as it was before the call.

```hence verified
contract Rewards {
  enum Side { buy, sell }
  const DAY = 86400
  entity Trader(owner: address) { volume: uint128[Side] since: uint256 }

  function total(t: Trader) = sum s in Side { t.volume[s] }
  function days(t: Trader) = if t.since == 0 then 0 else (now - t.since) / DAY

  external trade(side: Side, amount: UInt) {
    let me = Trader(caller)
    require amount > 0
    if me.since == 0 { me.since = now }
    me.volume[side] += amount
  }

  external view reward(t: Trader) = total(t) * days(t) / 1000
}
```

## Numbers

A number is a natural number of any size. **Arithmetic is exact and never wraps**, also far beyond 2^256.

| Expression | Value |
| --- | --- |
| `a + b`, `a * b` | Sum and product |
| `a - b` | The difference. It has no value if `b > a` |
| `a / b` | The quotient, rounded down. It has no value if `b == 0` |
| `a % b` | What the division leaves over. It has no value if `b == 0` |
| `a ^ b` | The power. `0 ^ 0` is 1 |

A limit applies only where a value is stored, returned, logged or passed to another contract. [Types](types.md) says which one. So `a * b / c` needs no care about the size of `a * b`.

Every `/` rounds, and so does every quotient in the middle of a formula. Multiply first and divide last. `amount / 1000 * 3` can be almost 3 too low, and `amount * 3 / 1000` less than 1. A quotient of two constants that is 0, as in `1 / 10 * PRICE`, is refused. To round up, write `(a + b - 1) / b`, or state the condition with [`min ?`](unknowns.md).

Meaning: [`Op.apply`](../../Hence/Core/Spec/Meaning.lean) has one line for each operator.

## Expressions without a value

`a - b` with `b > a` and a division by zero have no value, and neither has an expression that uses them. **The call then reverts without data.** So a debit needs no `require` of its own:

```hence verified
contract Purse {
  state balance: uint256

  external payable add() { balance += paid }
  external split(people: UInt) {
    let share = balance / people
    balance = balance - share * people
    return share
  }
}
```

`split(0)` reverts, because `balance / people` has no value.

Only what is needed has to have a value:

* `if c then a else b` needs `c`, and of the other two only the chosen one.
* `a && b` needs `b` only if `a` is true, and `a || b` only if `a` is false. So `b > 0 && a / b > 1` always has a value, and `a / b > 1 && b > 0` has none for `b == 0`.
* `x[i]` needs the chosen member. A `sum` or `product` needs all of them.

`hence explain` and the report list every place where a method can revert for this reason.

In an [invariant](invariants.md) nothing reverts. There, a condition without a value counts as broken.

**The order in which the parts of an expression are computed makes no difference.** An expression changes nothing, and a part without a value makes the call revert without data, whichever comes first. Only `&&`, `||` and `if` leave a part out.

Meaning: [`Expr.eval`](../../Hence/Core/Spec/Meaning.lean), where such an expression gives `none`.

## Conditions

A condition is `true` or `false`, a value of type `bool`. It can be stored, returned and passed on like every other value.

| Expression | Operands |
| --- | --- |
| `a == b`, `a != b` | Two single values of one type |
| `a < b`, `a <= b`, `a > b`, `a >= b` | Two numbers |
| `!p`, `p && q`, `p \|\| q` | Conditions |

A record can be compared with its key, as in `ticket.owner == caller`, and a member of an `enum` with its number. An address is no number, so it is compared with `zero` and not with 0:

<!-- around: contract Shop { state owner: address
  external f() { HERE } } -->
```hence refused part
require owner != 0
```

```text
address and a number cannot be compared. The empty address is `zero`
```

For all members of a finite set, write the comparison inside of `sum`, or name the members: `x[buy] == y[buy] && x[sell] == y[sell]`.

There is no `=>`. Write `!p || q` for "if `p`, then `q`".

Meaning: A condition is a number, 1 for true and 0 for false. [`Expr.True`](../../Hence/Core/Spec/Meaning.lean) says when one holds.

## Order of operators

Parentheses always decide. Without them, the operator that stands higher in this table takes its operands first:

| Operators | Several of them in a row |
| --- | --- |
| `x[i]`, `x.field`, `f(x)` | From the left |
| `!` | `!a.b` is `!(a.b)`, and `!p == q` is `(!p) == q` |
| `^` | From the right: `a ^ b ^ c` is `a ^ (b ^ c)` |
| `*`, `/`, `%` | From the left: `a / b * c` is `(a / b) * c` |
| `+`, `-` | From the left: `a - b + c` is `(a - b) + c` |
| `==`, `!=`, `<`, `<=`, `>`, `>=` | An error, see below |
| `&&` | From the left |
| `\|\|` | From the left |
| `if c then a else b` | Everything after `else` belongs to it: `if c then a else b + 1` adds 1 only in the second case |

Two comparisons in a row need a word that joins them:

<!-- around: contract Range { external f(a: UInt, b: UInt, c: UInt) { HERE } } -->
```hence refused part
require a < b < c
```

```text
comparisons cannot be chained. Write a < b && b < c for a < b < c
```

An `if` can also stand after an operator, as in `n + if c then a else b`. Its last part again reaches as far as it can, up to the closing parenthesis, comma or brace.

No number is negative, so there is no `-a`.

**See how a source was read.** `hence build` and `hence verify` print the conditions that have fewer parentheses than their meaning, with all of them:

```text
How the source was read, with all parentheses
  Payout.hence, line 10: min ? { (cost * ((3 * part) + rest)) >= (3 * part * cash) }
```

The list has every `invariant`, `require`, `where` and `if`, every condition behind a `?`, and the values that multiply a rounded quotient, such as `amount / 1000 * 3`. A `let` that names a condition is always in the list, also without missing parentheses, because the reasons to revert show only its name. Compare it with what you meant, because a certificate is about the source as it was read.

Meaning: none, the reader decides the order. The rules stand above `Expression` in the [grammar](hence.ebnf).

## A value that depends on a condition

`if c then a else b` is `a` if `c` is true, and `b` otherwise. Both have the same type, and `else` is always there. There is no `min` or `max` of two numbers, so write `if a < b then a else b`:

```hence verified
contract Cap {
  state left: uint256
  constructor() { left = 1000 }

  external take(wanted: UInt) {
    let n = if wanted < left then wanted else left
    left -= n
    return n
  }
}
```

A name inside of braces is something else: `if c { … } else { … }` chooses [statements](methods.md#branches).

Meaning: [`Expr.ite`](../../Hence/Core/Spec/Syntax.lean).

## The current call

| Expression | Value |
| --- | --- |
| `caller` | The address that calls the method |
| `paid` | The ether that came with the call, in wei. Only a method that accepts ether can use it |
| `now` | The time of the block, in seconds |
| `self` | The address of this contract |
| `self.balance` | The ether of this contract at the beginning of the call, with `paid` in it |

They have the same value everywhere in a method, also behind a call to another contract. A constant cannot use them. An invariant can use only `self.balance`, to say [what the contract owes](invariants.md#the-ether-that-the-contract-owes).

`caller` can be a contract. The language has no word for the account that signed the transaction, for the number of the block, or for the ether and the code of another account.

Nothing else can have the name `caller`, `paid` or `now`, so `require caller == owner` always asks who calls, and `held += paid` always counts the payment.

Meaning: [`Ctx`](../../Hence/Core/Spec/Flow.lean) has the five values.

### Time

`now - start` has no value if `start` lies in the future. If no call can store a time that is later than its own block, this never happens, because block times do not decrease. The build finds such fields by itself, and the report leaves out the reasons to revert that would need them to be in the future. It says how many it left out. The code still checks them.

Two things follow for your source:

* **An invariant does not know the order of block times.** Take `invariant until <= from + 100` and a method that writes `from = now` and leaves `until` as it is. If the new `from` were less than the old one, the rule could break. So the method needs a `require from <= now`, even if `from` never gets another value than `now`.
* **A deadline can be later than the last EVM timestamp.** In the [Epoch example](../../bench/studies/Epoch.hence), the constructor sets `cutoff = now + 60 * 86400`. At the largest block time the sum needs 257 bits. The compiler keeps the carry, so `now < cutoff` still holds. If the specification instead sends that sum through a `uint256` event or result, the call must revert when it does not fit.

The default certificate covers every EVM block time. The optional `--clock N` adds [`Package.Timed`](../../Hence/Core/Sound/Package.lean), an assumption that block times stay below 2^N. Use the same option for both `build` and `verify`. The report records the assumption under `clock`.

## Finite sets

A value of type `UInt[Side]` has one member for each member of the `enum`, and `x[k]` is one of them. These expressions run over a finite set:

| Expression | Value |
| --- | --- |
| `sum k in Side { e }` | The sum of `e` over all members `k` |
| `product k in Side { e }` | The product |
| `each k in Side { e }` | One value `e` for each member |
| `[a, b, c]` | The members one by one, in the order of the `enum` |

```hence verified
contract Votes {
  enum Seat { first, second, third }
  const weight[Seat] = [1, 1, 2]
  state owner: address[Seat]
  state yes: bool[Seat]

  constructor(owners: address[Seat]) { owner = owners }

  external vote(seat: Seat) {
    require owner[seat] == caller
    yes[seat] = true
  }

  external view passed() = sum k in Seat { if yes[k] then weight[k] else 0 } >= 3
  external view shares(amount: UInt) {
    let part = amount * weight / 4
    return part
  }
}
```

To count, add up ones: `sum k in Seat { if yes[k] then 1 else 0 }`.

**Arithmetic works member by member.** In `amount * weight / 4`, every member of `weight` is multiplied and then divided. Two such values need the same `enum`. A comparison takes single values only.

Nothing runs over all accounts or up to a number of the caller, because the gas of a method has a limit that is proved. The one exception is the [sum over all records](invariants.md) in an invariant, which no code has to compute.

Meaning: none, the reader writes out the members one by one. See [`Globals.term`](../../Hence/Core/Spec/Resolve.lean).

## Constants

`const FEE = 3` gives a value a name. It has no type: the value says what it is.

```hence verified
contract Prices {
  enum Coin { dai, usdc }
  const DAY = 24 * 60 * 60
  const WEEK = 7 * DAY
  const unit[Coin] = [1, 10^12]
  const TREASURY = 0x1f9840a85d5aF5bf1D1762F925BDADdC4201F984

  external view worth(coin: Coin, amount: UInt) = amount * unit[coin]
  external view next(time: UInt) = (time / WEEK + 1) * WEEK
  external view treasury() = TREASURY
}
```

A constant uses numbers, texts, addresses, `true`, `false`, members of an `enum` and the constants that are declared above it. Its number can be computed with `+`, `-`, `*`, `/` and `^`, but not with `%`. It cannot depend on a field or on the call.

Meaning: none, the reader puts the value in the place of the name.

## Formulas

`function name(x, y) = e` gives a formula a name. It has parameters, also none, and it is used as `name(a, b)`:

```hence verified
contract Payroll {
  entity Payee(owner: address) { weight: uint64 taken: uint256 }
  state income: uint256

  function due(p: Payee) = income * p.weight / 1000 - p.taken
  function isOpen(p: Payee) = p.weight > 0 && due(p) > 0

  receive() { income += paid }

  external claim() {
    let me = Payee(caller)
    require isOpen(me)
    let amount = due(me)
    me.taken += amount
    send(caller, amount)
  }
}
```

* A formula can use the fields, `caller`, `paid`, `now`, `self` and other formulas, in any order of declaration, but not itself.
* A parameter can have a type, which then has to fit. For a number this is `UInt`. Without a type it takes any value.
* It holds one expression, and no `let`, no `?` and no call. A [`transition`](methods.md#transitions) can hold these.
* It is a part of the specification only. To let others ask for its value, write `external view due(p: Payee) = …` or use the [`abi` section](abi.md).

Meaning: none, the reader puts the formula in the place of its name.

## What the language does not have

A hash, the check of a signature, `min` and `max` of two numbers, bit operations, and numbers with a sign or a fraction. For a hash or a signature, [ask another contract](calls.md). For a fraction, choose a unit, such as 10^18 for one.

Meaning: none.

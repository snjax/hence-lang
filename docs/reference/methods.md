# Methods

A method says for which calls something happens, how the fields change, and what the caller gets. It is no program: there is no order in which fields are written, and no loop.

```hence verified
contract Tickets {
  const PRICE = 10
  entity Guest(owner: address) { tickets: UInt }
  state sold, left: UInt
  invariant sold + left == 1000
  invariant sum(Guest.tickets) == sold

  event Bought(address, UInt)
  error SoldOut(UInt)

  constructor() { left = 1000 }

  external payable buy(count: UInt) {
    require count <= left else SoldOut(left)
    require paid == count * PRICE else "wrong price"
    let rest = left - count
    Guest(caller).tickets += count
    sold += count
    left = rest
    emit Bought(caller, count)
    return rest
  }

  external ticketsOf(guest: Guest) = guest.tickets
}
```

## Declaration

`external NAME(PARAMETERS) { STATEMENTS }` declares a method that anybody can call. `external NAME(PARAMETERS) = VALUE` is short for a body with one `return`.

```ebnf
Method      = "external" [ "view" ] [ "payable" ] name Parameters [ Results ] [ "where" Expression ]
              ( "=" Value | Block ) .
Parameters  = "(" [ name ":" Type { "," name ":" Type } [ "," ] ] ")" .
Results     = ":" ( Type | "(" [ Type { "," Type } [ "," ] ] ")" ) .
```

| Part | Meaning |
| --- | --- |
| `external buy(count: UInt)` | Every parameter has a [type](types.md). It is a name for the argument and never changes |
| `external view quote(n: UInt)` | A promise that is checked: the source is rejected if the method changes a field, logs an event, sends ether, creates a contract, or calls a method that is not a `view` |
| `external payable buy(count: UInt)` | The method accepts ether. `paid` is the amount. Without `payable`, a call with ether reverts |
| `external quote(n: UInt): UInt` | The types of the results. They can be left out, because the `return` determines them |
| `external pick(n: UInt) where n < 10 { … }` | Short for `require n < 10` as the first statement |

`view` and `payable` stand in this order. A method without `payable` that does none of these things is a `view` in the ABI also without the word.

Two methods can have the same name if their parameters differ in the ABI. The [`abi` section](abi.md) can give a method other types there.

Meaning: [`Method`](../../Hence/Core/Spec/Syntax.lean) is a method, and [`Method.flow`](../../Hence/Core/Spec/Meaning.lean) is what it does.

## All changes happen at once

The body describes one step from the state before the call to the state after it. **Every expression reads the state before the call.**

```hence verified
contract Pair {
  state a, b: uint256

  external set(x: uint256, y: uint256) {
    a = x
    b = y
  }

  external swap() {
    let old = a
    a = b
    b = old
  }
}
```

A line that reads a field below a line that changes it would get the old value, although it looks like the new one. So it is refused, in every place: in a `require`, a change, an `emit`, a payment and a `return`.

```hence refused
contract Pair {
  state a, b: uint256

  external swap() {
    a = b
    b = a
  }
}
```

```text
line 6: this line reads a, but line 5 has already changed a. All changes happen together at the end, so this would be the old value. Read it before that change, or name the new value, as in let after = x + n
```

Read the field above the change, as `let old = a` does, or give the new value a name, as `rest` in the example `buy`. A text that is accepted therefore means the same whether you read it from top to bottom or all at once.

* `x += n` and `x -= n` read nothing. Several of them can follow each other.
* Two entries of a table can be the same one, unless their keys are two different constants, such as `reserve[usdc]` and `reserve[dai]`. So `Guest(b).tickets` cannot be read below a change of `Guest(a).tickets`, also if a `require` says `a != b`.
* What a formula or a [`transition`](#transitions) reads and changes counts at the line that uses it.
* A change in one branch of an `if` does not matter for the other branch, but it does for the lines below the `if`.

Only a call or a payment with [`during`](calls.md#while-a-call-is-running) divides a method into two steps. The changes above it are stored first, and expressions below it read the state that the call has left.

If a call fails, nothing has happened: no field changes, no event is logged, and no ether moves.

Meaning: [`Frame`](../../Hence/Core/Spec/Meaning.lean) holds the state from before the call beside the list of changes, and [`commit`](../../Hence/Core/Spec/Meaning.lean) applies them all together.

## Change a field

```ebnf
Change      = Place ( ( "=" | "+=" | "-=" ) Value | "=" Unknown [ "{" Expression "}" ] ) .
Place       = name [ Arguments ] { "[" Expression "]" | "." name } .
Value       = Expression | Call | Create .
```

| Statement | The new value |
| --- | --- |
| `x = v` | `v` |
| `x += v` | The old value and all the credits of this call, less all its debits |
| `x -= v` | The same. All debits together must not exceed the old value, otherwise the call reverts |
| `x = ?`, `x = min ?`, `x = max ?` | What the invariants determine, see [Unknown values](unknowns.md) |

The left side is a field: `total`, `Guest(caller).tickets`, `reserve[usdc]` or `allowed(from, to).until`. `+=` and `-=` need a number.

Credits and debits of one field add up, also if two names mean the same record. So a transfer needs no special case for a payment to oneself:

```hence verified
contract Token {
  entity Holder(owner: address) { balance: UInt }
  state supply: UInt
  invariant sum(Holder.balance) == supply
  invariant supply <= 10^30

  constructor() {
    Holder(caller).balance = 10^24
    supply = 10^24
  }

  external transfer(to: Holder, amount: UInt) {
    Holder(caller).balance -= amount
    to.balance += amount
    return true
  }
}
```

If `to` is the caller, the balance stays the same. The caller still needs the `amount`: **a debit is covered by the old value alone**, never by a credit of the same call.

An assignment excludes any other change of the same field. The source is rejected if one way through the method certainly has both:

```hence refused
contract Reset {
  state x: uint256

  external f(n: uint256) {
    x = 0
    if n > 5 { x = n }
  }
}
```

```text
line 6: f changes x twice on one way, here and in line 5. All changes happen together at the end, so an assignment excludes any other change
```

Write `if n > 5 { x = n } else { x = 0 }`. If it depends on the values whether two changes meet, as for `Holder(a).balance = 1` and `Holder(b).balance = 2`, the build has to prove that they do not, for example from `require a != b`.

A new value that does not fit the type of its field makes the call revert. A `UInt` has no such limit. If one can outgrow a word of the storage, the [build refuses the source](state.md#fields).

Meaning: [`Change`](../../Hence/Core/Spec/Syntax.lean) is one change, [`result`](../../Hence/Core/Spec/Meaning.lean) the new value of a field, [`funded`](../../Hence/Core/Spec/Meaning.lean) the rule for debits and [`clash`](../../Hence/Core/Spec/Meaning.lean) the one for assignments.

## Conditions

```ebnf
Require     = "require" ( Expression | Asked ) [ "else" ( string | "invalid" | name Arguments ) ] .    // `invalid()` is an error of that name
```

`require c` makes the call revert unless `c` is true. `else` says what the caller learns:

<!-- around: contract Checks {
  state balance, end: uint256
  error NotEnough(UInt)
  external f(amount: UInt) {
HERE
} } -->
```hence part
require amount > 0
require amount <= balance else NotEnough(balance)
require now < end else "too late"
```

`NotEnough` is an [`error`](abi.md) of the contract. Its parentheses are needed also without values, as in `else TooLate()`. A text can hold only printable ASCII. Without `else`, the revert has no data.

`else invalid` stands without parentheses and describes code that exists already: some old contracts end such a call with the instruction INVALID, which takes all gas and returns no data. The compiler never writes such code, so `build` refuses it. `else invalid()` is an error of your own with this name.

If several conditions are false, the first one in the text decides about the data. A condition without a value, such as `a / b > 1` for `b == 0`, reverts without data, also if it has an `else`. [When a call reverts](reverts.md) has the whole order.

`require` followed by a [call](calls.md) needs the result `true`, as in `require call token.transfer(to, n)`.

Meaning: [`Step.require`](../../Hence/Core/Spec/Syntax.lean), and [`Reason.eval`](../../Hence/Core/Spec/Meaning.lean) for the data.

## Names for values

```ebnf
Let         = "let" ( name [ ":" Type ] "=" Value
                    | Names "=" Value
                    | name "=" Unknown "{" Expression "}"
                    | name [ ":" Type ] "=" "each" name "in" name Block ) .
```

`let x = v` names a value until the end of its block. The name never changes, and there are no variables beside the fields.

<!-- around: contract Names {
  const PRICE = 10
  entity Guest(owner: address) { tickets: uint256 }
  transition split(n: UInt) { return (n / 2, n - n / 2) }
  external payable f(amount: UInt) {
HERE
me.tickets = fee + shares + rest + best
} } -->
```hence part
let me = Guest(caller)
let fee: UInt = amount * 3 / 1000
let (shares, rest) = split(amount)
let best = max ? { best * PRICE <= paid }
```

The value can be a number, a condition, a record, a member of an `enum`, one value for each member, or the result of a [call](calls.md) or a [transition](#transitions). A type behind the name is allowed and has to fit. `uint8` to `uint256` are refused there, because they would set no limit.

A name cannot be used twice: not for another `let`, and not if a parameter, a constant, a member of an `enum`, a field or a `relation` has it already.

`_` stands for a result that you don't need: `let (shares, _) = split(amount)`, or `let _ = split(amount)` for all of them.

A name that no later line uses is refused. `let left = a - b` alone would hide a condition, because the call reverts where `b` is greater. So write `require a >= b` instead.

Meaning: [`Step.bind`](../../Hence/Core/Spec/Syntax.lean) for an expression and [`Step.choose`](../../Hence/Core/Spec/Syntax.lean) for an unknown.

## Branches

```ebnf
If          = "if" Expression Block [ "else" ( If | Block ) ] .
```

`if c { … } else { … }` chooses statements. The part with `else` can be left out, and another `if` can follow `else` directly.

```hence verified
contract Fees {
  state small, large: uint256

  external payable pay() {
    if paid < 100 {
      small += paid
    } else if paid < 10000 {
      large += paid - 10
      small += 10
    } else {
      large += paid
    }
  }
}
```

Every statement can stand in a branch, except `x = ?` for a [field](unknowns.md). A name from a `let` in a branch ends with this branch. If only a number depends on the condition, an expression is shorter, `let fee = if paid < 100 then 0 else 10`. It also keeps the number of [cases](reverts.md) small that the engine has to prove.

Meaning: [`Body.branch`](../../Hence/Core/Spec/Syntax.lean), with its rule in [`Body.run`](../../Hence/Core/Spec/Meaning.lean).

## Repeat for a finite set

```ebnf
Each        = "each" name "in" name Block .
```

`each k in SET { … }` repeats its statements for each member of an [`enum`](types.md). There is no loop over accounts or up to a number that the caller chooses.

```hence verified
contract Basket {
  enum Coin { dai, usdc, usdt }
  state reserve: uint256[Coin]

  external add(amounts: UInt[Coin]) {
    each k in Coin { reserve[k] += amounts[k] }
  }

  external half() {
    let halves = each k in Coin { return reserve[k] / 2 }
    each k in Coin { reserve[k] -= halves[k] }
    return halves
  }
}
```

With `let xs = each k in SET { … return v }` the block computes one value for each member, and `xs[k]` is the value for `k`. The block ends with its `return`, and none can stand in a branch of it.

A block for its effect alone holds no `return`. If the value is a single expression, `each k in Coin { reserve[k] / 2 }` is a shorter form without `return`, see [Finite sets](expressions.md#finite-sets).

Meaning: The reader writes the block once for each member, so it has no rule of its own. See [`statement`](../../Hence/Core/Spec/Resolve.lean).

## Results

```ebnf
Return      = "return" Value .
```

`return v` ends the method and gives the result, and `return (a, b)` gives several. It is the last statement of its block and needs a value, so a method without a result cannot end early.

In a branch it ends the whole method too, so the lines below the branch belong only to the other way:

```hence verified
contract Early {
  state count, last: uint256

  external note(n: UInt) {
    count += 1
    if n > 5 { return 0 }
    last = n
    return n
  }
}
```

`note(9)` changes `count` and not `last`. What stands above the `return` still happens.

If one way through the method returns values, every way has to, with the same types:

```hence refused
contract Half {
  external f(n: UInt) {
    if n > 5 { return n }
  }
}
```

```text
line 2: f does not return a value on every path
```

A result that does not fit its type in the ABI makes the call revert. For `UInt` this is `uint256`, unless the `abi` section names another one.

Meaning: [`Body.ret`](../../Hence/Core/Spec/Syntax.lean), and [`finish`](../../Hence/Core/Spec/Meaning.lean) for the types.

## Events

```ebnf
Emit        = "emit" name Arguments .
```

`emit Bought(caller, count)` logs an event that the contract declares with `event Bought(address, UInt)`. Its values are read like every other expression, from the state before the call. The events of a call are logged in the order of the text. If a value does not fit its type in the ABI, the call reverts.

[ABI](abi.md) says how an event names its values and which of them are indexed.

Meaning: [`Step.emit`](../../Hence/Core/Spec/Syntax.lean) and [`Event`](../../Hence/Core/Spec/Syntax.lean).

## Transitions

```ebnf
Transition  = "transition" TransitionName Parameters Block .
Use         = TransitionName Arguments .
```

A `transition` gives a name to statements that several methods share. Its parameters need types. It stands above the methods and transitions that use it, and it cannot use itself.

```hence verified
contract Members {
  entity Member(owner: address) { units: UInt }
  state issued: UInt
  invariant sum(Member.units) == issued
  invariant issued <= 10^12

  transition move(from: Member, to: Member, units: UInt) {
    from.units -= units
    to.units += units
    return units / 100
  }

  constructor() {
    Member(caller).units = 1000
    issued = 1000
  }

  external give(to: Member, units: UInt) {
    let _ = move(Member(caller), to, units)
  }

  external giveTwo(a: Member, b: Member, units: UInt) {
    let points = move(Member(caller), a, units)
    let more = move(Member(caller), b, units)
    return points + more
  }
}
```

* A transition stands alone, or is the whole right side of `let`, `=`, `+=`, `-=` or `return`, or the whole condition of a `require`. It cannot stand inside an expression, so give its result a name first.
* **Its result has to be used.** If `onlyOwner()` returns a condition, the line `onlyOwner()` checks nothing and is refused. Write `require onlyOwner()`. If you don't need a result, say so, as in `give`.
* Its `return` ends the transition, and not the method.
* It knows the fields and constants, `caller`, `now` and `paid`, but not the names of the method that uses it. Both can use the same names for their own values.
* Its changes belong to the method. In `giveTwo` the two debits add up, and the old balance has to cover both.
* It is a part of the specification only. The compiler decides whether it becomes a function of the bytecode.

For a formula without statements, a [`function`](expressions.md) is enough.

Meaning: [`Body.inline`](../../Hence/Core/Spec/Syntax.lean), with its rule in [`Body.run`](../../Hence/Core/Spec/Meaning.lean).

## Plain ether

```ebnf
Receive     = "receive" [ "any" ] "(" ")" Block .
```

`receive() { … }` is the method for a call without any data. It has no parameters and no result, and it accepts ether:

```hence verified
contract Jar {
  entity Giver(owner: address) { given: uint256 }
  state total: uint256
  invariant sum(Giver.given) == total

  receive() {
    Giver(caller).given += paid
    total += paid
  }
}
```

A contract without it rejects such a call. No specification can prevent every payment: ether also arrives as a reward of a block or from `SELFDESTRUCT`, and then no code of the contract runs.

A call that names no method reverts. With `receive any()` it is answered as well:

```hence verified
contract Wrapped {
  entity Holder(who: address) { balance: uint256 }

  receive any() { Holder(caller).balance += paid }

  external withdraw(amount: UInt) {
    Holder(caller).balance -= amount
    send(caller, amount)
  }
}
```

* **It answers empty data, less than four bytes, and every selector that no method has.** A known method with too few arguments still reverts.
* **The data cannot be read.** So the method can neither pass a call on nor answer in the name of another contract.
* **Ether is accepted in all these calls.** Write `require paid == 0` in the first line if you don't want that.
* **A contract has either `receive()` or `receive any()`.** Behind [`during`](calls.md#while-a-call-is-running), `receive` names both.

Consider that a mistake of a caller has an effect then: a mistyped method no longer reverts.

Meaning: [`Spec.enter`](../../Hence/Core/Spec/Meaning.lean) chooses the method for a call.

## Statements on other pages

| Statement | Page |
| --- | --- |
| `let n = max ? { … }`, `x = ?` | [Unknown values](unknowns.md) |
| `call a.f(x)`, `receive n of token`, `pay n of token`, `send(to, n)`, `create Name(x)` | [Calls to other contracts](calls.md) |

Meaning: none, each of these pages names its own.

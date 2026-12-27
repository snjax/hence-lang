# Calls to other contracts

A method can call other contracts, take and pay tokens and ether, and create contracts. By default Hence assumes nothing about them: they can answer anything, fail, and call back. All that the certificate promises holds nevertheless.

```hence verified
interface ERC20 {
  transfer(to: address, amount: UInt): bool
  transferFrom(from: address, to: address, amount: UInt): bool
}

contract Stall {
  endpoint Asset using ERC20

  entity Seller(owner: address) {
    stock: uint256
    price: uint128
  }
  state asset: Asset
  state held: uint256
  invariant sum(Seller.stock) == held

  constructor(token: Asset) { asset = token }

  external offer(amount: UInt, price: uint128) {
    let me = Seller(caller)
    me.stock += amount
    me.price = price
    held += amount
    receive amount of asset
  }

  external payable buy(seller: Seller, amount: UInt) {
    require paid == amount * seller.price else "wrong price"
    seller.stock -= amount
    held -= amount
    pay amount of asset
    send(seller, paid)
  }
}
```

## Interfaces and endpoints

An `interface` lists methods of another contract. An `endpoint` is a type: an address behind which you expect this interface.

```ebnf
Interface   = "interface" name "{" { [ "external" ] [ "view" ] [ "payable" ] name Inputs [ Results ] } "}" .
Endpoint    = "endpoint" name "using" Peer .
Peer        = name [ ( "assumed" | "certified" ) name ] .
```

| You write | Meaning |
| --- | --- |
| `endpoint Asset using ERC20` | `Asset` is a type for fields, parameters and values |
| `state asset: Asset` | A field with such an address |
| `external f(token: Asset)` | The caller chooses the contract. In the ABI this is an `address` |
| `Asset(who)` | The same address, seen as an `Asset` |
| `Asset(m)` | The same for a record `m` whose key is the address. So `entity Market(token: address)` can hold values for each token, and `Market(token)` finds the record of an `Asset` |

An interface needs only the methods that you call. Mark those with `view` that change nothing. The EVM then forbids every change during the call. Mark those with `payable` that accept ether.

`==` and `!=` compare an endpoint with another one, a record, `caller`, `self` and `zero`, also in the constructor: `require token != other && token != self`.

An address alone has no methods:

<!-- around: interface Feed { view price(): UInt }
contract A {
  endpoint Source using Feed
  state x: uint256
HERE
} -->
```hence refused part
external read(feed: address) {
  x = call feed.price()
}
```

```text
Rejected  source
    line 2: expected an endpoint
```

Write `call Source(feed).price()`, or give the parameter the type `Source`.

Meaning: [`Signature`](../../Hence/Core/Spec/Syntax.lean) is a method of an interface. An endpoint is a number below 2^160 like every address.

## Call a method

```ebnf
Asked       = "call" Place "." name Arguments [ "value" Expression ] [ During ] .
Call        = Asked [ Reason ] .
```

`call feed.price()` calls the method and gives its results. `value n` sends `n` wei along.

<!-- around: interface Feed {
  view price(): UInt
  view range(day: UInt): (UInt, UInt)
  payable vote(choice: UInt): bool
}
contract A {
  endpoint Source using Feed
  state feed: Source
  state last, low, high: uint256
HERE
} -->
```hence part
external payable refresh(day: UInt) {
  last = call feed.price()
  let (bottom, top) = call feed.range(day)
  low = bottom
  high = top
  require call feed.vote(1) value paid else "no vote"
}
```

A call stands alone in its statement: behind `=`, `+=` or `-=`, `let`, `require` or `return`, or without anything around it if the method answers nothing. To compute with an answer, name it first:

```hence refused part
external refresh() {
  last = 2 * call feed.price()
}
```

```text
Rejected  source
    line 2: expected a name, found call
```

* **Calls run in the order in which they are written.** Each one gets what the lines above it have computed. All fields still have the values from before the call of your own method, see [All changes happen at once](methods.md#all-changes-happen-at-once).
* **A call that fails makes yours fail.** The other contract reverts, has no code, or answers with less than the interface says. There is no way to go on.
* **Your method fails without a reason then.** In `require call feed.vote(1) else "no vote"` the reason belongs to the answer `false`, and the caller gets no data if the call itself fails.
* **A reason for the failure itself is only for [code that exists already](../existing-code.md).** It stands directly behind the call, as in `let ok = call feed.vote(1) else "failed"`, and behind `send`, `pay`, `receive` and `create`. It is a text or an error as behind [`require`](methods.md#conditions), or `else its reason`, which passes on the data with which the other contract has refused. `verify` proves it. `build` refuses such a source, although `explain` reads it.
* **An answer that does not fit its type counts as a failure.** An example is a `uint8` above 255.
* **An answer `false` is no failure.** So the line `call token.transfer(to, n)` is refused, because nobody looks at the answer. `require call token.transfer(to, n)` stops at `false`, and `let _ = call token.transfer(to, n)` goes on after it.
* **An answer that the interface does not declare is not seen.** If you write `transfer(to: address, amount: UInt)` without `: bool`, your method goes on after a `false`. The build warns about every such call. For tokens that answer `true` or nothing there is [`bool?`](abi.md).
* **The other contract gets all the gas** that is left, except for what your method still needs and the 64th part that the EVM keeps back.

Meaning: `Step.call` in [`Step.run`](../../Hence/Core/Spec/Meaning.lean). [`Abi.reply`](../../Hence/Core/Sound/Calls.lean) says what counts as an answer.

## Tokens

For tokens there is a short form. The interface has to contain the method that it uses.

```ebnf
Payment     = ( "send" "(" Expression "," Expression ")" [ "with" number "gas" ]
            | "receive" Expression "of" Place [ "from" Expression ]
            | "pay" Expression "of" Place [ "to" Expression ] ) [ During ] [ Reason ] .
```

| Statement | Same as |
| --- | --- |
| `receive n of token` | `require call token.transferFrom(caller, self, n)` |
| `receive n of token from a` | `require call token.transferFrom(a, self, n)` |
| `pay n of token` | `require call token.transfer(caller, n)` |
| `pay n of token to a` | `require call token.transfer(a, n)` |

`receive` takes tokens that the owner has approved for your contract before. A [reason](#call-a-method) behind the short form would be one for the failure, which `build` refuses. If the caller shall get a reason for the answer `false`, write the long form, `require call token.transfer(a, n) else "not paid"`.

* **Some tokens answer nothing,** such as USDT. With the interface above every payment with them reverts. [`bool?`](abi.md) in the `abi` section accepts an empty answer.
* **Your contract does not see how much arrived.** If a token keeps a fee for itself, less arrives than your fields say. If you want to use such tokens, ask for `balanceOf(self)` before and after the payment.

Meaning: none of its own. The [reader](../../Hence/Core/Spec/Resolve.lean) writes the long form.

## Ether

A `payable` method accepts ether, and `paid` is the amount. `send(to, n)` pays `n` wei. If the receiver refuses, the whole call fails.

```hence verified
contract Till {
  state owner: address

  constructor() { owner = caller }

  receive() { }

  external empty() {
    require caller == owner
    send(owner, self.balance)
  }
}
```

* **`self.balance` is the balance at the beginning of the call,** and includes `paid`. So `self.balance - paid`, the balance before the call, always has a value. It does not change while the method runs.
* **The receiver can be a contract.** Its code runs then and gets all the gas that is left, as in every other call.
* **`send(to, n) with 2300 gas` describes code that exists already,** such as `transfer` and `send` of Solidity and `send` of Vyper. Such code names at most this much gas for the receiver, which gets 2300 more with the ether. The theorem says so for exactly these sends: the receiver gets no more, and code that passes all its gas does not fit. The compiler refuses the form, because it always passes all gas.
* **Ether can also arrive without a call,** as a reward of a block or from `SELFDESTRUCT`. So a contract can have more than it knows about, but never less than it owes, if you [say so in an invariant](invariants.md#the-ether-that-the-contract-owes).

[Plain ether](methods.md#plain-ether) describes `receive()`.

Meaning: `Step.send` in [`Step.run`](../../Hence/Core/Spec/Meaning.lean). [`Ctx`](../../Hence/Core/Spec/Flow.lean) has the balance and the payment. [`Package.Sends`](../../Hence/Core/Sound/Calls.lean) says what `with … gas` asks of the code, and [`Fed`](../../Hence/Core/Sound/Calls.lean) leaves out exactly such sends.

## While a call is running

While a method waits for another contract, every entry to yours is closed, views included. So nobody can call back into a half finished method, and you don't have to order your statements against it. The one exception: while a `view` waits, the other views still answer, since nothing has changed.

`during` opens the methods that you name. This is how a loan for one call is repaid:

```hence from=examples/core/Lender.hence
  // The toll is a thousandth of the loan, rounded up.
  function toll() = (lent + 999) / 1000

  external borrow(client: Client, amount: UInt) {
    require 0 < amount && amount <= assets
    lent = amount
    call client.onLoan(amount) value amount during (repay, owed)
    require lent == 0 else "The loan was not repaid"
    emit Lent(client, amount, assets)
  }

  external payable repay() {
    require 0 < lent && paid == lent + toll() && assets + toll() <= limit
    assets += toll()
    lent = 0
  }
```

`owed` is a view that tells the borrower the amount. `during` divides the method into two steps:

1. **Before the call the changes above it are stored.** The invariants have to hold already at this point. An open method works with these values.
2. **Below the call every expression reads the state that the call has left.** Here `lent == 0` shows that somebody has repaid. A `let` from above keeps its value.

The proof knows two things about the state behind the call: the invariants hold, and a field has its old value if no open method writes it. It follows all calls that the open methods make in turn. So a condition on a field that `repay` writes has to be tested again below the call.

Three forms say what stays open:

```ebnf
During      = "during" ( "any" | "(" [ Open { "," Open } [ "," ] ] ")" ) .
Open        = name | "receive" .
```

| Form | Open meanwhile |
| --- | --- |
| `during (repay, owed)` | the methods with these names |
| `during (receive)` | the method for [plain ether](methods.md#plain-ether) |
| `during any` | every method, views and `receive()` included |

`during` also stands behind `send`, `pay` and `receive`, because the code of a receiver or of a token can call you back as well:

```hence verified
contract Tab {
  relation owed(address): UInt
  state total: UInt
  invariant sum(owed) == total
  invariant total <= 10^27

  receive() {
    require total + paid <= 10^27
    owed(caller) += paid
    total += paid
  }

  external withdraw(n: UInt) {
    owed(caller) -= n
    total -= n
    send(caller, n) during (receive)
  }
}
```

Here a contract that gets its ether can pay a part of it straight back. Without `during` this payment would fail, and `withdraw` with it.

* **An open method can call others itself.** While several calls are open, the latest one decides which methods can be entered.
* **A `view` cannot use `during`.**
* **Behind `during` stand methods of your contract:**

```hence refused part
external refresh() {
  last = call feed.price() during (pay)
}
```

```text
Rejected  source
    line 2: there is no external method pay that could stay open during the call
```

Meaning: [`Spec.reenter`](../../Hence/Core/Spec/Meaning.lean) answers an entry during a call, and [`Package.Walk`](../../Hence/Core/Sound/Calls.lean) says who can enter.

## What you know about the other contract

The endpoint says what the proof can use about the answers.

| Endpoint | The other contract |
| --- | --- |
| `endpoint Source using Feed` | Can be anything |
| `endpoint Source using Feed assumed PositivePrice` | Answers as you say. You accept this, and nobody has proved it |
| `endpoint Source using Feed certified PriceFeed` | Is a verified package of the contract `PriceFeed`. What its invariants say about its answers is proved |

Often the first line is enough. If a rule of your contract depends on an answer, you need one of the others, or a `require` below the call.

### Assume something

```ebnf
Assumption  = "assumption" name "of" name "{" { Expression } "}" .
```

```hence verified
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

A price of zero would break `sold <= income`. Without the assumption the build fails and shows such a call: `count = 1`, and `sold` grows from 0 to 1 while `income` stays 0.

An assumption stands next to an interface or inside a contract. Each of its conditions speaks about one answer, and names in the call stand for its arguments, as in `quote(n) <= 2 * n`. Fields, the caller and the time cannot stand in it.

An assumption that no answer satisfies would prove everything, so it is refused:

```hence refused
interface Feed { view price(): uint8 }
assumption Large of Feed { price() > 300 }

contract A { state x: uint256 }
```

```text
Rejected  source
    line 2: no answer of price() was found that obeys Large
```

For a method with arguments this is a search over some of them, and no proof.

The report of a package lists every assumption under `premises`. For a method without arguments it adds an answer that obeys as `witness`, and for the others a `sample` with the arguments that were tried. **From the first answer that breaks an assumption, the certificate promises nothing.** All that happened before stays guaranteed.

Meaning: [`lawful`](../../Hence/Core/Spec/Assume.lean) is an answer that obeys, and [`trusted`](../../Hence/Core/Spec/Assume.lean) cuts the history at the first one that does not.

### Use a verified contract

```hence from=examples/core/external/BoundShop.hence
contract BoundShop extends Shop {
  endpoint Source using Feed certified PriceFeed
  state feed: Source

  constructor(source: Source) { feed = source }

  external payable buy(count: UInt) {
    let price = call feed.price()
    sell(count, price)
  }
}
```

`PriceFeed` is a contract in an imported file. Its invariant says `current > 0`, and `price` returns `current`. So the proof of the shop knows that the price is not zero. Give the package of the other contract to every command:

```sh unrun
hence build PriceFeed.hence feed-package
hence build BoundShop.hence package --callee PriceFeed.hence feed-package
```

Repeat `--callee` for every certified contract, also for those that your callees rely on. All packages are proved together in one run.

* **The certificate then has a condition,** which the report lists under `deployment`: the contract behind the endpoint was created with the creation code of its package. The certificate cannot see this. Check the transaction that created the contract. The same runtime code is not enough, because other creation code can install it with a state that the specification never reaches. If somebody deploys your contract with a wrong address, only that deployment loses the guarantee.
* **Only the constructor can set such an endpoint.** A caller could pass any address.
* **An answer is known as far as the specification of the other contract goes.** If that one has asked a third contract, nothing is known about what it heard there.

```hence refused
interface Feed { view price(): UInt }
contract Oracle { external view price(): UInt { return 5 } }
contract A {
  endpoint Source using Feed certified Oracle
  state feed: Source
  constructor(a: Source) { feed = a }
  external change(a: Source) { feed = a }
}
```

```text
Rejected  source
    line 7: a caller cannot supply a certified Source
```

Meaning: [`Trust`](../../Hence/Core/Spec/Syntax.lean) has the three cases, and [`Open.Guarantee`](../../Hence/Core/Sound/Open.lean) speaks about all these contracts together.

## Create a contract

```ebnf
Create      = "create" name Arguments [ "value" Expression ] [ Reason ] .
```

`create Box(first)` creates a contract from a source in the same file or in an imported one, and gives its address:

```hence verified
contract Box {
  state owner: address
  state inside: uint256

  constructor(who: address, first: UInt) {
    owner = who
    inside = first
  }

  external put(n: UInt) {
    require caller == owner
    inside = n
  }
}

contract Maker {
  relation latest(address): address

  event Made(address, address)

  external make(first: UInt) {
    let box = create Box(caller, first)
    latest(caller) = box
    emit Made(caller, box)
    return box
  }

  abi { view latest }
}
```

`build` proves `Box` as well and stores its package in the folder `created` of the package of `Maker`. If you have a package already, give it with `--callee`. It then stays as it is, and it has to say the same as the contract in your source.

* **Only a method can create, call or pay,** and no [constructor](state.md#constructor) yet.
* **The new contract stands above yours or in an import.** So a contract cannot create itself, also not through another one.
* **Ether goes along with `value n`** if the constructor is `payable`.
* **If the constructor reverts, your call reverts.**
* **To call the new contract,** give its address an endpoint: `call Source(box).price()`. It cannot be a `certified` one yet.
* **The constructor of the new contract cannot read `now` yet.** The build of your contract then ends with [a message](../messages.md) about it.
* **The code of the new contract is a part of your code,** and both together have to fit into the 24,576 bytes that the EVM allows for one contract.

Meaning: `Step.create` in [`Step.run`](../../Hence/Core/Spec/Meaning.lean), and [`Spec.create`](../../Hence/Core/Spec/Meaning.lean) for the constructor of the new contract.

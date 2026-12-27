# A tour of Hence

Twelve small contracts, each with one new idea. Every one of them is complete: save it as a file, run `hence build Name.hence out`, and you have proved bytecode. A build never overwrites anything, so take a new folder for the next one: `out-2`, `out-3`. If Hence is not installed yet, begin with [your first contract](index.md).

<!-- in one folder: hence build Name.hence out -->

A Hence file does not say how to compute something. It says what is true: what a call changes, what it refuses, and which rules always hold. The compiler finds the code, and the prover shows that the code does what the file says.

## 1. A counter

```hence verified
contract Counter {
  state count: uint256

  external add(n: UInt) { count += n }

  external view current() = count
}
```

`state` declares what the contract remembers. Before the first call everything is zero. `external` declares a method that everybody can call, and `external view` one that changes nothing.

`uint256` is a number below 2^256, as in Solidity. `UInt` is any natural number, and calculations with it are exact: nothing wraps. What happens if the count gets too large? Hence tells you, because it lists every reason for which a call can fail:

```text build
add(uint256)  at most 22,201 gas
  reverts only if it gets less gas or if
    the calldata does not match the signature
    ether is sent
    it runs inside a static call and has an effect
    line 4: the new count is not below 2^256
```

You did not write this limit. It follows from the type of the field, and the list is proved to be complete. The reason with the static call means that another contract called `add` from a `view` of its own, where nothing may change.

## 2. Refuse a call

```hence verified
contract Counter {
  state count: uint256

  event Added(address, UInt)
  error TooMuch(UInt)

  external add(n: UInt) {
    require n <= 10 else TooMuch(10)
    count += n
    emit Added(caller, n)
  }

  abi { view count }
}
```

`require` states a condition. If it is false, the call fails, and nothing that it did remains. After `else` stands what the caller gets: an error of yours with values, or a text such as `else "too much"`.

`emit` writes an event. `caller` is the address that made the call.

The `abi` section at the end gives values to the outside. `view count` makes a method `count()`, so the counter needs no method for it.

## 3. A rule that always holds

```hence verified
contract Seats {
  state free, sold: UInt
  invariant free + sold <= 500

  constructor() { free = 500 }

  external sell(n: UInt) {
    require n <= free else "sold out"
    free -= n
    sold += n
  }
}
```

An `invariant` is a promise: it holds after the constructor and after every call, whoever calls, in any order. It is no test at run time. Hence proves it before the contract exists, or refuses the contract.

Leave out the line `free -= n`, and Hence refuses the contract:

<!-- hence unproved
contract Seats {
  state free, sold: UInt
  invariant free + sold <= 500

  constructor() { free = 500 }

  external sell(n: UInt) {
    require n <= free else "sold out"
    sold += n
  }
}
-->

```text
sell(uint256), line 8, success 2.3
    The call can break the invariant in line 3: free + sold <= 500
    For example with
      n = 3, caller = 0
      sold 0 → 3, free 498
```

The numbers are a state and a call that break the rule: with 498 free seats and 3 more sold there would be 501. They are an example, and Hence may show you others. `success 2.3` says where the proof stopped, and you do not need it.

## 4. Let Hence find the value

```hence verified
contract Seats {
  state free, sold: UInt
  invariant free + sold == 500

  constructor() { free = 500 }

  external sell(n: UInt) {
    require n <= free else "sold out"
    sold += n
    free = ?
  }
}
```

The rule is an equation now, so it leaves only one possible value for `free` once `sold` is known. `free = ?` asks for exactly this value. You state the rule once, and leave the calculation to Hence.

`?` is not a guess. If the rules allow several values and you did not say which one you want, Hence refuses the contract.

## 5. A record for each person

```hence verified
contract Points {
  entity Member(owner: address) { points: uint256 }
  state total: uint256
  invariant sum(Member.points) == total

  external earn(n: UInt) {
    Member(caller).points += n
    total += n
  }

  external give(to: address, n: UInt) {
    Member(caller).points -= n
    Member(to).points += n
  }

  abi { view pointsOf = Member.points }
}
```

An `entity` gives every address a record of its own. `Member(caller)` is the record of whoever calls, and `Member(to)` that of somebody else. Nobody has to be registered first: every record exists from the beginning, with zeros.

`sum(Member.points)` adds up a field over all people. No method can compute this, but an invariant can speak about it. Here it says that `total` really is the total.

`give` needs no test. The points of the caller cannot fall below zero, so `-= n` fails by itself if they do not suffice. The list of reasons says it like this: `Member(caller).points at entry does not cover all debits, here n`. Write a `require` if the caller should get an error with a name.

Now somebody adds a method and forgets the total:

```diff
+  external spend(n: UInt) { Member(caller).points -= n }
```

<!-- hence unproved
contract Points {
  entity Member(owner: address) { points: uint256 }
  state total: uint256
  invariant sum(Member.points) == total

  external earn(n: UInt) {
    Member(caller).points += n
    total += n
  }

  external give(to: address, n: UInt) {
    Member(caller).points -= n
    Member(to).points += n
  }

  external spend(n: UInt) { Member(caller).points -= n }

  abi { view pointsOf = Member.points }
}
-->

```text
spend(uint256), line 16, success 4.3
    The call can break the invariant in line 4: sum(Member.points) == total
    For example with
      n = 1, caller = 0
      Member.points[caller] 1 → 0, total 1
```

## 6. Ether

```hence verified
contract Jar {
  entity Saver(owner: address) { balance: uint256 }
  invariant sum(Saver.balance) <= self.balance

  external payable put() { Saver(caller).balance += paid }

  external take(amount: UInt) {
    require amount <= Saver(caller).balance else "not covered"
    Saver(caller).balance -= amount
    send(caller, amount)
  }

  abi { view balanceOf = Saver.balance }
}
```

A method accepts ether only if it is `payable`. `paid` is what came with the call. `send(to, amount)` pays, and if the receiver refuses, the whole call fails.

`self.balance` is the ether that the contract has. The invariant promises that the ether of all savers is [always there](reference/invariants.md#the-ether-that-the-contract-owes). Forget the line `Saver(caller).balance -= amount`, and somebody could take the same ether twice. Hence refuses the contract then. It is `<=` and not `==`, because anybody can send ether to a contract without a call.

Is this contract safe against a receiver that calls back during `send`? Yes, and you do not have to do anything for it. While a method waits for somebody else, every method of the contract is closed, views included. A contract can open some of them, but it has to [say so](reference/calls.md).

## 7. Everything happens at once

```hence verified
contract Swap {
  state left, right: uint256

  external set(a: UInt, b: UInt) {
    left = a
    right = b
  }

  external turn() {
    let old = left
    left = right
    right = old
  }

  abi { view left, right }
}
```

`turn` exchanges the two values. Every expression reads the state **from before the call**, and the changes happen together at the end. Without the name `old` the last line would be `right = left`, which looks like the new `left` and would be the old one. Hence refuses such a line and says which one above it changes the field.

This is the greatest difference from Solidity, where a line reads what the one above it wrote.

**The same holds for a `require`.** Suppose nobody may spend more than 100:

<!-- around: contract Budget {
  state spent: uint256
  external spend(n: UInt) {
HERE
  }
} -->
```hence refused part
spent += n
require spent <= 100 else "over the limit"
```

```text
line 2: this line reads spent, but line 1 has already changed spent. All changes happen together at the end, so this would be the old value. Read it before that change, or name the new value, as in let after = x + n
```

With the old value this would limit nothing: `spent` is 0 before the first call, so that call could spend any amount. Name the new value, and use the name:

```hence part
let after = spent + n
require after <= 100 else "over the limit"
spent = after
```

Better still, write the limit as an invariant as well, `invariant spent <= 100`. Then it holds for every method that you add later.

<!-- hence verified
contract Budget {
  state spent: uint256
  invariant spent <= 100
  external spend(n: UInt) {
    let after = spent + n
    require after <= 100 else "over the limit"
    spent = after
  }
}
-->
The order of assignments has no meaning. The order of `require` and of payments has one: the first condition that fails decides what the caller gets, and payments leave in the order in which they are written.

## 8. Ask for a number

```hence verified
contract Shop {
  // 3 pieces cost 1000 wei.
  external view pieces(budget: UInt) {
    let n = max ? { n * 1000 <= budget * 3 }
    return n
  }

  external view cost(n: UInt) {
    let wei = min ? { wei * 3 >= n * 1000 }
    return wei
  }
}
```

Three pieces cost 1000 wei. How many do you get for a budget? Do not write a division and think about its rounding. State what the number has to satisfy, and which one you want: `max ? { … }` is the greatest number for which the condition holds, `min ? { … }` the least one.

`pieces(1000)` is 3. `cost(1)` is 334, since 333 wei would be too little. The rounding follows from the question, and it always falls on the side that you named.

The name on the left also stands inside of the braces. It is the number that you look for.

## 9. A price that never falls

```hence verified
contract Pool {
  const LIMIT = 10^30

  entity Member(owner: address) { shares: UInt }
  state assets, supply: UInt
  invariant sum(Member.shares) == supply
  invariant assets <= LIMIT && supply <= LIMIT
  invariant nondecreasing((assets + 1) / (supply + 1))

  external payable join() {
    let minted = max ? { minted * (assets + 1) <= paid * (supply + 1) }
    require assets + paid <= LIMIT && supply + minted <= LIMIT else "full"
    Member(caller).shares += minted
    supply += minted
    assets += paid
    return minted
  }

  external leave(shares: UInt) {
    let amount = max ? { amount * (supply + 1) <= shares * (assets + 1) }
    Member(caller).shares -= shares
    supply -= shares
    assets -= amount
    send(caller, amount)
    return amount
  }
}
```

People pay ether and get shares. Every share is the same part of `assets`.

`nondecreasing((assets + 1) / (supply + 1))` compares the state before and after each call: no call makes a share worth less. The fraction is exact, so there is no rounding in it. With the two `+ 1` an empty pool has a price as well.

Rounding is where such contracts fail. Round the shares of the newcomer **up**, and somebody else pays for it:

```diff
-    let minted = max ? { minted * (assets + 1) <= paid * (supply + 1) }
+    let minted = min ? { minted * (assets + 1) >= paid * (supply + 1) }
```

<!-- hence unproved
contract Pool {
  const LIMIT = 10^30

  entity Member(owner: address) { shares: UInt }
  state assets, supply: UInt
  invariant sum(Member.shares) == supply
  invariant assets <= LIMIT && supply <= LIMIT
  invariant nondecreasing((assets + 1) / (supply + 1))

  external payable join() {
    let minted = min ? { minted * (assets + 1) >= paid * (supply + 1) }
    require assets + paid <= LIMIT && supply + minted <= LIMIT else "full"
    Member(caller).shares += minted
    supply += minted
    assets += paid
    return minted
  }

  external leave(shares: UInt) {
    let amount = max ? { amount * (supply + 1) <= shares * (assets + 1) }
    Member(caller).shares -= shares
    supply -= shares
    assets -= amount
    send(caller, amount)
    return amount
  }
}
-->

```text
join(), line 12, success 2.4
    The call can break the invariant in line 8: nondecreasing((assets + 1) / (supply + 1))
    For example with
      paid = 1, caller = 0
      supply 0 → 1, assets 1 → 2, Member.shares[caller] 0 → 1
```

Before the call the fraction was 2/1, after it 3/2.

`assets` and `supply` are of type `UInt`, so the contract has to say how large they can get. That is the second invariant, and `join` requires it. [Types](reference/types.md#numbers) explains when a `UInt` needs a limit.

## 10. Time and stages

```hence verified
contract Ticket {
  enum Stage { selling, playing, over }
  const HOUR = 3600

  state stage: Stage
  state begin: uint256

  constructor(start: UInt) {
    require start > now else "in the past"
    begin = start
  }

  external view open() = stage == selling && now + HOUR <= begin

  external next() {
    if stage == selling {
      require now >= begin else "too early"
      stage = playing
    } else {
      require stage == playing && now >= begin + 2 * HOUR else "not over"
      stage = over
    }
  }

  abi { view stage, begin }
}
```

`now` is the time of the block in seconds. `const` names a value that never changes.

An `enum` is a finite set. A field with this type begins with the first member, here `selling`, and nothing else can stand in it. `if` chooses one of two ways through a method, and Hence proves each of them.

## 11. Other contracts

```hence verified
interface ERC20 {
  transfer(to: address, amount: UInt): bool
  transferFrom(from: address, to: address, amount: UInt): bool
}

contract Deposit {
  endpoint Asset using ERC20

  entity Saver(owner: address) { balance: uint256 }
  state asset: Asset
  state held: uint256
  invariant sum(Saver.balance) == held

  constructor(token: Asset) { asset = token }

  external put(amount: UInt) {
    receive amount of asset
    Saver(caller).balance += amount
    held += amount
  }

  external take(amount: UInt) {
    Saver(caller).balance -= amount
    held -= amount
    pay amount of asset
  }
}
```

An `interface` lists the methods of another contract. An `endpoint` is an address behind which you expect this interface. `receive amount of asset` takes tokens from the caller, who has to approve them first, and `pay amount of asset` sends them to the caller. Both fail if the token answers `false`.

Hence assumes nothing about the token. It can do anything, also call back, and all that the certificate promises holds nevertheless. It does not promise that the token is honest: if the token keeps a fee for itself, less arrives than `held` says. [Calls to other contracts](reference/calls.md) shows how to state what you expect from it, or to have it proved.

## 12. Say it once

```hence verified
contract Rent {
  const DAY = 86400
  const PRICE = 10^15

  entity Tenant(owner: address) { until: uint256 }
  state income: uint256
  state landlord: address

  error NotLandlord()

  constructor() { landlord = caller }

  function active(t: Tenant) = now < t.until
  function start(t: Tenant) = if active(t) then t.until else now

  transition extend(t: Tenant, days: UInt) {
    require paid == days * PRICE else "wrong payment"
    t.until = start(t) + days * DAY
    income += paid
  }

  external payable rent(days: UInt) { extend(Tenant(caller), days) }
  external payable rentFor(who: address, days: UInt) { extend(Tenant(who), days) }

  external collect() {
    require caller == landlord else NotLandlord()
    let amount = income
    income = 0
    send(landlord, amount)
  }

  external view isActive(who: address) = active(Tenant(who))
}
```

A `function` names a formula. A `transition` names statements, here with a `require` and two changes, and both methods use it. What a `transition` changes belongs to the method that uses it and happens with everything else at the end.

Look at `collect`. It names the amount before it sets `income` to zero. You may also write `send(landlord, income)` above `income = 0`, which means the same.

## Call one of them

With [Foundry](https://getfoundry.sh) you can try the bytecode on a test chain of your own. Start the chain in a second terminal:

```sh unrun
anvil
```

This creates the shop of step 8, if you have built it into `out-8`, and asks for its two numbers. The address behind `--from` is the first account of Anvil:

```sh unrun
export ETH_RPC_URL=http://127.0.0.1:8545
cast send --unlocked --from 0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266 --create "$(cat out-8/creation.hex)"
cast call 0x5FbDB2315678afecb367f032d93F642f64180aa3 "pieces(uint256)(uint256)" 1000
cast call 0x5FbDB2315678afecb367f032d93F642f64180aa3 "cost(uint256)(uint256)" 1
```

The answers are 3 and 334. `cast send` prints the address of the new contract as `contractAddress`, and on a fresh chain it is the one above. Arguments of a constructor stand behind the code, for the ticket of step 10 as in `--create "$(cat out-10/creation.hex)" "constructor(uint256)" 2000000000`. [Commands](cli.md#the-files-of-a-package) says what else is in a package.

## What you have at the end

`hence build` writes a package with the bytecode and says `Verified`. This means that the bytecode follows the file for every caller, every amount and every order of calls, with whatever other contracts do in between. It also means that each call needs at most the gas in the report, and fails only for the reasons in the list.

It does not mean that the file says what you want. Read the reasons for a failed call, and ask for each method who should be able to call it. A rule that you did not write down is not proved.

- Solutions for common tasks: [Patterns](patterns.md).
- How to choose good rules: [Writing good specifications](specifications.md).
- The exact meaning of every word: [the language](reference/index.md).
- If you know Solidity: [Coming from Solidity](from-solidity.md).
- What the proof rests on: [What you have to trust](trust.md).

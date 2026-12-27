# Patterns

Solutions for tasks that come up again and again. Each one is a complete contract in [examples/patterns](../examples/patterns), and the bytecode of each is proved. Copy what you need.

| Task | Pattern |
| --- | --- |
| Only one person may do it | [An owner](#an-owner) |
| Several people with different rights | [Roles](#roles) |
| A change that nobody can be surprised by | [A delay](#a-delay) |
| Two of three have to agree | [Several signers](#several-signers) |
| Stop new business in an emergency | [A pause](#a-pause) |
| Share income in fixed parts | [Shares of an income](#shares-of-an-income) |
| Hold money until a deal is done | [An escrow](#an-escrow) |
| A token, tokens with a number each, or many tokens in one contract | [Tokens](patterns/tokens.md) |
| Sell to the highest bidder, at a falling price, or from a list of offers | [Auctions and orders](patterns/auctions.md) |
| Vault, fee on the gain, staking rewards, vesting, loan with interest | [Money that grows](patterns/vaults.md) |
| Exchange two tokens | [A pool](patterns/pools.md) |
| Use a price from outside | [Prices](patterns/oracles.md) |

Two rules come back in all of them:

**Keep books.** For everything that the contract holds, one field says how much of it belongs to somebody. An invariant ties this field to the records of the people, and beside each payment stands the line that takes the amount out of the books. If you forget to lower a record, the rule is broken and Hence refuses the contract. [Writing good specifications](specifications.md#keep-books) shows what happens without books.

**Let people take, don't send.** If a payment fails, the whole call fails. So a method that pays somebody else can be blocked by this person. Write down what they get, and let them take it.

## An owner

```hence from=examples/patterns/Owned.hence
// One owner sets the fee. A new owner has to accept, so a mistyped address cannot lock the contract.
contract Owned {
  state owner, next: address
  state fee: UInt
  invariant owner != zero
  invariant fee <= 1000

  event Offered(address, address)
  event Taken(address, address)
  error NotOwner(address)

  constructor() {
    require caller != zero
    owner = caller
  }

  transition onlyOwner() { require caller == owner else NotOwner(caller) }

  external setFee(perTenThousand: UInt) {
    onlyOwner()
    require perTenThousand <= 1000 else "more than 10 %"
    fee = perTenThousand
  }

  external offer(to: address) {
    onlyOwner()
    next = to
    emit Offered(owner, to)
  }

  external accept() {
    require caller == next && caller != zero else NotOwner(caller)
    emit Taken(owner, caller)
    owner = caller
    next = zero
  }

  abi { view owner, next, fee }
}
```

- **`onlyOwner` is a `transition`**, a named piece of a method. It stands in the first line of each method that only the owner may call.
- **The new owner accepts.** With a single step, a mistyped address would lock the contract for ever.
- **Two rules hold for everybody, the owner included:** there is always an owner, and the fee is never above 10 %. The certificate promises them to the users of the contract, who do not have to trust the owner for that.

What nobody proves: that `onlyOwner()` stands in every method that needs it. Look at the reasons for a failed call in the report. For `setFee` they have to contain `caller != owner`.

## Roles

```hence from=examples/patterns/Roles.hence
// Each address can have several roles. The admin role gives and takes all of them, and somebody always has it.
contract Roles {
  enum Role { admin, minter, guardian }
  entity Account(who: address) { has: bool[Role] }
  state minted: uint256

  event Granted(Role, address)
  event Revoked(Role, address)
  error Missing(address, Role)

  constructor() { Account(caller).has[admin] = true }

  transition only(role: Role) { require Account(caller).has[role] else Missing(caller, role) }

  external grant(role: Role, to: address) {
    only(admin)
    Account(to).has[role] = true
    emit Granted(role, to)
  }

  // An admin cannot take this role from itself, so there is always one.
  external revoke(role: Role, from: address) {
    only(admin)
    require role != admin || from != caller else "somebody has to stay admin"
    Account(from).has[role] = false
    emit Revoked(role, from)
  }

  external mint(amount: UInt) {
    only(minter)
    minted += amount
  }

  abi { view minted, hasRole = Account.has }
}
```

`bool[Role]` is a list with one entry for each member of the `enum`, so one address can have several roles. A new role is one more word in the first line.

`mint` stands for whatever the role allows. In a contract with a token it changes the balances as well.

## A delay

```hence from=examples/patterns/Timelock.hence
// The owner announces a new fee two days before it counts, so that everybody can leave before.
contract Timelock {
  const NOTICE = 2 * 86400
  state owner: address
  state fee, planned: UInt
  // The time from which the planned fee can be taken over. Zero: nothing is planned.
  state ready: uint256
  invariant fee <= 1000 && planned <= 1000

  event Planned(UInt, UInt)
  event Changed(UInt)

  constructor() { owner = caller }

  external plan(newFee: UInt) {
    require caller == owner else "not the owner"
    require newFee <= 1000 else "more than 10 %"
    planned = newFee
    ready = now + NOTICE
    emit Planned(newFee, now + NOTICE)
  }

  external cancel() {
    require caller == owner else "not the owner"
    ready = 0
  }

  // Anybody can carry out what was announced.
  external change() {
    require ready > 0 else "nothing is planned"
    require now >= ready else "too early"
    fee = planned
    ready = 0
    emit Changed(planned)
  }

  abi { view fee, planned, ready }
}
```

The two days are of use only if people can leave during that time. So the methods with which they leave must not depend on the owner.

`change` can be called by everybody. The owner has decided already, and nobody gains by waiting for one person.

## Several signers

```hence from=examples/patterns/Council.hence
// Ether that leaves only if two of three members agree.
contract Council {
  enum Seat { first, second, third }
  const NEEDED = 2
  entity Payment(id: UInt) {
    to: address
    // What is still to be paid. Zero: paid, or never proposed.
    amount: uint256
  }
  relation agrees(Payment, address): bool
  state member: address[Seat]
  // `planned` is the ether of all open payments.
  state count, planned: uint256
  invariant sum(Payment.amount) == planned
  invariant each p: Payment, count > p || p.amount == 0

  event Proposed(UInt, address, UInt)
  event Paid(UInt, address, UInt)

  constructor(members: address[Seat]) {
    require members[first] != members[second] && members[second] != members[third] && members[first] != members[third] else "each member has one seat"
    member = members
  }

  function sits(a: address) = a == member[first] || a == member[second] || a == member[third]
  function votes(p: Payment) = sum k in Seat { if agrees(p, member[k]) then 1 else 0 }

  receive() { }

  external propose(to: address, amount: UInt) {
    require sits(caller) && amount > 0 else "not a member, or no amount"
    let p = Payment(count)
    p.to = to
    p.amount = amount
    planned += amount
    agrees(p, caller) = true
    let id = count
    count += 1
    emit Proposed(p, to, amount)
    return id
  }

  external agree(p: Payment) {
    require sits(caller) else "not a member"
    require p.amount > 0 else "nothing to decide"
    agrees(p, caller) = true
  }

  external pay(p: Payment) {
    require p.amount > 0 else "nothing to pay"
    require votes(p) >= NEEDED else "too few votes"
    let amount = p.amount
    p.amount = 0
    planned -= amount
    send(p.to, amount)
    emit Paid(p, p.to, amount)
  }

  abi { view member, count, planned, amountOf = Payment.amount }
}
```

- **`votes` counts seats and not calls.** Whoever agrees twice still has one vote. That is why the constructor demands three different members.
- **`p.amount = 0` stands beside the payment.** Without this line the same decision could be paid again and again. The books find it: `planned` would no longer be the sum of all payments.
- **A payment that fails stays open.** If the receiver refuses the ether, the whole call is undone, and the members can try again.

## A pause

```hence from=examples/patterns/Pausable.hence
// A guardian stops new deposits at once. Only the owner opens again, and nobody can stop a withdrawal.
contract Pausable {
  entity Saver(who: address) { balance: UInt }
  state owner, guardian: address
  state paused: bool
  state held: UInt
  invariant sum(Saver.balance) == held
  invariant held <= 2^128

  event Paused(address)
  event Opened(address)

  constructor(watch: address) {
    owner = caller
    guardian = watch
  }

  external pause() {
    require caller == guardian || caller == owner else "not allowed"
    paused = true
    emit Paused(caller)
  }

  external open() {
    require caller == owner else "not the owner"
    paused = false
    emit Opened(caller)
  }

  external payable deposit() {
    require !paused else "paused"
    require held + paid <= 2^128 else "full"
    Saver(caller).balance += paid
    held += paid
  }

  // No test of `paused` here.
  external withdraw(amount: UInt) {
    require amount <= Saver(caller).balance else "not covered"
    Saver(caller).balance -= amount
    held -= amount
    send(caller, amount)
  }

  abi { view paused, balanceOf = Saver.balance }
}
```

Who may stop and who may open again are two questions. A guardian who has to act fast often holds a key that is less safe, so this key can only stop.

`withdraw` does not look at `paused`. Its list of reasons in the report proves this to every user: a pause is not among them.

## Shares of an income

```hence from=examples/patterns/Splitter.hence
// Shares all ether that arrives among some people in fixed parts. Each one takes the own part at any time.
contract Splitter {
  enum Seat { first, second, third }
  const parts[Seat] = [50, 30, 20]

  state member: address[Seat]
  state taken: uint256[Seat]

  event Taken(Seat, UInt)

  constructor(members: address[Seat]) { member = members }

  receive() { }

  // Everything that ever arrived.
  function income() = self.balance + sum k in Seat { taken[k] }
  function due(k: Seat) = income() * parts[k] / 100 - taken[k]

  external view dueOf(k: Seat) = due(k)

  external take(k: Seat) {
    let amount = due(k)
    require caller == member[k] else "not your part"
    require amount > 0 else "nothing to take"
    taken[k] += amount
    send(caller, amount)
    emit Taken(k, amount)
  }

  abi { view member, taken }
}
```

`receive()` accepts ether that comes without a method. The formula `income()` needs no field of its own: what the contract has, plus what it has paid out, is all that ever came. It also counts ether that arrived without a call.

Nothing is lost by rounding. What is too little for a whole wei stays in the contract and counts at the next time.

`taken[k] += amount` is the only protection against taking twice. No rule of this contract guards it, because nothing says how much has come in. [Split](../examples/books/Split.hence) writes that down, and there a rule does:

```hence from=examples/books/Split.hence
  // What has not been taken yet is here.
  invariant income - sum k in Partner { taken[k] } <= self.balance
  …
  receive() {
    income += paid
    emit Income(caller, paid)
  }
```

Take `taken[k] += amount` out of `Split`, and the build says that [the call can leave less ether than it owes](reference/invariants.md#the-ether-that-the-contract-owes). A [theorem](checking/theorems.md) in the same folder says it for whole histories: a group that is alone gets no more than the books say.

The counter has a price:

- **A payment costs more.** Each one writes the field `income`. In a test this made a transaction of 21,134 gas one of 27,568.
- **Some contracts cannot pay in.** `transfer` and `send` of Solidity pass on only 2,300 gas, which is not enough for that write, so such a payment fails. The splitter above accepts it.
- **Ether that arrives without a call is not counted,** so nobody gets it.

## An escrow

```hence from=examples/patterns/Escrow.hence
// Deals between two people. The buyer pays ether and releases it when the goods have arrived. The seller can give it back,
// and after the deadline the buyer can take it back.
contract Escrow {
  entity Deal(id: UInt) {
    buyer, seller: address
    // What the deal still holds. Zero: it does not exist or is over.
    amount: uint256
    deadline: uint256
  }
  state count: uint256
  state held: UInt
  invariant sum(Deal.amount) == held
  // The ether of all open deals is here.
  invariant held <= self.balance
  // Nobody has written into the deals that do not exist yet.
  invariant each d: Deal, count > d || d.amount == 0

  event Opened(UInt, address, address, UInt)
  event Closed(UInt, address)

  external payable open(seller: address, deadline: UInt) {
    require paid > 0 && seller != zero && deadline > now
    let deal = Deal(count)
    deal.buyer = caller
    deal.seller = seller
    deal.amount = paid
    deal.deadline = deadline
    held += paid
    let id = count
    count += 1
    emit Opened(id, caller, seller, paid)
    return id
  }

  transition close(deal: Deal, to: address) {
    require deal.amount > 0 else "not open"
    let amount = deal.amount
    deal.amount = 0
    held -= amount
    send(to, amount)
    emit Closed(deal, to)
  }

  external release(deal: Deal) {
    require caller == deal.buyer else "not the buyer"
    close(deal, deal.seller)
  }

  external giveBack(deal: Deal) {
    require caller == deal.seller else "not the seller"
    close(deal, deal.buyer)
  }

  external takeBack(deal: Deal) {
    require caller == deal.buyer && now > deal.deadline else "not yet"
    close(deal, deal.buyer)
  }
  abi {
    event Opened(indexed uint256, indexed address, indexed address, uint256)
    event Closed(indexed uint256, indexed address)
  }
}
```

- **The rule `sum(Deal.amount) == held`** says that all open deals together are what the contract has to keep.
- **The rule `held <= self.balance`** says that the contract has this ether. It costs no gas, because no code computes it.
- **`amount` is also the state of the deal.** Zero means that nothing is left to pay, so a second field for "open" could only contradict it.
- **After the deadline the buyer decides alone.** The seller who has delivered should ask for the release before. If you want it the other way round, exchange the two in `takeBack`.

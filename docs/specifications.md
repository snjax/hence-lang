# Writing good specifications

`Verified` means that the bytecode does what the file says. It does not mean that the file says what you want. This page is about the second half, which no tool can do for you alone: how to write a file that a reader can check, and rules that find a mistake.

## What a certificate does not find

This contract keeps ether for people. Everybody can take back what they brought.

```hence verified
contract Purse {
  entity Saver(who: address) { balance: uint256 }

  external payable put() { Saver(caller).balance += paid }

  external take() { send(caller, Saver(caller).balance) }
}
```

Hence proves it, and the first saver empties it. `take` pays the balance and leaves it as it was, so it can be called again and again, with the ether of all others. The file says exactly that, and the bytecode does it.

The mistake is a line that is **missing**. No rule in the file contradicts it, so nothing can be refused.

## Keep books

Say what you owe. For ether one rule is enough:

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

The same forgotten line, and now Hence shows it. The rule says that the contract [always has the ether](reference/invariants.md#the-ether-that-the-contract-owes) that belongs to its savers.

No rule can mention the balance of a token. There you keep the total in a field, and the rule compares this field with the records. It looks like this, here again with ether:

```hence unproved
contract Purse {
  entity Saver(who: address) { balance: uint256 }
  // The ether that belongs to the savers.
  state held: uint256
  invariant sum(Saver.balance) == held

  external payable put() {
    Saver(caller).balance += paid
    held += paid
  }

  external take() {
    held -= Saver(caller).balance
    send(caller, Saver(caller).balance)
  }
}
```

```text
take(), line 14, success 3.3
    The call can break the invariant in line 5: sum(Saver.balance) == held
    For example with
      caller = 0
      held 1 → 0, Saver.balance[caller] 1
```

Beside each payment stands a line that takes the amount out of the books, and the rule asks which record it belongs to.

Do this for everything that the contract holds: one rule for the ether, one field for each token. If the amount is in one place only, such as the rest of a lot, count both what is left and what is gone: `sold + left == lot`.

**The limit of this method.** If both lines are missing, the debit of the record and the debit of the books, the contract verifies again. For ether, add `invariant held <= self.balance`, and this is refused too. For a token no rule of the contract ties the books to the payment, so keep the three lines together, and read them as one.

**A theorem can tie them,** as long as the token is honest. Take [FeeVault](../examples/books/FeeVault.hence), a vault for one token that keeps its savings in `pot` and its income in `fees`. If a withdrawal lowers `pot` by the payment alone and adds the fee to `fees`, the fee is in the books twice, and the contract verifies. This [statement](checking/theorems.md#ordinary-statements) about a group `G` that is alone in the contract finds it, and `hence theorem` shows the calls:

```lean
h.others G = [] → h.gain G h.now.coin + h.now.pot + h.now.fees ≤ 0
```

It says that what the group has taken out and what the books still owe are together no more than what the group has paid in.

**Do not ask for the books with `?`.** With `held = ?` Hence computes the value that fits the rule. A forgotten debit then fits as well, and the mistake is hidden again. Use `?` for what follows from your decisions, and never for the number that shall check them.

## Say which number you want

Write `max ? { … }` or `min ? { … }`, and not the division that you have derived from it. The condition is what you can discuss with others: "the greatest number of shares that is worth no more than the deposit". And it says who gains from rounding.

**Round against the one who calls.** What the contract gives is rounded down, what it asks for is rounded up. Then write the rule that proves it: the value of a share, or cash and debts together, does not fall. In the [vault](patterns/vaults.md) and in the [loan](patterns/vaults.md#a-loan-with-interest) the wrong direction is refused because of this rule. Without the rule it would verify.

## Rules worth writing

| Kind | Example |
| --- | --- |
| Total | `sum(Account.balance) == supply` |
| Limit | `supply <= cap`, `fee <= 1000` |
| Never falls | `nondecreasing((assets + 1) / (supply + 1))` |
| Two fields that belong together | `released + held == granted` |
| Each record | `each p: Position, p.debt <= p.limit` |
| What does not exist yet | `each o: Offer, count > o \|\| o.left == 0` |

Ask for each of them who gains if it is false. A rule that nobody would miss only makes the file longer.

**Promise what the user needs, not what the code does.** `fee <= 1000` binds the owner, so a user need not trust the owner. `price >= 0` promises nothing, since a number cannot be negative.

**A rule can also be too strong.** If it is false for a call that you want, Hence refuses the contract with an example. Look at the example before you change the method: sometimes the rule is wrong and sometimes the method is.

## Read the reasons

For each method the report lists every reason for which a call can fail, and the list is proved to be complete. Read it with three questions.

**Is the right person asked?** The list of a method for the owner has to contain `caller != owner`. If it does not, everybody can call it.

**Can somebody else stop it?** Here a seller hands over a deed for a price:

```hence verified
contract Deed {
  state owner, buyer: address
  state price: uint256

  constructor() { owner = caller }

  external payable buy() {
    require price == 0 && paid > 0 else "sold"
    buyer = caller
    price = paid
  }

  external finish() {
    require caller == buyer && price > 0 else "not the buyer"
    send(owner, price)
    owner = buyer
    price = 0
  }

  abi { view owner, price }
}
```

```text build
line 15: owner does not accept the ether, or there is too little of it
```

An owner who refuses the ether keeps the deed from the buyer, and the ether stays in the contract. Let the owner take the price in a method of their own, as in the [auction](patterns/auctions.md).

**Is a way out closed?** Look at the methods with which people get their money back. If the list contains a pause, a deadline or a limit, ask whether you want this.

## Look for lines that no rule guards

Take a line out that changes a field, and build again. If the contract is still verified, no rule depends on this line. That is often right: `next = to` in a contract with an owner is a decision, and the line itself is the specification. But then you know that you have to read it yourself.

We did this with each such line in the [patterns](patterns.md). About half of them are guarded by a rule, 101 of 198. Among the others are typically:

- who may do something: `owner = caller`,
- when something began: `last = now`,
- how much of a gain is a fee.

This showed us three mistakes that would have cost money. An auction could hand over its lot twice, and a sale could sell more than it had: both got books for their tokens. And in the loan the line `owner = caller` was guarded by nothing because nothing used it. The lender had no way to take the ether out again.

## Write for the reader

- **Names from the task.** `held`, `refund`, `earned`, and not `amount1`.
- **A `function` for each idea that has a name.** `price()`, `due(k)`, `votes(p)`. The view and the method then use the same formula.
- **The conditions first,** each with an answer for the caller. A `require` with a name tells more than an uncovered debit.
- **A comment says why.** What a line does stands in the line.
- **Old values with a name.** `let amount = fees`, then `fees = 0` and `send(owner, amount)`. All changes happen together at the end, so Hence refuses a line that reads `fees` below its change.

## If Hence cannot prove it

The answer is one of three: the example shows a real mistake, a rule is missing that you know and Hence does not, or the search was not long enough.

- **Declare limits.** A field of type `UInt` needs one. Choose it large enough for every use and far below 2^256, for example `10^30`.
- **Say what you know.** If two fields always fit together, write the rule. Hence uses each invariant for every other proof.
- **Fewer cases in a method.** Each `if` adds ways through a method, and Hence proves each of them. Two methods are often easier to prove, and easier to read.

[Troubleshooting](troubleshooting.md) explains the messages.

## Before you use it

1. Each thing of value has books, and each payment has its debit beside it.
2. Each rounding has a direction, and a rule that proves it.
3. The reasons of each method are what you expect.
4. You have read the lines that no rule guards.
5. You know what you assume about each contract that you call. The report names it.
6. Somebody else has read the file. It is short enough for that.

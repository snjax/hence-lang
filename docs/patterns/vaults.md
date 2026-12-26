# Money that grows

Part of the [patterns](../patterns.md). In all of these an amount changes for many people at once: a gain, a reward, an interest. No method runs over all people. Each contract keeps **one common number**, and everybody's amount follows from it.

| Contract | The common number |
| --- | --- |
| Vault | What a share is worth: `assets` and `supply` |
| Staking | What a unit of stake has earned so far: `perUnit` |
| Loan | What a unit of debt has become: `index` |
| Vesting | The time |

## A vault with a fee on the gain

```hence from=examples/patterns/Savings.hence
import "../core/tokens/ERC20.hence"

// A vault whose manager gets a tenth of each gain, paid in new shares. Nobody's share loses value by it.
contract Savings {
  endpoint Asset using ERC20
  const LIMIT = 10^30
  // Shares that belong to nobody. They keep the first holder from raising the price against the next one.
  const VIRTUAL = 10^6

  entity Holder(who: address) { shares: UInt }
  state asset: Asset
  state manager: address
  state assets, supply: UInt
  invariant sum(Holder.shares) == supply
  invariant assets <= LIMIT && supply <= LIMIT * VIRTUAL
  invariant nondecreasing((assets + 1) / (supply + VIRTUAL))

  event Deposit(address, UInt, UInt)
  event Withdraw(address, UInt, UInt)
  event Gain(UInt, UInt)

  constructor(token: Asset) {
    asset = token
    manager = caller
  }

  external deposit(amount: UInt) {
    let minted = max ? { minted * (assets + 1) <= amount * (supply + VIRTUAL) }
    require minted > 0 else "too little"
    require assets + amount <= LIMIT && supply + minted <= LIMIT * VIRTUAL else "full"
    receive amount of asset
    assets += amount
    supply += minted
    Holder(caller).shares += minted
    emit Deposit(caller, amount, minted)
    return minted
  }

  external redeem(units: UInt) {
    let amount = max ? { amount * (supply + VIRTUAL) <= units * (assets + 1) }
    Holder(caller).shares -= units
    supply -= units
    assets -= amount
    pay amount of asset
    emit Withdraw(caller, amount, units)
    return amount
  }

  // The fee is worth a tenth of the gain at the price after it.
  external gain(amount: UInt) {
    require assets + amount <= LIMIT else "full"
    let fee = max ? { 10 * fee * (assets + amount + 1) <= amount * (supply + fee + VIRTUAL) }
    require supply + fee <= LIMIT * VIRTUAL else "full"
    receive amount of asset
    assets += amount
    supply += fee
    Holder(manager).shares += fee
    emit Gain(amount, fee)
  }

  abi { view sharesOf = Holder.shares, totalAssets = assets, totalSupply = supply }
}
```

- **`nondecreasing(…)` is the promise to the holders:** no call, by anybody, makes a share worth less. The manager's fee is paid in new shares, and it takes from the gain only.
- **Everything is rounded against the one who calls.** `minted` and `amount` are rounded down. If one of them were rounded up, the others would pay for it, and Hence would refuse the contract.
- **An empty vault has a price as well.** `(assets + 1) / (supply + VIRTUAL)` always has a value, as if one unit of the token and `VIRTUAL` shares were there from the beginning. They belong to nobody. The same formula stands in `deposit`, in `redeem`, in the fee and in the rule. `supply` can become `VIRTUAL` times as large as `assets`, and so its limit is larger too.
- **A share is only a millionth of a unit at the start.** So show six more decimals than the token has.
- **The rule does not limit the fee to a tenth.** A fee that takes all of the gain keeps the price as well. The tenth stands only in the line that computes `fee`, so read this line yourself.

### Why a million shares that nobody owns

Whoever holds the first shares can raise their price with a gift. A deposit is rounded down to whole shares, so the next depositor loses up to almost the price of one share, and a part of that goes to the one who gave. This is the inflation attack.

With `VIRTUAL = 1` it pays. All amounts are in the smallest unit of the token:

| Step | Shares |
| --- | --- |
| The attacker deposits 6 | 6 |
| The attacker calls `gain(1)` | the fee is rounded to 0 |
| Two others deposit 2 each | 1 each, worth 1.33 |
| The attacker redeems 6 shares | gets 8 and has paid 7 |

With `VIRTUAL = 10^6` the attacker gets 6 back in the same steps. The shares are so small that there is hardly anything to round away.

**No certificate excludes this attack.** The vault with one virtual share verifies too, because it does what its file says, and no call makes a share worth less. What helps is to know the attack.

A least number of shares as an argument of `deposit` protects against a price that changes while the transaction waits. It does not help somebody who asks the vault for the number only after the gift.

### What the vault believes

The vault counts `amount` after the token has answered `true`, and does not ask for its own balance. A token that keeps a fee, or changes balances by itself, can leave it with less than `assets`. The certificate promises nothing about the token, unless the endpoint is [`certified`](../reference/calls.md).

## Rewards for stakers

```hence from=examples/patterns/Staking.hence
import "../core/tokens/ERC20.hence"

// Rewards for stakers, in proportion to stake and time. The sponsor pays the rewards in advance.
contract Staking {
  endpoint Asset using ERC20
  const ONE = 10^18

  entity Staker(who: address) {
    staked: UInt
    // What a unit of stake had earned when this person was last here.
    seen: UInt
    earned: uint256
  }
  state asset, reward: Asset
  state total: UInt
  // Reward units that each second brings to all stakers together.
  state rate: UInt
  state last: uint256
  state perUnit: UInt
  invariant sum(Staker.staked) == total
  invariant total <= 2^112
  invariant rate <= 2^64
  invariant perUnit <= 2^192

  constructor(stake: Asset, pays: Asset, perSecond: UInt) {
    require stake != pays && perSecond <= 2^64
    asset = stake
    reward = pays
    rate = perSecond
  }

  function current() = if total == 0 then perUnit else perUnit + rate * (now - last) * ONE / total
  function due(s: Staker) = s.earned + s.staked * (current() - s.seen) / ONE

  transition settle(s: Staker) {
    let next = current()
    require next <= 2^192
    s.earned = due(s)
    s.seen = next
    perUnit = next
    last = now
  }

  external view earnedBy(s: Staker) = due(s)

  external stake(amount: UInt) {
    let me = Staker(caller)
    settle(me)
    require total + amount <= 2^112 else "full"
    receive amount of asset
    me.staked += amount
    total += amount
  }

  external unstake(amount: UInt) {
    let me = Staker(caller)
    settle(me)
    require amount <= me.staked else "not covered"
    me.staked -= amount
    total -= amount
    pay amount of asset
  }

  external claim() {
    let me = Staker(caller)
    let next = current()
    let amount = due(me)
    require next <= 2^192
    me.earned = 0
    me.seen = next
    perUnit = next
    last = now
    pay amount of reward
  }

  abi { view stakedBy = Staker.staked, total, rate }
}
```

- **`settle` stands before every change of a stake.** Until now the person has earned with the old stake, and from now on with the new one.
- **`perUnit` only grows,** and `s.seen` keeps what it was when this person was last here. The difference, times the stake, is what has been earned since.
- **`claim` does what `settle` does and sets `earned` to zero.** It cannot call `settle`, because both would set `me.earned`, and a method can set a field only once.
- **No rule guards the rewards of a single person.** Without `me.earned = 0` the same reward could be claimed again and again, and the contract would still verify. Read `settle` and `claim` line by line.
- **The contract does not promise that there are enough rewards.** If the sponsor has paid in too little, `claim` fails, and `unstake` works nevertheless. The two do not depend on each other. That is worth more than a common method for both.

## Earned over time

```hence from=examples/patterns/Vesting.hence
import "../core/tokens/ERC20.hence"

// A grant of tokens that is earned over time, with a cliff. The employer can stop it: what is earned until then stays earned.
contract Vesting {
  endpoint Asset using ERC20
  state asset: Asset
  state employer, person: address
  // `held` is what the contract has not paid out yet.
  state granted, released, held: uint256
  state begin, cliff, length: UInt
  // The time at which the employer stopped the grant. Zero: it runs.
  state stopped: uint256
  invariant released + held == granted
  invariant 0 < length && cliff <= length

  event Released(UInt)
  event Stopped(UInt)

  constructor(token: Asset, who: address, start: UInt, wait: UInt, duration: UInt) {
    require who != zero && duration > 0 && wait <= duration
    asset = token
    employer = caller
    person = who
    begin = start
    cliff = wait
    length = duration
  }

  function earned(t: UInt) =
    if t < begin + cliff then 0
    else if t >= begin + length then granted
    else granted * (t - begin) / length

  external view earnedAt(t: UInt) = earned(t)

  external fund(amount: UInt) {
    require caller == employer && stopped == 0 else "not allowed"
    receive amount of asset
    granted += amount
    held += amount
  }

  external release() {
    let due = (if stopped > 0 then granted else earned(now)) - released
    require due > 0 else "nothing to release"
    released += due
    held -= due
    pay due of asset to person
    emit Released(due)
  }

  // What is not earned yet goes back. The rest is all that is left of the grant, so it is earned.
  external stop() {
    require caller == employer && stopped == 0 else "not allowed"
    let keeps = earned(now)
    require keeps >= released
    stopped = now
    pay granted - keeps of asset to employer
    held -= granted - keeps
    granted = keeps
    emit Stopped(keeps)
  }

  abi { view person, granted, released, stopped }
}
```

- **`earned` is one formula with three parts:** before the cliff, during the time, and after it.
- **`stop` pays back what is not earned.** What was earned stays, and the person can take it later.
- **`released + held == granted`** says that nothing is lost: what the person has, plus what is still there, is the grant. If `stop` paid the employer without lowering `granted`, this rule would be broken.

## A loan with interest

```hence from=examples/patterns/Loan.hence
// Lends ether against ether of other people. A debt grows with a common index, so interest needs no loop over the debtors.
contract Loan {
  const ONE = 10^18
  // About 5 % a year: 1585489599 * 365 days / 10^18 = 0.05.
  const RATE = 1585489599

  entity Debtor(who: address) {
    // The debt in units that stay the same while the index grows.
    units: UInt
    pledge: uint256
  }
  state lender: address
  // `cash` can be lent, `drawn` is what the lender has taken out.
  state cash, drawn: uint256
  state pledged: UInt
  state total, index: UInt
  state last: uint256
  invariant sum(Debtor.units) == total
  invariant sum(Debtor.pledge) == pledged
  // What the lender has, in cash, in debts and in hand, never falls.
  invariant nondecreasing((cash + drawn) * ONE + total * index)
  invariant ONE <= index && index <= 2^96
  invariant total <= 2^112

  constructor() {
    lender = caller
    index = ONE
    last = now
  }

  function current() = index + index * RATE * (now - last) / ONE

  transition accrue() {
    let next = current()
    require next <= 2^96
    index = next
    last = now
    return next
  }

  external view debtOf(d: Debtor) {
    let debt = min ? { debt * ONE >= d.units * current() }
    return debt
  }

  external payable fund() { cash += paid }

  external draw(amount: UInt) {
    require caller == lender else "not the lender"
    require amount <= cash else "lent to others"
    cash -= amount
    drawn += amount
    send(lender, amount)
  }

  external payable pledge() {
    Debtor(caller).pledge += paid
    pledged += paid
  }

  // A debt is at most half of the pledge.
  external borrow(amount: UInt) {
    let worth = accrue()
    let me = Debtor(caller)
    let units = min ? { units * worth >= amount * ONE }
    require total + units <= 2^112 && amount <= cash else "not enough"
    require 2 * (me.units + units) * worth <= me.pledge * ONE else "pledge more"
    me.units += units
    total += units
    cash -= amount
    send(caller, amount)
  }

  external payable repay() {
    let worth = accrue()
    let me = Debtor(caller)
    let units = max ? { units * worth <= paid * ONE }
    require units <= me.units else "more than the debt"
    me.units -= units
    total -= units
    cash += paid
  }

  external withdraw(amount: UInt) {
    let worth = accrue()
    let me = Debtor(caller)
    require amount <= me.pledge else "not covered"
    require 2 * me.units * worth <= (me.pledge - amount) * ONE else "the debt needs it"
    me.pledge -= amount
    pledged -= amount
    send(caller, amount)
  }

  abi { view cash, drawn, index, unitsOf = Debtor.units, pledgeOf = Debtor.pledge }
}
```

- **`units` stay the same while `index` grows.** The debt is `units * index / ONE`, and so it grows for all debtors at once.
- **The lender never loses by rounding.** `nondecreasing((cash + drawn) * ONE + total * index)` says that everything the lender has, in the contract, in debts and in hand, never falls. `borrow` rounds the units up, and `repay` rounds them down. Hence refuses each of them the other way round.
- **`accrue()` stands in the first line** of every method that uses the debt. In all of them `worth` is the index of this moment.
- **`RATE` is the interest for a second,** and `index * RATE * time` adds interest on interest at each call.

What this small contract leaves out: a price, since both sides are ether, and a way to sell the pledge of a debtor who does not pay. Both come with [prices](oracles.md) and [auctions](auctions.md).

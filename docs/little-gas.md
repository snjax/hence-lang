# Specifications that cost little gas

A specification says what a contract does, and the compiler chooses the code. So most of what you know about cheap Solidity is not your task here. **What stays your decision is which values exist, how far they can grow, and what a caller learns from a refusal.** This page shows what these decisions cost.

The numbers below an example are from its report by `hence build`: proved bounds for one call, without the price of the transaction itself. Those about Lender, 3pool and the Uniswap market were measured on a test chain. The bound of the constructor contains the price of the code, 200 gas for each byte. Build two versions and compare their reports, and you know the price of a line.

## Limit the numbers

A product of two amounts without a limit can need more than one word, and the code then has to calculate with several. A limit that no real amount reaches spares that:

```hence verified
contract Vault {
  entity Holder(who: address) { shares: uint256 }
  state assets, supply: uint256
  invariant assets <= 2^112 && supply <= 2^120

  external deposit(amount: UInt) {
    require assets + amount <= 2^112
    let minted = max ? { minted * (assets + 1) <= amount * (supply + 10^6) }
    require supply + minted <= 2^120
    assets += amount
    supply += minted
    Holder(caller).shares += minted
    return minted
  }
}
```

```text build
constructor  at most 29,461 gas
…
deposit(uint256)  at most 66,542 gas
```

Without the invariant and the two `require` the vault does the same for every real amount. But its code is almost six times as long:

<!-- hence verified
contract Vault {
  entity Holder(who: address) { shares: uint256 }
  state assets, supply: uint256

  external deposit(amount: UInt) {
    let minted = max ? { minted * (assets + 1) <= amount * (supply + 10^6) }
    assets += amount
    supply += minted
    Holder(caller).shares += minted
    return minted
  }
}
-->
```text build
constructor  at most 171,194 gas
…
deposit(uint256)  at most 72,995 gas
```

**A limit is a part of the contract.** A call beyond it reverts, also one that pays back a debt. So choose a number far above every real amount, such as 2^112 for a token with 18 decimals. Write it as an invariant, so that every method can use it, and as a `require` above the formula.

**Limits also let fields share a slot.** The compiler can put fields with the same keys into one slot if they take at most 256 bits together, and it does so where it expects cheaper calls. What limits a field is its type, such as `uint128`, or an invariant. Without a limit a `UInt` and a `uint256` take a slot each.

**So write `< 2^128`, not `<= 2^128`.** The number 2^128 itself takes 129 bits. Two fields with this limit need two slots, and a call that uses both pays for both. The type `uint128` has the smaller limit by itself. The report of a build names a limit that keeps fields apart only by its last value. It is a hint, and the build changes nothing: a contract that refuses one more value is another contract, and the choice is yours. If you change the limit, change the `require` that keeps it, too.

**An exact answer for every amount up to 2^256 is a promise, and it has a price.** Our [Uniswap market](../examples/core/uniswap/Exchange.hence) makes it. The contract of 2018 does not: it refuses a trade if one of its products reaches 2^256. You can decide the same with one `require`:

```hence verified
contract Quote {
  // What a sale brings from the reserves x and y, after a fee of 0.3 %.
  external view receives(x: UInt, y: UInt, sold: UInt) {
    require x > 0 && y > 0 && sold > 0
    require 997 * sold * y < 2^256 && 1000 * x + 997 * sold < 2^256
    let bought = max ? { bought * (1000 * x + 997 * sold) <= 997 * sold * y }
    return bought
  }
}
```

```text build
constructor  at most 32,467 gas
…
receives(uint256,uint256,uint256)  at most 415 gas
```

Without the second `require` it has an answer for every amount:

<!-- hence verified
contract Quote {
  // What a sale brings from the reserves x and y, after a fee of 0.3 %.
  external view receives(x: UInt, y: UInt, sold: UInt) {
    require x > 0 && y > 0 && sold > 0
    let bought = max ? { bought * (1000 * x + 997 * sold) <= 997 * sold * y }
    return bought
  }
}
-->
```text build
constructor  at most 157,182 gas
…
receives(uint256,uint256,uint256)  at most 6,133 gas
```

**The cheaper contract refuses calls that the other one answers,** and the report names both conditions as reasons to revert. As long as the reserves and the amount are below 2^112, no call is refused. In the whole market such limits saved 257,354 gas for the deployment and 23,383 in the 27 calls of our test. The market in our examples keeps the promise.
<!-- next/perf.md, perf-spec, 26 December, compiled with 472225d35. The narrower market has no certificate. Decided by team-lead: the market keeps pricing every amount. -->

## Store what happened, not what follows

A field that changes costs up to 22,100 gas in a call, and one that is only read up to 2,100. So store what the calls decide, and calculate the rest where somebody asks for it:

```hence verified
contract Shares {
  state budget, units: uint256

  external fill(n: uint256) {
    require units > 0
    budget += n
  }

  external enter(n: uint256) {
    require n > 0
    units += n
  }

  external view rate() = if units == 0 then 0 else budget / units
}
```

```text build
fill(uint256)  at most 24,323 gas
…
enter(uint256)  at most 22,231 gas
…
rate()  at most 4,341 gas
```

With `rate` as a third field, both methods have to write it. The view is cheaper then, but every change costs a lot more:

<!-- hence verified
contract Shares {
  state budget, units, rate: uint256
  invariant units == 0 || rate == budget / units

  external fill(n: uint256) {
    require units > 0
    let sum = budget + n
    budget = sum
    rate = sum / units
  }

  external enter(n: uint256) {
    require n > 0
    let all = units + n
    units = all
    rate = budget / all
  }

  abi { view rate }
}
-->
```text build
fill(uint256)  at most 46,811 gas
…
enter(uint256)  at most 46,452 gas
…
rate()  at most 2,205 gas
```

Our [Lender](../examples/core/Lender.hence) takes a toll, a thousandth of the loan. It is a [`function`](reference/expressions.md#formulas) of the loan and no field. With a field, each loan cost 17,862 gas more and got the same answers.

**An event needs no old value.** `emit Moved(level, next)` costs 267 gas more in each call than `emit Moved(next)`, and the event before has already told what `level` was.

**You need not avoid sums and multiples.** If an invariant gives a field as a sum, a difference or a multiple of others, as in `sold + open == 500` or `fee == sold * 3`, the compiler can leave it out of the storage. We built a sale with all three fields and one with `sold` alone, and got the same bytes. Write the one that is easier to read.

**Keep a total that guards money.** `sum(Saver.balance) == held` is the rule that [finds a forgotten debit](specifications.md#keep-books). In this version `held` costs a slot, up to 22,100 gas when it was 0 before and 5,000 otherwise, even if nothing but the rule reads it. That is the price of the check, and it is worth paying. A later version will leave such totals out of the storage, so keep them in the text.
<!-- Not accepted yet, decided by team-lead on 26 December. When the rule has joined, this paragraph says: a total that only a rule reads costs nothing as UInt. As uint256 it costs about 5,000 gas in every call that writes it and about 22,100 the first time, because a call has to fail when the total overflows, and only the stored value shows that. As soon as a view, an event, a call or a condition uses a UInt total, it has a slot again. The compiler then refuses the contract if the total can outgrow one word, and names the line that needs the value. A total also keeps its slot if its entries are UInt and only the stored total shows that they fit a word. Escrow.held, Loan.pledged and OrderBook.held become UInt. -->

## Name the errors

A text in a `require` stands in the code. A named error needs four bytes:

```hence verified
contract Door {
  error NobodyEnters()
  error Closed()
  error Full(UInt)
  state limit, count, until: uint256

  constructor(places: uint256, end: uint256) {
    limit = places
    until = end
  }

  external enter(n: uint256) {
    require n > 0 else NobodyEnters()
    require now < until else Closed()
    require count + n <= limit else Full(count)
    count += n
  }
}
```

```text build
constructor  at most 66,920 gas
```

With the texts `"nobody wants to enter"`, `"the door is closed for today"` and `"there is no room left"` it is more:

<!-- hence verified
contract Door {
  state limit, count, until: uint256

  constructor(places: uint256, end: uint256) {
    limit = places
    until = end
  }

  external enter(n: uint256) {
    require n > 0 else "nobody wants to enter"
    require now < until else "the door is closed for today"
    require count + n <= limit else "there is no room left"
    count += n
  }
}
-->
```text build
constructor  at most 90,132 gas
```

In a small contract with four reasons, each text of 16 characters added about 9,300 gas to the constructor, each one of 32 about 12,000, each one of 64 about 19,000, and each named error about 2,900. So keep a text short, if you want one.

A call that succeeds costs almost the same with both. An error can also carry a value, as `Full` does here. A text is easier to read in a wallet that doesn't know your contract.

## Ask the same question in the same words

If two methods contain the same formula, the compiler can put it into the code once. In a small pool we wrote a price twice, and then once as a [`transition`](reference/methods.md#transitions): the bytes were the same.

It does not see that two different formulas always have the same answer. If a deposit and a withdrawal need the same number, describe it with the same condition in both, best in one `transition` with a name. In [3pool](../examples/core/ThreePool.hence) the transition `released` takes the place of three similar conditions. That made the deployment cheaper by 821,611 of 3,577,886 gas, and no successful call of our test dearer.

**Let the transition return the finished number,** such as the payout, and not a step on the way that each caller has to continue. In a trial with 3pool the second form saved almost as much for the deployment, but the 30 calls of our test cost 40,009 gas more than with three separate conditions.
<!-- next/perf.md, 26 December. The deployment: perf-lead on 507ac526c with `--clock 64`, two histories. This changes when the searches of all methods share their code (after batch 4): then `released` saves only 190,985, and a call costs 450 more on average. It stays in the source because it is the clearer text (team-lead). The second form: perf-spec on 37517d5c6, 784,316 less for the deployment, 30 calls 40,009 dearer than the unchanged pool (2,507,551) and 71,238 dearer than `released`. -->

## Ask first what usually decides

If the answer to one question makes a second one needless, put the second one inside of the first `if`. The LP token of 3pool has to know whether a spender has an unlimited allowance and whether it is the pool itself. Usually the allowance decides, so the token looks at it first:

```hence from=examples/core/CurveLP.hence
    if limit(owner, spender) != unlimited {
      if spender != issuer {
        limit(owner, spender) -= amount
      }
    }
```

A transfer with an unlimited allowance costs 2,125 gas less this way than with the two questions in the other order, because it doesn't read the address of the pool.

This holds for an `if`. The order of the `require` lines [decides which error a caller gets](reference/reverts.md#the-first-reason-counts), so it is a part of your contract.

**Keep simple facts, even if they look needless.** `require x > 0` costs a few gas, and it can spare the compiler more than that. Without such a line for the reserves the calls of 3pool became dearer.

## Choose the clearest text

These choices cost nothing or next to nothing, so make them for the reader:

* **A `transition` or its lines written out.** In Escrow, CurveLP and the Uniswap market both forms gave the same bytes.
* **The order of the changes, and of conditions without a reason.** We turned it round in five contracts. Two kept the same bytes and one the same size. The largest difference was in [CurveLP](../examples/core/CurveLP.hence): with the two changes of `burnFrom` in the other order, its code is 34 bytes shorter, and the bound for a call is 47 gas higher.
* **A rounding in the middle of a formula.** One division less saved 11 gas in a call, as long as all products fit into one word. So round where the protocol means it.
<!-- Compiled on bbac39ebc by core-release: Escrow, CurveLP, Vesting, Collectible, Savings. Bounds proved for both forms of CurveLP. The market and the rounding: perf-spec, next/perf.md. -->

## What the compiler does for you

| You may know this from Solidity | In Hence |
| --- | --- |
| Order the fields so that small ones share a slot | The order has no meaning. **The compiler decides which fields share a slot,** as far as their types and [limits](#limit-the-numbers) leave room for it. In a contract with [upgrades](reference/upgrades.md) each field has a slot of its own |
| `constant` | A [`const`](reference/expressions.md#constants) stands in the code |
| `immutable` | **A field that only the constructor sets is read from the storage in this version,** up to 2,100 gas in each call |
| `unchecked` | A check is left out where a proof shows that it can never fail |
<!-- not accepted yet: constants in the code (perf-const). Then the row about `immutable` changes. -->

## Measure it

```sh unrun
hence build Contract.hence first
hence build Changed.hence second
```

Compare the bounds of the methods that people call often. A bound is the dearest call that is possible, so a usual call can cost less. With `--runs N` you tell the compiler how many calls you expect for each deployment: a small number gives short code, and a large one cheap calls.

[Gas](gas.md) compares Hence with other compilers.

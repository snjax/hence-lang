# Prices

Part of the [patterns](../patterns.md).

No proof can say whether a price from outside is right. These patterns limit what a wrong one can do.

## A price that is not too old

```hence from=examples/patterns/FreshPrice.hence
// Sells credits for ether at a price in dollars. An oracle knows the price of ether, and an old answer is refused.
interface Feed {
  view latestRoundData(): (UInt, UInt, UInt, UInt, UInt)
}

contract FreshPrice {
  endpoint Source using Feed
  const OLDEST = 3600
  // A credit costs one dollar. The feed has 8 decimals.
  const UNIT = 10^8

  entity Buyer(who: address) { credits: uint256 }
  state feed: Source
  state treasury: address

  event Bought(address, UInt, UInt)

  constructor(source: Source) {
    feed = source
    treasury = caller
  }

  external payable buy() {
    let (round, price, started, updated, answered) = call feed.latestRoundData()
    require price > 0 && updated <= now && now - updated <= OLDEST else "no fresh price"
    let credits = max ? { credits * 10^18 * UNIT <= paid * price }
    require credits > 0 else "too little"
    Buyer(caller).credits += credits
    send(treasury, paid)
    emit Bought(caller, paid, credits)
    return credits
  }

  abi {
    view creditsOf = Buyer.credits
    // A negative price is no answer: the call reverts.
    Feed.latestRoundData(): (uint80, int256, uint256, uint256, uint80)
  }
}
```

- **`updated <= now` stands before the difference.** `now - updated` has no value if `updated` is later than now. The call would fail anyway, but without a reason that the caller understands.
- **The `abi` section gives the exact types of the feed.** The second value, the price, is an `int256` there. A negative price is no natural number, so the call reverts, which is what you want.
- **Look at the decimals.** `UNIT` belongs to this feed. The proof uses the number that you write and cannot know whether it is the right one.
- **The report shows no successful call of `buy()`.** `hence build` tries calls until one succeeds, but the contracts that it plays answer with at most four words, and this feed gives five. The method works: if one ether costs 3,000 dollars, `buy()` with one ether gives 3,000 credits.

## The middle one of three

```hence from=examples/patterns/Median.hence
// The middle one of three prices. One reporter alone, wrong or bought, cannot move it past the other two.
contract Median {
  enum Source { first, second, third }
  const OLDEST = 3600

  state reporter: address[Source]
  state reported, since: uint256[Source]

  event Reported(Source, UInt)

  constructor(reporters: address[Source]) {
    require reporters[first] != reporters[second] && reporters[second] != reporters[third] && reporters[first] != reporters[third] else "three different reporters"
    reporter = reporters
  }

  external report(from: Source, value: UInt) {
    require caller == reporter[from] else "not the reporter"
    require value > 0 else "no price"
    reported[from] = value
    since[from] = now
    emit Reported(from, value)
  }

  function least(a: UInt, b: UInt) = if a <= b then a else b
  function most(a: UInt, b: UInt) = if a <= b then b else a
  function middle(a: UInt, b: UInt, c: UInt) = most(least(a, b), least(most(a, b), c))

  external view price() {
    each k in Source { require now - since[k] <= OLDEST else "an old report" }
    return middle(reported[first], reported[second], reported[third])
  }

  abi { view reporter, reported, since }
}
```

If one of three reporters is wrong or bought, the middle price is still between the other two. If two of them agree on a wrong price, the contract is lost.

`middle` is written with a least and a greatest value, and not with a list that is sorted.

The price also fails if one of the reports is too old. If you want to go on with two of them, you need a rule for that, and it has to say which of the two prices counts.

## An average over time

```hence from=examples/patterns/AveragePrice.hence
// The average price since the last time somebody looked, from a sum of price times time, as in Uniswap V2.
contract AveragePrice {
  const PERIOD = 3600
  state keeper: address
  state price: UInt
  // The sum of price times seconds up to `last`, and what it was at the beginning of the period.
  state total, before: uint256
  state last, begin: uint256
  state average: UInt
  invariant price <= 2^128 && average <= 2^128
  invariant before <= total

  constructor(first: UInt) {
    require first <= 2^128
    keeper = caller
    price = first
    average = first
    last = now
    begin = now
  }

  function current() = total + price * (now - last)

  external set(value: UInt) {
    require caller == keeper && value <= 2^128 else "not allowed"
    total = current()
    last = now
    price = value
  }

  external close() {
    require now - begin >= PERIOD else "too early"
    let mean = max ? { mean * (now - begin) <= current() - before }
    require mean <= 2^128
    average = mean
    total = current()
    last = now
    before = current()
    begin = now
  }

  abi { view average, price }
}
```

`total` grows by price times seconds. The difference between two moments, divided by the time in between, is the average. A price that somebody moves for one block changes an average over an hour by a small part only.

`mean` is the greatest number with `mean * time <= difference`, so it is rounded down. If a price that is too low can harm you, use `min ?` and `>=`.

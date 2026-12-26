# Auctions and orders

Part of the [patterns](../patterns.md).

## The highest bid

```hence from=examples/patterns/Auction.hence
import "../core/tokens/ERC20.hence"

// Sells one lot of tokens for ether to the highest bidder. Whoever is outbid takes the money back.
contract Auction {
  endpoint Asset using ERC20
  // A bid in the last ten minutes leaves the others ten minutes to answer.
  const ANSWER = 600

  entity Bidder(who: address) { refund: UInt }
  state asset: Asset
  state seller, leader: address
  state lot, reserve, best: UInt
  // The ether that belongs to those who were outbid, and all ether that belongs to somebody.
  state refunds, held: UInt
  // The tokens that the contract holds.
  state stock: UInt
  state end: uint256
  state open: bool
  invariant sum(Bidder.refund) == refunds
  invariant refunds + best == held
  invariant held <= 2^128
  invariant stock == (if open then lot else 0)

  event Bid(address, UInt)
  event Sold(address, UInt)

  constructor(token: Asset, amount: UInt, lowest: UInt) {
    require amount > 0 && lowest > 0
    asset = token
    seller = caller
    lot = amount
    reserve = lowest
  }

  external start(length: UInt) {
    require caller == seller && !open && end == 0 else "already started"
    receive lot of asset
    open = true
    stock += lot
    end = now + length
  }

  external payable bid() {
    require open && now < end else "closed"
    require paid >= reserve else "below the reserve"
    require 100 * paid >= 105 * best else "5 % more than the best bid"
    require held + paid <= 2^128
    held += paid
    Bidder(leader).refund += best
    refunds += best
    best = paid
    leader = caller
    if now + ANSWER > end { end = now + ANSWER }
    emit Bid(caller, paid)
  }

  external takeBack() {
    let me = Bidder(caller)
    require me.refund > 0 else "nothing to take"
    let amount = me.refund
    me.refund = 0
    refunds -= amount
    held -= amount
    send(caller, amount)
  }

  // The seller takes the price like everybody else. So a seller who refuses ether cannot hold back the lot.
  external settle() {
    require open && now >= end else "not over"
    open = false
    stock -= lot
    let price = best
    best = 0
    Bidder(seller).refund += price
    refunds += price
    pay lot of asset to (if price == 0 then seller else leader)
    emit Sold(leader, price)
  }

  abi { view leader, best, end, refundOf = Bidder.refund }
}
```

- **Whoever is outbid takes the money back.** If `bid` returned it at once, a bidder that refuses ether could never be outbid, because the method would always fail.
- **The seller takes the price in the same way.** With `send(seller, best)` in `settle` a seller could hold back the lot from the winner. You can see such a thing in the report: under `settle` it would say `seller does not accept the ether`, and this is not a reason for which a settlement should fail.
- **`held` counts all ether that belongs to somebody,** the best bid and the refunds. If `takeBack` did not set the refund to zero, the sum of the refunds would no longer fit.
- **`stock` does the same for the tokens.** Without this field, and without `open = false`, `settle` could hand over the lot again and again.
- **A late bid gives the others time.** Without this line everybody waits for the last second.

## A falling price

```hence from=examples/patterns/FallingPrice.hence
import "../core/tokens/ERC20.hence"

// Sells tokens at a price that falls from a high to a low one. Everybody can buy a part.
contract FallingPrice {
  endpoint Asset using ERC20
  state asset: Asset
  state seller: address
  // Wei for a whole token of 10^18 units.
  state high, low: UInt
  state begin, length: UInt
  state lot, sold, left: UInt
  invariant low <= high && high <= 2^96
  invariant sold + left == lot && lot <= 2^96
  invariant 0 < length

  event Bought(address, UInt, UInt)

  constructor(token: Asset, highest: UInt, lowest: UInt, duration: UInt) {
    require lowest <= highest && highest <= 2^96 && duration > 0
    asset = token
    seller = caller
    high = highest
    low = lowest
    length = duration
  }

  external start(amount: UInt) {
    require caller == seller && left == 0 && amount <= 2^96 else "not now"
    receive amount of asset
    lot = amount
    sold = 0
    left = amount
    begin = now
  }

  function price() = if now >= begin + length then low else high - (high - low) * (now - begin) / length

  external view currentPrice() = price()

  external payable buy(amount: UInt) {
    require amount > 0 && amount <= left else "not so many"
    let cost = min ? { cost * 10^18 >= amount * price() }
    require cost <= paid else "the price is higher"
    left -= amount
    sold += amount
    pay amount of asset
    send(seller, cost)
    if paid > cost { send(caller, paid - cost) }
    emit Bought(caller, amount, cost)
  }

  abi { view left, sold, begin }
}
```

- **`price()` is one formula,** and both the view and the sale use it. What a buyer sees is what the method takes, except that time goes on in between.
- **`cost` is rounded up.** Whoever buys a very small amount pays at least one wei, and nobody gets tokens as a gift.
- **`sold + left == lot`** ties the rest to what was sold. If `buy` forgot to lower `left`, it could sell more than there is, and with `left` alone no rule would notice.
- **What was paid too much comes back.** The buyer sends some more than the price of the moment, because it is known only when the block is made. It can only be lower by then.

`send(seller, cost)` pays the seller directly. If the seller refuses, nobody can buy, and that harms only the seller.

## A list of offers

```hence from=examples/patterns/OrderBook.hence
import "../core/tokens/ERC20.hence"

// People offer tokens for ether at a price of their own. Everybody can take an offer, whole or in part.
contract OrderBook {
  endpoint Asset using ERC20
  const ONE = 10^18

  entity Offer(id: UInt) {
    seller: address
    left: uint256
    // Wei for a whole token of 10^18 units.
    price: UInt
  }
  state asset: Asset
  state count: uint256
  // The tokens of all offers.
  state held: UInt
  invariant sum(Offer.left) == held
  // Nobody has written into the offers that do not exist yet.
  invariant each o: Offer, count > o || o.left == 0
  invariant each o: Offer, o.price <= 2^96

  event Made(UInt, address, UInt, UInt)
  event Taken(UInt, address, UInt, UInt)

  constructor(token: Asset) { asset = token }

  external make(amount: UInt, price: UInt) {
    require amount > 0 && price > 0 && price <= 2^96
    let offer = Offer(count)
    receive amount of asset
    offer.seller = caller
    offer.left = amount
    offer.price = price
    held += amount
    let id = count
    count += 1
    emit Made(id, caller, amount, price)
    return id
  }

  external payable take(offer: Offer, amount: UInt) {
    require amount > 0 && amount <= offer.left else "not so many"
    let cost = min ? { cost * ONE >= amount * offer.price }
    require paid == cost else "wrong payment"
    offer.left -= amount
    held -= amount
    pay amount of asset
    send(offer.seller, cost)
    emit Taken(offer, caller, amount, cost)
  }

  external cancel(offer: Offer) {
    require caller == offer.seller else "not your offer"
    let left = offer.left
    offer.left = 0
    held -= left
    pay left of asset
  }

  abi {
    event Made(indexed uint256, indexed address, uint256, uint256)
    event Taken(indexed uint256, indexed address, uint256, uint256)
    view sellerOf = Offer.seller, leftOf = Offer.left, priceOf = Offer.price
  }
}
```

- **Everybody makes offers at a price of their own.** There is no loop that looks for the best one. Programs outside find it in the events, and the caller names it.
- **The rules say that the contract has the tokens for all offers,** `sum(Offer.left) == held`. A `cancel` that leaves `offer.left` as it was would let the seller take the tokens twice. Hence refuses it with an example: an offer of one unit, a `held` that falls from 1 to 0, and `offer.left` still 1.
- **The third rule says that offers with a number from `count` on are empty.** It is needed because `make` writes `offer.left = amount`. If something could stand there already, it would vanish from the sum.

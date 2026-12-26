# A pool

Part of the [patterns](../patterns.md).

```hence from=examples/patterns/Pair.hence
import "../core/tokens/ERC20.hence"

// Two tokens at a price that follows from the amounts in the pool. A trade never lowers the product of the reserves.
contract Pair {
  enum Side { left, right }
  endpoint Asset using ERC20
  const MAX = 2^112

  entity Provider(who: address) { shares: UInt }
  state token: Asset[Side]
  state reserve: UInt[Side]
  state supply: UInt
  invariant sum(Provider.shares) = supply
  invariant supply <= MAX
  invariant each k in Side { reserve[k] <= MAX }
  invariant supply > 0 || reserve[left] == 0 && reserve[right] == 0
  // What one share stands for never falls.
  invariant nondecreasing(reserve[left] * reserve[right] / (supply * supply))

  event Traded(indexed address, Side, UInt, UInt)

  constructor(tokens: Asset[Side]) {
    require tokens[left] != tokens[right]
    token = tokens
  }

  // The first deposit sets the price.
  external start(a: UInt, b: UInt) {
    require supply == 0 && a > 0 && b > 0 && a <= MAX && b <= MAX
    let shares = max ? { shares^2 <= a * b }
    receive a of token[left]
    receive b of token[right]
    reserve[left] = a
    reserve[right] = b
    Provider(caller).shares += shares
    supply = shares
  }

  external add(shares: UInt, most: UInt[Side]) {
    require supply > 0 && shares > 0 && supply + shares <= MAX
    each k in Side {
      let amount = min ? { amount * supply >= shares * reserve[k] }
      require amount <= most[k] else "the price has moved"
      require reserve[k] + amount <= MAX else "full"
      receive amount of token[k]
      reserve[k] += amount
    }
    Provider(caller).shares += shares
    supply += shares
  }

  external remove(shares: UInt, least: UInt[Side]) {
    require 0 < shares && shares < supply
    each k in Side {
      let amount = max ? { amount * supply <= shares * reserve[k] }
      require amount >= least[k] else "the price has moved"
      reserve[k] -= amount
      pay amount of token[k]
    }
    Provider(caller).shares -= shares
    supply -= shares
  }

  // 0.3 % of the input stay in the pool.
  external trade(give: Side, take: Side, amount: UInt, least: UInt, deadline: UInt) {
    require now <= deadline else "too late"
    require give != take && reserve[give] + amount <= MAX
    let out = max ? { (1000 * reserve[give] + 997 * amount) * (reserve[take] - out) >= 1000 * reserve[give] * reserve[take] }
    require out >= least && out < reserve[take] else "the price has moved"
    receive amount of token[give]
    reserve[give] += amount
    reserve[take] -= out
    pay out of token[take]
    emit Traded(caller, give, amount, out)
    return out
  }

  abi { view token, reserve, totalSupply = supply, sharesOf = Provider.shares }
}
```

- **The price follows from the amounts.** `trade` takes the greatest `out` that leaves the product of the two reserves at least as large as before, where only 99.7 % of the input count. You see the rule itself in the line and not a formula that somebody has derived from it.
- **The promise to those who provide the tokens** is the last invariant. The product of the reserves, divided by the square of the shares, never falls. So no trade, no deposit and no withdrawal of others takes something from a share.
- **`least`, `most` and `deadline` protect the caller.** Others can trade first and move the price. The caller says which result is still acceptable, and until when. No proof can do this for you: a bad price is a correct result.
- **The last share cannot be taken out.** `shares < supply` keeps the pool from being empty, because an empty pool has no price.

**What happens with a wrong fee.** With 1003 instead of 997 the trader would get a gift. Hence refuses the contract and shows a trade: with reserves of 669 and 1, one unit comes into the second reserve, and 335 leave the first one. The product falls from 669 to 334 · 2 = 668.

**What the rule does not notice.** If `trade` forgot `reserve[take] -= out`, the pool would believe that it has more than it has. The product only grows, so the contract would still verify. Read the two lines that change the reserves together with `receive` and `pay`.

What the certificate does not say: that the pool is a good business. If the price outside moves, the providers lose against holding the tokens. This is how such pools work, and no invariant forbids it.

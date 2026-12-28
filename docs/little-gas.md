# Specifications that cost little gas

A specification says what a contract does, and the compiler chooses the code. So most of what you know about cheap Solidity is not your task here. **What stays your decision is which values exist, how far they can grow, and what a caller learns from a refusal.** This page shows what these decisions cost.

The numbers below an example are from its report by `hence build`: proved bounds for one call, without the price of the transaction itself. Those about Lender, 3pool and the Uniswap market were measured on a test chain. The bound of the constructor contains the price of the code, 200 gas for each byte. Build two versions and compare their reports, and you know the price of a line.

## Use the limits of the protocol

Two valid ABI amounts can have a product wider than a word. Hence can use several words to compute it. Some protocols already have a cap on deposits or on the number of shares. Stating such a cap can make the calculation cheaper. This vault accepts deposits within two limits.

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
constructor  at most 23,055 gas
…
deposit(uint256)  at most 44,464 gas
```

Removing the invariant and both `require` checks lets the vault accept larger amounts. The constructor gas bound rises by a factor of 6.8.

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
constructor  at most 157,782 gas
…
deposit(uint256)  at most 72,969 gas
```

**A limit changes what callers can do.** It can even prevent repayment of a debt. Use a cap only if the protocol requires one. A `require` determines when the method refuses a deposit. The invariant makes the resulting bound available to every method.

**Limits can let fields share a slot.** The compiler uses the field type and the invariants to decide [which fields fit together](reference/state.md#where-the-values-are-stored). Some values, such as a [timestamp](gas.md#3pool-regression-check), can share a word on the common path and use a second word for large values.

**The endpoint matters.** A value strictly below 2^128 fits in 128 bits. A value equal to 2^128 needs 129 bits. A build report can point out that a single endpoint keeps two fields in separate slots. The compiler preserves the endpoint in the specification.

**A quote can use the entire input range.** The [Uniswap market](../examples/core/uniswap/Exchange.hence) keeps that promise even when a product needs more than one word. To see the cost, compare two quoting rules. The first explicitly rejects large intermediate results.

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

Without the second `require` the same formula gives an answer for all positive triples of ABI words.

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
constructor  at most 148,976 gas
…
receives(uint256,uint256,uint256)  at most 5,893 gas
```

For example, take `x = y = sold = 2^128`. The first rule rejects the trade because the numerator exceeds one word. The second returns `floor(997 * 2^128 / 1997)`, which fits in one word. Adding a restriction on the numerator would change the quote's specification.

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
fill(uint256)  at most 46,771 gas
…
enter(uint256)  at most 46,452 gas
…
rate()  at most 2,205 gas
```

Our [Lender](../examples/core/Lender.hence) takes a toll, a thousandth of the loan. It is a [`function`](reference/expressions.md#formulas) of the loan and no field. With a field, each loan cost 17,862 gas more and got the same answers.

**An event needs no old value.** `emit Moved(level, next)` costs 267 gas more in each call than `emit Moved(next)`, and the event before has already told what `level` was.

**You need not avoid sums and multiples.** If an invariant gives a field as a sum, a difference or a multiple of others, as in `sold + open == 500` or `fee == sold * 3`, the compiler can leave it out of the storage. We built a sale with all three fields and one with `sold` alone, and got the same bytes. Write the one that is easier to read.

**Keep a total that guards money, and declare it as `UInt`.** `sum(Saver.balance) == held` is the rule that [finds a forgotten debit](specifications.md#keep-books). If nothing but this rule reads `held`, a `UInt` costs nothing, because it gets no slot of the storage. As `uint256` it costs about 5,000 gas in every call that writes it, and about 22,100 when it was 0 before: the call has to fail when the total overflows, and only the stored value shows that. [State](reference/state.md#fields) says when a `UInt` total gets a slot too.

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
constructor  at most 34,752 gas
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
constructor  at most 50,964 gas
```

In a small contract with four reasons, each text of 16 characters added about 6,300 gas to the constructor, each one of 32 about 9,100, each one of 64 about 16,200, and each named error about 2,900. So keep a text short, if you want one.

A call that succeeds costs almost the same with both. An error can also carry a value, as `Full` does here. A text is easier to read in a wallet that doesn't know your contract.

## Ask the same question in the same words

If two methods contain the same formula, the compiler can put it into the code once. In a small pool we wrote a price twice, and then once as a [`transition`](reference/methods.md#transitions): the bytes were the same.

It does not see that two different formulas always have the same answer. If a deposit and a withdrawal need the same number, describe it with the same condition in both, best in one `transition` with a name. In [3pool](../examples/core/ThreePool.hence) the transition `released` takes the place of three similar conditions. That made the deployment cheaper by 821,611 of 3,577,886 gas, and no successful call of our test dearer.

**Let the transition return the finished number,** such as the payout, and not a step on the way that each caller has to continue. In a trial with 3pool the second form saved almost as much for the deployment, but the 30 calls of our test cost 40,009 gas more than with three separate conditions.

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

**Use facts the protocol already requires.** For example, if a pool accepts a trade only with positive reserves, stating that condition can simplify later calculations. If zero reserves are valid, the generated code must handle them.

## Choose the clearest text

These choices cost nothing or next to nothing, so make them for the reader:

* **A `transition` or its lines written out.** In Escrow, CurveLP and the Uniswap market both forms gave the same bytes.
* **The order of the changes, and of conditions without a reason.** We turned it round in five contracts. Two kept the same bytes and one the same size. The largest difference was in [CurveLP](../examples/core/CurveLP.hence): with the two changes of `burnFrom` in the other order, its code is 35 bytes shorter, and the bound for a call is 46 gas higher.
* **A rounding in the middle of a formula.** One division less saved 11 gas in a call, as long as all products fit into one word. So round where the protocol means it.

## What the compiler does for you

| You may know this from Solidity | In Hence |
| --- | --- |
| Order the fields so that small ones share a slot | The order has no meaning. The compiler decides [which fields share a slot](reference/state.md#where-the-values-are-stored), as far as their types and [limits](#use-the-limits-of-the-protocol) leave room for it |
| `constant` | A [`const`](reference/expressions.md#constants) stands in the code |
| `immutable` | A field that [only the constructor sets](reference/state.md#constructor) stands in the code, without a keyword |
| `unchecked` | A check is left out where a proof shows that it can never fail |

### When the price is a root

Suppose a pool asks for `let y = max ? { y^3 + a * y <= n }`. For nonnegative `a` the left side increases with `y`. Two checks settle the price. The chosen `y` must pass, and `y + 1` must fail. A cheap estimate can be wrong by any amount. If the checks fail or the values are too wide for them, the generated code runs an exact search.

There is also a choice at build time. If Lean leaves a loop entry open, a whole-contract build can try a version that goes straight to the exact search. Hence checks the new creation and runtime bytes again. A timeout or a counterexample never triggers this retry. Both versions must return the same maximum. No tolerance is added to your specification.

## Measure it

```sh unrun
hence build Contract.hence first
hence build Changed.hence second
```

Compare the bounds of the methods that people call often. A bound is the dearest call that is possible, so a usual call can cost less. With `--runs N` you tell the compiler how many calls you expect for each deployment: a small number gives short code, and a large one cheap calls.

[Gas](gas.md) compares Hence with other compilers.

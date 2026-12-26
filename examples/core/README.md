# Example contracts

| File | Contents | State |
|---|---|---|
| [Limits](../auto/Limits.hence), [Token](../fixed/Token.hence) | A table of allowances, and a token with them | Verified |
| [ShareLedger](../auto/ShareLedger.hence) with its [properties](properties/ShareLedger.hence) | A ledger of shares, and rules that hold over any history | Verified |
| [ExactOut](ExactOut.hence) | A price that is rounded up, from the [page about Balancer](../../docs/amm.md) | Verified |
| [Pot](Pot.hence) | Two assets shared by their geometric mean. The mathematics can go to a library | Verified |
| [Vault](Vault.hence) | Shares of a token, as in the [patterns](../../docs/patterns/vaults.md) | Verified |
| [Exchange](Exchange.hence) | One trade of a pool with three assets | Verified |
| [external/](external) | One ticket shop three times: it asks any contract for the price, one with a stated assumption, or the verified `PriceFeed.hence` | Verified |
| [upgrade/](upgrade) | A savings programme and its second version with other fields | Verified |
| [Lender](Lender.hence) | A flash loan of ether. While it is open, only `repay` and `owed` answer | Verified |
| [uniswap/](uniswap) | The market of Uniswap V1 and the factory, which imports it | Verified |
| [CurveLP](CurveLP.hence), [ThreePool](ThreePool.hence) | The share token of 3pool, and the whole pool with our own [Token](../fixed/Token.hence) as its three coins | Verified |
| [tokens/](tokens) | The interface of ERC-20, its events and errors, and a token with a fixed supply, to be extended | Parts of other files |

"Verified" means that `hence build` gives a package. The [milestones](../../BETA.md#milestones) say what a certificate has to state, and which contracts have passed together with their faulty variants. The folder [auto](../auto) has more small contracts.

## Other contracts that they call

A theorem can depend on the contracts at the other end of a call.

| Contract | What it calls | What the theorem requires of it |
|---|---|---|
| `Exchange`, which is one trade of 3pool, and `ThreePool` | Tokens, as `certified Token` | Each token was created with the package of [Token](../fixed/Token.hence). DAI, USDC and USDT were not, so the theorem says nothing about a pool that holds them |
| `ThreePool` | Its share token, as `certified CurveLP` | It was created with the package of `CurveLP` |
| `external/BoundShop` | `certified PriceFeed` | It was created with the package of `PriceFeed` |
| `external/TrustingShop` | Any contract with a price | The price is never zero |
| The market in `uniswap/`, `Vault`, `Lender`, `CurveLP`, `external/OpenShop` | Any contract | Nothing. It can answer anything, fail, and call back |

The theorem says what happens then, and not that every token is usable. The interface [ERC20](tokens/ERC20.hence) expects an answer from `transfer`. If a token returns nothing, such as USDT, every payment with it reverts, also in the market of Uniswap. Such a token needs `bool?` in the `abi` section, as in the chapter on the [ABI](../../docs/reference/abi.md).

`certified` is a choice. Without it the theorem has no condition on the other contract, and says which calls are made and what follows from each answer. `Exchange` verifies in this form too, also with `bool?`. For `ThreePool` this is planned after the beta, without a date.

The certificate cannot see how another contract was created. Its report lists this condition under `deployment`, and an assumption like that of `TrustingShop` under `premises`.

## Commands

```sh unrun
hence explain examples/core/Exchange.hence  # every reason to revert
python3 tests/core/spec/compare_stable.py   # exact curve against the old integer arithmetic
python3 tests/core/spec/test_pools.py       # random scenarios of the pool, its token and Uniswap
python3 tests/core/spec/test_replay.py      # the runs of these scenarios against the Lean semantics
python3 untrusted/core_cases.py             # recorded calls for every expected revert and every changed source
```

`hence explain` lists every reason a call can fail. It leaves out reasons that a state with valid
invariants excludes, if every number of the state fits into one word: a certified contract has only
such states. The list is proved complete in `Hence/Core/Spec/Remaining.lean`. It is not minimal, so a
condition in it may still be impossible.

The tests use a Python interpreter of the exported specification and a hand port of the old
arithmetic. The port is not derived from deployed bytecode. The interpreter is not derived from the
Lean semantics, but `test_replay.py` checks its runs against them: a checker with a proof
(`replays_sound` in `Hence/Core/Spec/Replay.lean`) receives the state, the calls, the chosen numbers
and the result of every run. It tests that a chosen number is the least, greatest or only one among
all natural numbers.

## Where the pool differs from the 2020 contract

The deployed contract stops an integer iteration when two steps differ by at most one. The
specification defines the same quantities as exact solutions of the equation, so on some inputs the
results differ. This is a decision: equivalence with the deployed contract is not a goal of the beta.

| Quantity | 2020 contract | Specification |
|---|---|---|
| Level `D` in a trade | Result of the iteration, may be above or below the exact level | The least integer not below the exact level |
| Balance `y` that stays | Result of the iteration, then one unit is subtracted from the payout | The least integer that keeps the level at `D` or above, nothing subtracted |
| Shares for a deposit | Both levels from the iteration | Level before rounded up, level after rounded down |
| Shares burned by an unbalanced withdrawal | Rounded down, plus one | Rounded up |
| Withdrawal in one asset | Payout minus one unit | Balance that stays is rounded up |

Every rounding favours the pool: in the exact equation a trade cannot lower the level before fees.
The old arithmetic does not have this property. In a run of 18,034 random trades it certainly lowered
the level in 189.

Payouts in the smallest units of the asset, from `compare_stable.py 20000` with seeds 1 and 2
(36,054 trades). The ratio is the largest balance divided by the smallest one after the trade:

| Ratio | Specification pays more by at most | Old contract pays more by at most |
|---|---:|---:|
| below 100 | 4 | 5 |
| below 10,000 | 105 | 9 |
| below 1,000,000 | 69,364 | 17 |
| above | 8,109,096,967 | 81 |

These are the largest differences seen, not proved bounds. The large ones come from pools where one
balance is almost gone. There the old rounding of `D` is wrong by up to millions of units.

Other differences:

* A trade whose input is too small to pay for one unit of the other asset pays zero. This includes a
  zero input and some positive ones. Paying nothing never lowers the level, and `minimum` protects the
  trader. The old contract paid zero in about half of these cases and failed in the others. An
  unbalanced withdrawal of nothing burns at most a few units of shares instead of failing.
* A deposit has to raise the level by at least one whole unit after rounding, otherwise it fails with
  "The deposit is too small". The old contract accepted some of these deposits and gave no share or a few of
  the smallest units for them. In our samples this concerned at most 14 units of 10^-18 dollars while the
  largest balance was up to 100 times the smallest one, and 743,608 units at a ratio of 10^12. These are the
  largest numbers seen, not proved bounds. A deposit just above can still give no share in both pools, and
  `minimum` protects against that.
* An unbalanced withdrawal cannot burn the last share. In the old contract it could: the last share
  then paid for a few units, all other reserves belonged to nobody and the next depositor got them.
  The last holder uses `remove_liquidity`, which pays out everything.
* The pool holds at most 10^12 dollars of each asset, uncollected admin fees included. This limit is
  part of the protocol, and `hence explain` lists it with its line. The old contract had no explicit limit
  and failed when an intermediate product overflowed. The admin fees therefore need no limit of their
  own, and `donate_admin_fees` cannot fail. When the pool is full, uncollected fees take up room until
  the admin withdraws or donates them. A quote for a deposit above the limit fails like the deposit.
* Trades and unbalanced withdrawals need a positive balance of every asset. `remove_liquidity` does
  not depend on the limit, the fees, the curve or the stop switch. It fails only for a missing share
  balance, an unmet minimum or a failed transfer of one of the tokens. `test_pools.py` checks this on
  full pools, on pools where one unit of an asset is left and with holders of a single unit of shares.
* Uncollected fees never close the pool for a trade that fits. A trade lowers the holdings of the asset it
  pays out by exactly the payout, because the admin share only moves from the reserve to `accrued`. So
  whatever a trade paid out fits in again. `test_pools.py` trades back in full pools with the largest fees.
* Admin fees are recorded in `accrued`. The old contract used the difference between its token balance
  and its reserves, so tokens sent to it by mistake became admin fees.
* The received amount equals the requested amount. The old contract measured it for the third asset,
  in case that token takes a fee. A certified token has no such fee. With a token that keeps a part, the
  books would exceed the balance, and the last holder could not withdraw everything.
* A coin whose `transfer` and `transferFrom` return nothing, such as USDT, cannot be used: every payment with it
  reverts, already that of the first deposit. The old contract accepts an empty answer.
* No method can be entered during an outgoing call, views included.
* The constructor checks the amplification and the fees, and that the three coins and the shares are four different tokens.
  With one token in two places the pool counts one balance twice, and a trade between the two paid 2 units for 1. The old
  contract doesn't check this.

## What limits the numbers

State is written as `UInt`, a number without an upper limit. A protocol needs a reason why each number
stays small enough to be stored:

| Number | Why it stays below 2^256 |
|---|---|
| Reserves and admin fees of the pool | The limit of 10^12 dollars for everything the pool holds |
| Rates, amplification | Conditions of the protocol |
| Times | Set by an argument, or at most 60 days after the current time |
| Shares of `CurveLP` and Uniswap | Stated rule: ERC-20 reports a supply below 2^256. Nothing else limits them. The issuer of `CurveLP` can mint any number. In a Uniswap market with a token that lies about its balances, 226 rounds with 1 wei each bring the shares to 2^255 |
| Number of markets in the factory | There are fewer than 2^160 tokens, and each has one market. |

## External signatures

Methods and events use the types of the protocol. The `abi` section at the end of a contract gives the
external signature where it differs from what the types give, and the values that everybody can read. Without it numbers and members of a finite
set travel as `uint256`, and the first three addresses of an event are indexed.

## Where Uniswap differs from the 2018 contract

* The price for an exact output is the least input that satisfies the equation. The old contract
  rounds down and adds one, so it asks for one unit more when the division is exact. The same holds for
  the tokens taken by `addLiquidity`. In the random scenarios all prices were equal.
* Large products do not make a method fail. The old contract failed on overflow.
* The factory creates an exchange with a constructor. The old one deployed a proxy and called `setup`.

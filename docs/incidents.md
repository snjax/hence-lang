# Four DeFi failures in Hence

What would a contract have to guarantee to rule out each failure? These four small contracts isolate one rule apiece. The numbers are illustrative. Each example comes with a faulty implementation that you can [run against the same specification](#run-the-checks).

## Euler

**Can a borrower donate collateral that backs a loan?** Euler's `donateToReserves` could reduce a borrower's collateral without checking the health of the resulting position. [Omniscia's March 2023 analysis](https://medium.com/@omniscia.io/euler-finance-incident-post-mortem-1ce077c28454) describes the missing check.

Suppose 100 units of collateral secure 80 of debt. A donation of 21 conserves every unit. The borrower has 79 and the reserves have 21. **The books balance, yet the loan is underwater.**

```hence
invariant collateral + reserves == 100
invariant collateral == debt + headroom

external donate(amount: UInt) {
  headroom -= amount
  collateral = ?
  reserves = ?
}
```

The second equation does the extra work. In [Solvency.hence](../examples/auto/incidents/Solvency.hence), `headroom` is a `UInt`. No value can satisfy `79 == 80 + headroom`. Donating 21 reverts. Donating 20 succeeds and leaves exactly 80 backing the loan. The compiler derives the reserve balance without a separate storage slot.

This example uses one position and a fixed valuation. A lending market also needs risk weights, prices and separate rules for liquidation.

## Hundred Finance

**How many shares must a withdrawal burn?** [Hundred Finance's April 2023 postmortem](https://medium.com/hundred-finance/15-04-23-hundred-finance-hack-post-mortem-d895b618cf33) explains why rounding down in `redeemUnderlying` became costly when a donation drove up the value of each remaining share unit.

Take a market with 1,000 units of assets and just two share units. Withdrawing 999 costs exactly **1.998 shares**. Rounding down burns one share worth 500. The user receives 499 more than that share covers.

```hence
external quote(amount: UInt, assets: UInt, shares: UInt)
  where assets > 0 && shares > 0 && amount <= assets
{
  invariant burned * assets >= amount * shares
  burned = min ?
}
```

The inequality rules out burning one share for 999. The minimum rules out burning two for 500. [ShareBurn.hence](../examples/auto/incidents/ShareBurn.hence) gives both results without choosing a division algorithm. A zero asset balance reverts. The product can require 512 bits. Because `amount <= assets`, the rounded burn cannot exceed `shares`, so the compiler can store it in one word.

### Verify the quote

After [installing Hence](index.md#install-hence), choose a fresh output path. The demo includes its own copy of the contract.

```sh
hence demo incidents --case ShareBurn --out .work/burn-demo
```

The [test](../scripts/test_incidents.py) checks creation and runtime bytecode against the method above. It then builds a second implementation using `burned * assets <= amount * shares` and `burned = max ?`. It tries to certify that bytecode against the original minimum. Look for `Verified ShareBurn` followed by `ShareBurn with fault` and `rejected by Lean`.

From a source checkout, use `python3 scripts/test_incidents.py --case ShareBurn --gas` to run both versions on [Anvil](../bench/README.md). For the inputs `(999, 1000, 2)`, the two implementations store 2 and 1 respectively. At `(500, 1000, 2)` both store 1. Both implementations keep the full product, so the comparison isolates rounding even on large inputs. The simplified Solidity excerpt on the landing page assumes the product fits. Checked Solidity multiplication would revert on overflow.

The proof covers the quote for the supplied totals in the [Auto EVM profile](verification.md). A vault must read authoritative totals and burn the quoted shares as part of the same withdrawal.

## Beanstalk

**Should borrowing during a vote change its outcome?** In [April 2022](https://bean.money/blog/beanstalk-governance-exploit), a flash loan gave an attacker enough voting power to take control of Beanstalk governance. Consider a rule that fixes each voter's weight at a checkpoint before voting opens.

```hence
invariant votes <= snapshot

external deposit(amount: UInt) where amount <= (2^256 - 1) - live {
  live += amount
}

external withdraw(amount: UInt) { live -= amount }
external vote() { votes = snapshot }
```

A voter starts with 12 units, deposits 88, votes and withdraws 88. Both implementations end with **12 units in the account**. The one that reads the live balance leaves **100 votes** on the books. [Ballot.hence](../examples/auto/incidents/Ballot.hence) records 12. Voting again cannot add a second copy of that weight.

This models one voter and one proposal with a fixed checkpoint. A DAO must establish the checkpoint before the temporary balance arrives and prevent double counting across transfers and delegation.

## Opyn

**Can two valid payments exceed the money received?** In [Opyn's August 2020 incident](https://medium.com/opyn/opyn-eth-put-exploit-post-mortem-1a009e3347a8), internal calls processing separate vaults could each see the entire `msg.value` of one transaction.

```hence
invariant unspent + first + second == 10

external exercise(a: UInt, b: UInt) {
  unspent -= a
  unspent -= b
  first += a
  second += b
}
```

Both 6 and 6 fit a budget of 10 when checked separately. Crediting both would require `unspent == -2`. [Exercise.hence](../examples/auto/incidents/Exercise.hence) combines the debits against one budget. The call reverts with all 10 still available. A split of 5 and 5 succeeds.

The model starts with a funded balance. Proving an ETH settlement also requires tying that balance to the actual payment and checking the transfers to the vaults.

## Run the checks

To check all four examples with the installed CLI, choose a fresh output directory and run

```sh
hence demo incidents --out .work/incidents-demo
```

The [test](../scripts/test_incidents.py) builds each contract, checks its creation and runtime bytecode in Lean, then compiles a faulty implementation and checks it against the original source. Expect four verified packages and four lines ending in `rejected by Lean`.

From a source checkout, use `python3 scripts/test_incidents.py --gas` to execute both versions on [Anvil](../bench/README.md). The test checks return values, storage and reverts. These runs show concrete counterexamples. The [certificates](verification.md) cover the four model contracts within the Auto EVM profile. They make no claim about the full historical deployments.

# Four DeFi failures in Hence

What would a contract have to guarantee to rule out each failure? These four small contracts isolate one rule apiece. The numbers are illustrative. [Verify them yourself](#run-the-checks) at the end.

## Euler

**Can a borrower donate collateral that backs a loan?** Euler's `donateToReserves` could reduce a borrower's collateral without checking the health of the resulting position. [Omniscia's March 2023 analysis](https://medium.com/@omniscia.io/euler-finance-incident-post-mortem-1ce077c28454) describes the missing check.

Suppose 100 units of collateral secure 80 of debt. A donation of 21 conserves every unit. The borrower has 79 and the reserves have 21. **The books balance, yet the loan is underwater.**

```hence from=examples/auto/incidents/Solvency.hence
invariant collateral + reserves == 100
invariant collateral == debt + headroom

external donate(amount: UInt) {
  headroom -= amount
  collateral = ?
  reserves = ?
}
```

The second equation does the extra work. In [Solvency.hence](../examples/auto/incidents/Solvency.hence), `headroom` is a `UInt`. No value can satisfy `79 == 80 + headroom`. Donating 21 reverts. Donating 20 succeeds and leaves exactly 80 backing the loan. The reserves follow from the first equation, so the compiler gives them no storage slot.

This example uses one position and a fixed valuation. A lending market also needs risk weights, prices and separate rules for liquidation.

## Hundred Finance

**How many shares must a withdrawal burn?** [Hundred Finance's April 2023 postmortem](https://medium.com/hundred-finance/15-04-23-hundred-finance-hack-post-mortem-d895b618cf33) explains why rounding down in `redeemUnderlying` became costly when a donation drove up the value of each remaining share unit.

Take a market with 1,000 units of assets and just two share units. Withdrawing 999 costs exactly **1.998 shares**. Rounding down burns one share worth 500. The user receives 499 more than that share covers.

```hence from=examples/auto/incidents/ShareBurn.hence
external quote(amount: UInt, assets: UInt, shares: UInt)
  where assets > 0 && shares > 0 && amount <= assets
{
  invariant burned * assets >= amount * shares
  burned = min ?
}
```

The inequality rules out burning one share for 999. The minimum rules out burning two for 500. [ShareBurn.hence](../examples/auto/incidents/ShareBurn.hence) gives both results without choosing a division algorithm. A zero asset balance reverts. The product can require 512 bits. Because `amount <= assets`, the rounded burn cannot exceed `shares`, so the compiler can store it in one word.

### Verify the quote

<!-- sh: hence examples -->
```sh
hence build examples/auto/incidents/ShareBurn.hence .work/ShareBurn
hence verify examples/auto/incidents/ShareBurn.hence .work/ShareBurn
```

The proof covers the quote for the totals that the caller supplies. A vault must read its own totals and burn the quoted shares in the same withdrawal.

## Beanstalk

**Should borrowing during a vote change its outcome?** In [April 2022](https://bean.money/blog/beanstalk-governance-exploit), a flash loan gave an attacker enough voting power to take control of Beanstalk governance. Consider a rule that fixes each voter's weight at a checkpoint before voting opens.

```hence from=examples/auto/incidents/Ballot.hence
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

```hence from=examples/auto/incidents/Exercise.hence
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

After [installing Hence](index.md#install-hence), run this next to the examples for the other three contracts:

```sh
for name in Solvency Ballot Exercise; do
  hence build examples/auto/incidents/$name.hence .work/$name
  hence verify examples/auto/incidents/$name.hence .work/$name
done
```

To see a rejection, write the mistake into the bytecode. Copy `ShareBurn.hence`, change the choice to the greatest number that is not too much, and build it:

<!-- around: contract ShareBurn {
  state burned: UInt
  external quote(amount: UInt, assets: UInt, shares: UInt)
    where assets > 0 && shares > 0 && amount <= assets
  {
HERE
  }
} -->
```hence part
invariant burned * assets <= amount * shares
burned = max ?
```

Then replace `source.hence` in the new package by the approved source and verify the package against it. `hence` answers with `Rejected  condition` and names `quote` and the line of the choice.

The certificates cover these four model contracts. They say nothing about the historical deployments.

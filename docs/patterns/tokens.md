# Tokens

Part of the [patterns](../patterns.md).

## A token with a limit

The whole contract is [Capped.hence](../../examples/patterns/Capped.hence). It takes the names, events and errors of the standard from [TokenABI.hence](../../examples/core/tokens/TokenABI.hence), so it answers like every ERC-20 token. The two rules are the interesting part:

```hence from=examples/patterns/Capped.hence
  entity Account(owner: address) { balance: UInt }
  relation allowed(Account, Account): UInt
  state supply: UInt
  state minter: address
  invariant sum(Account.balance) == supply
  invariant supply <= cap
```

`sum(Account.balance) == supply` is what holders have to know: no method, whoever calls it, can make units out of nothing. `supply <= cap` binds the minter as well.

All movements go through one `transition`:

```hence from=examples/patterns/Capped.hence
  transition move(from: Account, to: Account, amount: UInt) {
    require to != zero else ERC20InvalidReceiver(to)
    require amount <= from.balance else ERC20InsufficientBalance(from, from.balance, amount)
    from.balance -= amount
    to.balance += amount
    emit Transfer(from, to, amount)
  }
```

What if somebody sends to their own address? In many languages this is a trap, because the second line can overwrite the first one. Here `-=` and `+=` on the same record add up, so the balance stays as it is.

**A common mistake:** `burn` that lowers the balance and forgets the supply. Hence refuses it and shows a holder with one unit, exactly as in step 5 of the [tour](../tour.md#5-a-record-for-each-person).

What the rules do not say: who may create units. Only the `require` in `mint` says that.

## Tokens with a number each

[Collectible.hence](../../examples/patterns/Collectible.hence) follows ERC-721. Each token is a record of its own:

```hence from=examples/patterns/Collectible.hence
  entity Owner(who: address) { balance: UInt }
  entity Token(id: UInt) {
    owner: address
    // Who may move this one token.
    approved: address
  }
  relation operator(address, address): bool
```

A token that does not exist yet has the owner `zero`, like every record that nobody has written. `ownerOf` refuses it, as the standard demands.

The balance of a person has to be the number of the tokens with this owner:

```hence from=examples/patterns/Collectible.hence
  // The balance of a person is the number of the tokens with this owner, and all balances together are the number of tokens.
  invariant each o: Owner, sum t in Token { if t.owner == o && t.owner != zero then 1 else 0 } == o.balance
  invariant sum(Owner.balance) == count
  // The numbers from `count` on are free.
  invariant each t: Token, t < count || t.owner == zero
```

The first rule is a [sum over a part of the records](../reference/invariants.md#the-sum-over-a-part-of-the-records): for each owner it counts the tokens that name this owner. Without it `transferFrom` could lower the balance of the wrong person, and the sum of all balances would still be right. The condition `t.owner != zero` leaves out the numbers that nobody has yet. The third rule says that `mint` never hands out a token that has an owner already.

**This is not the whole standard.** `safeTransferFrom` asks the receiver whether it can handle such a token, and one of its forms carries `bytes`, which Hence does not have. `supportsInterface(bytes4)` is missing for a similar reason. Programs that insist on one of the two cannot use this contract.

## Many tokens in one contract

A contract that holds several tokens needs books for each of them. Here people can leave tokens of any kind:

```hence from=examples/patterns/ManyTokens.hence
  entity Token(at: address) { held: uint256 }
  relation owned(Token, address): uint256
  state owner: address
  invariant each t: Token, sum who in address { owned(t, who) } == t.held
```

`owned(t, who)` is what one person has of one token, and `held` is what all people together have of this token. The sum runs over the people only, and the rule holds for each token.

One total for everything, `invariant sum(owned) == held`, would be of no use: it adds up units of different tokens. The method of the owner shows why the contract has to know the total of a single one:

```hence from=examples/patterns/ManyTokens.hence
  external takeRest(asset: Asset) {
    require caller == owner else "not the owner"
    let here = call asset.balanceOf(self)
    pay here - Token(asset).held of asset
  }
```

Tokens that somebody sent here by mistake belong to nobody, and the owner may take them. If `withdraw` forgot the line `token.held -= amount`, the owner could no longer take all of the rest. If `deposit` forgot `token.held += amount`, the owner could take what belongs to others. Hence refuses both.

**What this does not say:** the rule speaks of the books and not of the balance in the token. A token that takes a fee for each transfer gives the contract less than `amount`, and then the books promise too much. Accept only tokens that you know, or book what `balanceOf` shows before and after.

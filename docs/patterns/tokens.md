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

`invariant sum(Owner.balance) == count` says that the balances of all people together are the number of tokens. It does not say that the balance of **one** person is the number of tokens with this owner. An invariant can add up a field over all records, but not over a part of them. The two lines in `transferFrom` that change `token.owner` and the balances stand side by side for this reason, and you have to read them together.

**This is not the whole standard.** `safeTransferFrom` asks the receiver whether it can handle such a token, and one of its forms carries `bytes`, which Hence does not have. `supportsInterface(bytes4)` is missing for a similar reason. Programs that insist on one of the two cannot use this contract.

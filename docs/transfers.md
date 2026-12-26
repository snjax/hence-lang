# Token transfers

Alice has 40 units and sends 7 to Bob. Her balance must fall by 7. What if Bob's address is Alice's own address? A self-transfer must still check that she owns the 7 units, and the final balance must stay at 40.

## Conserve supply

[FixedUnits.hence](../examples/auto/FixedUnits.hence) assigns the entire supply to the deployer. Each address identifies one wallet. The total supply determines the missing credit in `transfer`.

```hence from=examples/auto/FixedUnits.hence
contract FixedUnits {
  entity Wallet(owner: address) { units: UInt }
  invariant sum(Wallet.units) = 1000000000000000000000000

  event Transfer(indexed address, indexed address, UInt)
  error InsufficientBalance(UInt)
  constructor() {
    let src = Wallet(msg.sender)
    src.units = 1000000000000000000000000
  }
  external view balanceOf(u: Wallet) = u.units
  external transfer(to: Wallet, amount: UInt) {
    let src = Wallet(msg.sender)
    require amount <= src.units else InsufficientBalance(amount)
    src.units -= amount
    to.units = ?
    emit Transfer(src, to, amount)
    return true
  }
}
```

The ABI exposes `transfer(address,uint256)`. The sender comes from this call's environment. `to.units = ?` asks for the resulting balance that preserves the invariant. If the wallets coincide, only one balance can change and the total forces that balance to stay constant.

| From | To | Amount | Result with Alice at 40 and Bob at 5 |
|---|---|---:|---|
| Alice | Bob | 7 | Alice 33, Bob 12, one event |
| Alice | Alice | 7 | Alice 40, Bob 5, one event |
| Alice | Alice | 41 | `InsufficientBalance(41)`, no event |

Each row starts from the same balances. Removing the explicit guard loses the typed error. The debit still requires sufficient funds. This sample implements transfers and a balance getter.

<!-- sh: hence examples -->
```sh
src=examples/auto/FixedUnits.hence
hence build "$src" .work/Units
hence verify "$src" .work/Units
```

## Split a payment

[SplitPay](../examples/auto/SplitPay.hence) charges a fee to a second wallet. Try `amount = 7` and `fee = 2`.

```hence from=examples/auto/SplitPay.hence
contract SplitPay {
  entity Wallet(owner: address) { balance: UInt }
  invariant sum(Wallet.balance) = 1000000
  constructor() {
    let u = Wallet(msg.sender)
    u.balance = 1000000
  }
  external pay(to: Wallet, referrer: Wallet, amount: UInt, fee: UInt) {
    let u = Wallet(msg.sender)
    u.balance -= amount
    u.balance -= fee
    to.balance = ?
    referrer.balance += fee
  }
}
```

If Bob is also the referrer, he receives 9. If Alice is the referrer, she gets 2 back and spends 7 net. In either case, Alice needs 9 units before the payment. Even when all three addresses coincide, a balance of 8 fails the debit checks.

```sh
src=examples/auto/SplitPay.hence
hence build "$src" .work/SplitPay
hence verify "$src" .work/SplitPay
```

## Spend an allowance

[Token.hence](../examples/fixed/Token.hence) adds allowances. Each belongs to an owner and a spender, and any number of spenders can have one:

```hence from=examples/fixed/Token.hence
relation limit(Account, Account): UInt
```

`transferFrom` debits both the allowance of the caller and the balance of the owner. If one of them is too small, nothing changes. When the owner sends to itself, it still needs the funds, and its balance stays the same. An allowance of `2^256 - 1` never decreases.

Two entries of such a table could share a storage slot only if two hashes collide. The report of `hence build` states a [bound for the probability](trust.md#the-hash-function).

# Token transfers

Alice has 40 units and sends 7 to Bob. Her balance must fall by 7. What if Bob's address is Alice's own address? A self-transfer must still check that she owns the 7 units, and the final balance must stay at 40.

## Conserve supply

[FixedUnits.hence](../examples/auto/FixedUnits.hence) assigns the entire supply to the deployer. Each address identifies one wallet. The total supply determines the missing credit in `transfer`.

```hence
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

Each row starts from the same balances. Removing the explicit guard loses the typed error. The debit still requires sufficient funds. This sample implements transfers and a balance getter. For allowances, see [Token.lean](../examples/fixed/Token.lean).

```sh
src=examples/auto/FixedUnits.hence
bin/hence build "$src" .work/Units --engine auto
bin/hence verify "$src" .work/Units --engine auto
```

## Split a payment

[SplitPay](../examples/auto/SplitPay.hence) charges a fee to a second wallet. Try `amount = 7` and `fee = 2`.

```hence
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
bin/hence build "$src" .work/SplitPay --engine auto
bin/hence verify "$src" .work/SplitPay --engine auto
```

## Spending an allowance in Fixed

In the [Fixed profile](fixed.md), [Token.lean](../examples/fixed/Token.lean) stores balances in `UInt[address]` and allowances in `UInt[address, address]`. The constructor allocates the initial supply to the deployer with `singleBalance msg.sender initial`. All other balances and allowances start at zero. The invariant `sumsTo s.balances s.supply` equates the sum of balances with the supply.

```lean
  external transferFrom(owner : address, dst : address, n : uint256) : bool =>
    update s { balances[owner] -= n, balances[dst] += n, limits[owner, msg.sender] -= n unless max }
    emit Transfer(owner, dst, n)
```

`msg.sender` identifies the immediate caller of this frame. Each nested call has its own sender. In `transfer` the sender owns the debited account. In `transferFrom` the sender spends the owner's allowance. When `owner = dst`, the owner must still have sufficient funds and the balance stays unchanged. Finite allowances decrease. The `unless max` clause preserves an allowance of `2^256 - 1`. The `: bool` form returns `true` on success. The declaration `event Transfer(indexed address, indexed address, uint256)` specifies the topics and data for `emit`.

Check `LP.Separate` for the pairs used in the allowance table. Distinct pairs must occupy distinct slots. A separation check for the keys used in a particular history covers only those keys.

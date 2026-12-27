# Theorems

Some questions are about many calls and many people. **Can somebody who trades alone win? Can a depositor take money from the others?** You state such a question as a theorem about everything that can happen to the contract. `hence theorem` then proves it, or looks for calls that break it.

This checks the specification. No bytecode takes part, and `hence build` never asks for it. Theorems are written in [Lean](https://lean-lang.org), the language in which Hence checks its proofs. You need only a few words of it, and this page explains them.

## A pool with a mistake

A project is a folder with the contracts and a file of theorems. This one is in `examples/theorems` of the repository, so you can run everything on this page:

```text
Pool.hence   PoolRoundedUp.hence
Vault.hence  RepairedVault.hence  ERC20.hence
theorems/Protocol.lean
```

`Pool` holds `x` units of one token and `y` of another. `swap` takes some of the first and pays out the second, and `back` does the opposite. Every payout is rounded down:

```hence verified file=Pool.hence
// Trades one token for another, so that x * y never falls.
interface ERC20 {
  transfer(to: address, amount: UInt): bool
  transferFrom(from: address, to: address, amount: UInt): bool
}

contract Pool {
  endpoint Coin using ERC20
  entity Provider(owner: address) { units: UInt }

  state first, second: Coin
  state x, y, shares: uint256

  invariant sum(Provider.units) == shares
  invariant first != second
  invariant x == 0 || y > 0
  invariant y == 0 || x > 0
  invariant shares > 0 || x == 0

  constructor(a: Coin, b: Coin) {
    require a != b
    first = a
    second = b
  }

  external seed(a: UInt, b: UInt) {
    require shares == 0 && a > 0 && b > 0
    receive a of first
    receive b of second
    x += a
    y += b
    shares = a
    Provider(caller).units += a
  }

  external swap(input: UInt) {
    require x > 0
    let out = input * y / (x + input)
    receive input of first
    pay out of second
    x += input
    y -= out
    return out
  }

  external back(input: UInt) {
    require y > 0
    let out = input * x / (y + input)
    receive input of second
    pay out of first
    y += input
    x -= out
    return out
  }
}
```

`PoolRoundedUp` differs in `back`, which rounds up. The new `require` keeps the last unit in the pool, so that all invariants of the source still hold:

```diff
-    let out = input * x / (y + input)
+    let out = (input * x + y + input - 1) / (y + input)
+    require out < x
```

The file of theorems says the same about both:

```lean
import Hence.Theory
open Hence.Core Hence.Core.Spec

hence_import Pool from "../Pool.hence"
hence_import PoolRoundedUp from "../PoolRoundedUp.hence"
hence_import Vault from "../Vault.hence"
hence_import RepairedVault from "../RepairedVault.hence"

/-- Whoever trades alone cannot win one token without losing the other. -/
theorem fair : NoArbitrage Pool first second := by auto_hence

/-- The same for the pool that rounds up. -/
theorem rounded_up : NoArbitrage PoolRoundedUp first second := by auto_hence
```

The first lines are the same in every such file, with a `hence_import` for each contract. The name in it is that of a contract in the file, also if the file has several. With `hence_import PoolRoundedUp as Up from "../PoolRoundedUp.hence"` the theorems call this contract `Up`, and the report goes on calling it `PoolRoundedUp`. A theorem has three parts:

| Part | Meaning |
| --- | --- |
| `theorem fair` | A name of your choice. The report uses it |
| `NoArbitrage Pool first second` | The statement: if a group acts alone from some moment on and loses neither token, it wins neither of them. `first` and `second` are the fields of the contract that hold the two tokens |
| `:= by auto_hence` | Hence shall look for the proof |

Run `hence theorem` in the folder.

> **Do this only with a project that you trust.** Lean runs code from the files of theorems while it compiles them, with your rights on this computer. This is different from `hence build` and `hence verify`. Read the project of somebody else first, or use a machine with nothing to lose.

`fair` is **proved**, for every number of calls and all amounts. `rounded_up` is **false**, and the report shows why (shortened here, as below):

```text
rounded_up: false, theorems/Protocol.lean, line 12
  | The same for the pool that rounds up.
    NoArbitrage PoolRoundedUp first second
  speaks about PoolRoundedUp, PoolRoundedUp.hence
  line 13: not proved. Tried: a pool with the reserves x and y, whose product never falls
    back: could not show that x * y never falls
  This history breaks it:
    for G = Alice
    Bob creates PoolRoundedUp(a = first, b = second)  (line 20)
    1. Alice calls seed(a = 1, b = 4)  (line 26)
    2. Alice calls swap(input = 1) and gets 2  (line 36)
    3. Alice calls back(input = 1) and gets 1  (line 46)
    broken: Alice has gained 1 of second in calls 2 to 3. The statement allows no gain
```

In call 2 Alice pays 1 of `first` and gets 2 of `second`. In call 3 Alice pays 1 of `second` and gets the 1 of `first` back. So Alice keeps 1 of `second`, which the pool loses. Anybody else could do the same. One unit is little. But the report names the methods, and in a token with few decimals one unit is worth more. Your own run may show another history with the same mistake.

**What `auto_hence` can prove today:** `NoArbitrage` for pools, `NoInflation` for vaults with virtual shares, and ordinary statements that every single call keeps, such as [these](#ordinary-statements). If it finds no proof, it names the method where it stopped. Then a missing invariant in the source can help, or a proof of your own. You can also put `sorry` in its place. The search for calls that break the statement works for all of them.

## A vault that does what it says

`Vault` takes a token and gives shares for it. It holds at most 10^30 of each:

```text
endpoint Asset using ERC20
const limit = 10^30

entity Holder(owner: address) { shares: UInt }
state asset: Asset
state assets, supply: UInt
```

`redeem` pays out a part of `assets` for shares. **`gain` takes tokens and gives no shares for them**, so it raises the value of all shares. Anybody can call it. `deposit` gives shares by this rule:

```text
let minted = max ? { minted * (assets + 1) <= amount * (supply + 1) }
```

It can be built and verified, and its shares never lose value. Is it safe to deposit?

```lean
/-- If all others only deposit, nobody takes out more than they have paid. -/
theorem no_inflation : NoInflation Vault asset deposit (10^6) := by auto_hence
```

`asset` is the field with the token, and `deposit` the method that the others may call, fewer than 10^6 times. The answer is **false**:

```text
This history breaks it:
  for G = Alice
  Bob creates Vault(token = asset)
  1. Alice calls deposit(amount = 10) and gets 10
  2. Alice calls gain(amount = 1)
  3. Bob calls deposit(amount = 3) and gets 2
  4. Bob calls deposit(amount = 3) and gets 2
  5. Alice calls redeem(units = 10) and gets 12
  broken: Alice has gained 1 of asset. The statement allows no gain
```

This is the inflation attack. After call 2 a share costs more than 1, so each deposit of 3 buys only two shares, and the rest of it goes to all shares. Alice paid 11 and took out 12. Bob paid 6, and those four shares would pay 4.

The certificate of this vault is correct all the same: the bytecode does what the source says. The mistake is in the source.

`RepairedVault` counts 10^6 shares that belong to nobody. They take most of what the attacker pays in. The same theorem about it is **proved**:

```lean
/-- The same with 10^6 virtual shares. -/
theorem repaired : NoInflation RepairedVault asset deposit (10^6) := by auto_hence
```

## A statement of your own

`NoArbitrage` and `NoInflation` are short forms. Written out, `no_inflation` says:

```lean
theorem no_inflation : ∀ h : Life Vault.spec, ∀ G : Group,
    (∀ c ∈ h.others G, c.method = "deposit") → (h.others G).length < 10^6 → h.gain G h.now.asset ≤ 0 := by sorry
```

Read it from the left. **For every** history `h` of the vault and **for every** group `G` of accounts: **if** every call of the others is a `deposit`, and **if** there are fewer than 10^6 of them, **then** the group has gained at most 0 of the token. `∀` means "for every", and `→` means "if … then". In an editor that knows Lean you type `\all`, `\to`, `\in` and `\le` for `∀`, `→`, `∈` and `≤`.

`sorry` says that you have no proof. The search still looks for calls that break the statement.

**A difference never gets below 0 in Lean, and a division by 0 gives 0.** Nothing reverts there, as it would in Solidity. So the first of these theorems is proved and says nothing, although `gain` adds assets without shares:

```lean
theorem says_nothing : ∀ h : Life Vault.spec, h.now.supply - h.now.assets ≥ 0 := by auto_hence        -- proved
theorem compared : ∀ h : Life Vault.spec, h.now.assets ≤ h.now.supply := by auto_hence                -- false
theorem with_int : ∀ h : Life Vault.spec, (h.now.supply : Int) - h.now.assets ≥ 0 := by auto_hence    -- false
```

Compare the two sides, or sums of them, as in `compared`. If you need the difference itself, write `Int`, which has negative numbers.

## Ordinary statements

Many statements are simpler, and `auto_hence` proves them by going over the calls:

```lean
/-- The vault never holds more than its limit. -/
theorem limited : ∀ h : Life Vault.spec, h.now.assets ≤ 10^30 := by auto_hence

/-- What a group that is alone has taken out, and what the vault still holds, is together no more than the group has paid. -/
theorem covered : ∀ h : Life Vault.spec, ∀ G : Group, h.others G = [] →
    h.gain G h.now.asset + h.now.assets ≤ 0 := by auto_hence
```

A proof of your own can look like this:

```lean
/-- The pool never changes its tokens. -/
theorem same_tokens (h : Life Pool.spec) : h.now.first = h.start.first ∧ h.now.second = h.start.second := by
  refine h.history.relates (R := fun a b : Pool.State => b.first = a.first ∧ b.second = a.second) (by simp) (by grind) ?_
  intro a c m xs b _ _ _ step
  each_step step <;> grind
```

`R` says what is true between an earlier state `a` and a later one `b`. `each_step` then makes one case for each method, and `grind` proves each of them.

### Does a transfer fee create money?

Suppose the caller pays 3 coins to a recipient and 1 to a collector. The contract asks Hence to infer the new supply from the balances.

```hence from=tests/core/theorems/ordinary/FeeTransfer.hence
invariant sum(Account.balance) == total
…
external move(to: Account, collector: Account, amount: UInt, fee: UInt) {
  Account(caller).balance -= amount + fee
  to.balance += amount
  collector.balance += fee
  total = ?
}
```

The invariant alone allows inflation. If the debit were just `amount`, a caller starting with 10 coins would keep 7. The other accounts would receive 3 and 1, and `total = ?` would give 11. The invariant would still hold.

After importing `FeeTransfer`, ask whether every history preserves the initial supply.

```lean from=tests/CoreCalls.lean
theorem fixed_supply (h : Life FeeTransfer.spec) : h.now.total = h.start.total := by auto_hence
```

For a field keyed by one address, `auto_hence` can add up the debits and credits across all the accounts a call touches. It checks that each account can cover its combined debits before cancelling them. The proof also covers transfers to the caller and transfers where the recipient collects the fee.

Here the proof covers every history of the specification. Because `total = ?` depends on an invariant, the command reports a [condition on the completeness of histories](#conditions). Running `hence theorem` with the verified package of `FeeTransfer` discharges that condition and proves the statement for its bytecode.

## The words

| Word | Meaning |
| --- | --- |
| `h : Life Pool.spec` | A creation and any list of successful calls, by anybody and with any answers of other contracts |
| `h.now.asset`, `h.now.Holder_shares a` | A field at the end, and the field `shares` of the entity `Holder` for the address `a` |
| `h.now.member 0` | The field `member: address[Seat]` for the first member of the `enum`. The members count from 0 |
| `h.start.asset` | The same field right after the creation |
| `h.calls` | The calls from outside in their order. What came in while one of them was waiting is in `c.inside` |
| `h.entries` | All calls, also those that came in while another one was waiting |
| `c.method`, `c.caller`, `c.paid`, `c.time` | The name of the method, who called, with how much ether and at what time |
| `c.input.args` | The arguments of a call as a list of numbers, in the order of the signature, such as `[1]` for `take(k = 1)` |
| `a : Address` | Any address. In the statement it is a number |
| `h.creator.sender`, `h.me` | Who created the contract, and its own address |
| `G : Group` | Some accounts that act together, a list of addresses such as `[a, b]` |
| `h.others G` | The calls of everybody else, also those that came in while another call was waiting. `∀ c ∈ h.others G, …` says something about each of them |
| `h.gain G token` | What the group has received of a token in calls of this contract, less what it has paid. A transfer counts if the token confirms it: if it answers `false`, nothing has moved |
| `h.gain G ether` | The same for ether. What is sent along with a call or with the creation counts as paid. Ether that goes into a new contract counts for a group with this contract |
| `h.gainAfter n G token` | The same for the calls after the first `n`. What the creator paid in is not in it, also for `n = 0`. `NoArbitrage` uses it |

**The contract can call itself,** with [`during`](../reference/calls.md). Such a call belongs to the call from outside that led to it, so `h.others` leaves it out. A premise such as `h.others G = []` therefore doesn't exclude it. A premise about all callers in other words can, and then the theorem has [a condition](#conditions).

Two things are taken for granted about `h`, and the report names both under every theorem about a history:

- **Block times never decrease:** no call is earlier than the creation or than a call before it. `h.after_creation` and `h.time_le` say this in a proof. The bytecode cannot enforce it.
- **No transaction is sent from the address of the contract itself.** Nobody has a key for it. An account that delegates to the contract's code by EIP-7702 is not the contract, and nothing is said about it.

An address is a number, and so is an amount. A `bool` is compared with `true` or `false` on the right, as in `h.now.closed = true`. In a report it is 1 or 0.

`h.gain` counts the transfers that the contract asks for and the token confirms. That is what people really get **if the token is honest**. A theorem with `h.gain` says nothing about a token that

* takes a fee from a transfer,
* confirms a transfer that it has not made, or
* answers `false` where your `interface` declares no result. Then the contract does not see this answer, and the theorem does not either. Declare the `bool` and `require` it.

What people pay each other outside of the contract does not count. Nor does ether that reaches the contract without a call, as a reward of a block or from `SELFDESTRUCT`. A contract that pays out all it has can hand such a gift to a group that is alone, and then the group's gain is above 0.

A counterexample can include a transfer between calls. For example, if 3 wei reach a vault without a call, the next method can read those 3 wei in `self.balance`. No `receive` runs and `h.gain` excludes that transfer. The report shows the payment separately. In JSON, `transfers` gives the sender, recipient, asset, amount and number of completed outer calls. Asset `ether` uses wei. Position 0 means after deployment, before the first call.

### `h.gain` or `h.balanceChange`

Both say what a group has won. They differ as soon as somebody moves coins without your contract, for example by sending some to it with a plain `transfer`.

| You want to say | Write | It counts |
| --- | --- | --- |
| **What the contract does to people:** "a saver loses at most one coin for each call" | `h.gain` | the transfers that the contract asks for. A gift to the contract is no loss that it has caused, so it doesn't count |
| **Who is richer afterwards:** "nobody wins, gifts counted" | `h.balanceChange G .coin` | everything: what the group holds at the token now, less what it held at the token's creation. Gifts, minted and burnt coins are in it |

The first sentence needs only your contract:

```lean from=tests/core/theorems/words/Gifts.lean
/-- Whoever has taken out all their shares has lost at most one coin for each call. -/
theorem saver (h : Life OwnBooks.spec) (who : Address) (out : h.now.sharesOf who = 0) :
    - h.gain [who] h.now.asset ≤ h.calls.length := by sorry
```

The second one needs the source of the token too, and a premise about strangers. If they can send coins to the group, the group wins without your contract doing anything. The simplest premise is that nobody else acts. This till pays out whatever somebody has sent to it:

```hence from=tests/core/theorems/words/Till.hence
contract Till {
  endpoint Money using ERC20
  state coin: Money
  constructor(token: Money) { coin = token }
  external take(amount: UInt) { pay amount of coin }
}
```

```lean from=tests/core/theorems/words/Gifts.lean
hence_together Shop with coins : Coins, till : Till

/-- What Alice and her friends get from the till, if nobody else does anything. -/
theorem by_gain (h : Shop) (G : Group) (alone : h.others G = []) (paid_in : h.till.now.coin = h.coins.me) :
    h.gain G h.coins.me ≤ 0 := by sorry

/-- What they have afterwards, less what they had at the start. -/
theorem by_change (h : Shop) (G : Group) (alone : h.others G = []) (paid_in : h.till.now.coin = h.coins.me) :
    h.balanceChange G .coins ≤ 0 := by sorry
```

`by_gain` is false. Alice sends one coin to the till and takes it out again:

```text
    1. Alice calls coins.transfer(to = till, amount = 1) and gets 1
    2. Alice calls till.take(amount = 1)
       till calls coins.transfer(to = Alice, amount = 1) and gets 1
    broken: Alice has gained 1 of coins. The statement allows no gain
```

She has only got back her own coin, and `h.gain` doesn't know that it was hers. `by_change` counts both transfers, 0 in all, and the search finds nothing against it. So if a counterexample to your `h.gain` begins with a plain `transfer` to the contract, ask yourself which of the two questions you meant.

`hence_together` puts both contracts into one history. For the time since an earlier moment `h ≤ g` write `g.balanceChangeSince h G .coin`. The token needs a view `balanceOf(address)` that answers with a field of its state. Hence finds this field and proves that `balanceOf` answers with it. A token that computes its balances has no `h.balanceChange` yet.

The two words are equal if nobody but the contract calls the token (`Together.gain_is_balanceChange`). In general `Together.gain_is_change` says that `h.gain` is exactly what the calls of the contract have done to the balances of the group. `token_law` proves for the token, and `asks_law` for the contract, what the theorem needs. `tests/CoreBalances.lean` shows it for a vault. Instead of `asks_law`, the source alone can be enough: `gaps` lists all calls that `h.gain` does not count, and if there are none, `Together.gain_without_gaps` gets all it needs about the contract by computing (`by native_decide`).

`Together.covered` is about the contract's own balance: what it owes is at most what it holds, in every history. `guards_law` proves for the token that only the owner lowers a balance, and `covers_law` for the contract that no call adds more to the debt than it brings in. The proof knows what `balanceOf` answers the contract. So it also covers a contract that pays out whatever it holds above its debts. `tests/CoreCovered.lean` shows it for such a box, and `tests/CorePoolCovered.lean` for a pool with three coins.

**`h.gain` counts `transfer` and `transferFrom` only.** If the contract mints or burns tokens, as a pool does with its shares, or approves somebody who then fetches them, `h.gain` counts 0 for this. So a theorem with `h.gain` for such a token does not say what it seems to say.

The contract itself never counts as a member of the group, also if its address is in `G`.

If a method has [`during`](../reference/calls.md), others can call the contract while it waits. `h.gain`, `h.others` and `h.entries` count these calls too, `h.calls` does not. `c.inside` lists them for one call. `auto_hence` proves statements about such a contract too, for example that a lone group gets no more ether from a lender than it has paid. The statement can name one `h.gain`, the state now and the state at the start. A comparison such as `h.now.totalShares ≤ - h.gain G h.now.asset` is proved if no call, with all that others do during it, lets the two sides drift apart. So the contract may write its books first and move the coins later. The proof can use the premise `h.others G = []` and what a premise says about fields that no method writes, such as two different tokens. It goes on without other premises, and the message names them if it fails. `NoArbitrage` and `NoInflation` have no automatic proof for such a contract yet.

With the premise `h.uninterrupted` nobody calls the contract while it waits for another contract: no user, no other contract, and not even the contract itself. An ordinary token gives this, because it calls nobody. A token that lets others in during a transfer, as ERC-777 does, breaks it. `auto_hence` can then prove more, for example that a counter which the contract writes only after the call has counted everybody. The report repeats the premise under `takes for granted`. If the source has a call of the contract to itself, the report names it, and the theorem holds only under a [condition](#conditions).

## Several contracts

A pool that trades the shares of a vault, or one that mints its own shares, works with a second contract. `hence_together` puts several imported contracts into one history. The two in this example are in `tests/core/theorems` of the repository:

```lean
hence_import TradedVault as Vault from "../TradedVault.hence"
hence_import ProductPool as Swap from "../ProductPool.hence"
hence_together Market with vault : Vault, pool : Swap

theorem shares_rest : ∀ h g : Market, h ≤ g → 0 < h.vault.now.supply →
    (∀ d ∈ g.since h, d.1 = .vault → d.2.ctx.sender = h.pool.me) →
    ∀ a : Address, g.vault.now.Holder_shares a ≤ h.vault.now.Holder_shares a := by sorry
```

For `h : Market`, `h.vault` and `h.pool` are the histories of the two contracts, with all the words above. `h ≤ g` says that `g` is the same history at a later moment, and `g.since h` has the calls between the two. The statement above says that nobody gets more shares while only the pool calls the vault, once there are shares at all. It is false, and the report shows the calls between the contracts too. With several contracts a search takes longer: here 20 seconds are often too short, so use `--search 120`:

```text
for h = after call 3, g = at the end
...
4. Alice calls pool.back(input = 3) and gets 1
   pool calls vault.transfer(to = Alice, amount = 1) and gets 1
```

**Calls between them work as on the chain.** The other contract finds its method by the [selector](https://docs.soliditylang.org/en/latest/abi-spec.html#function-selector), and the caller reads the answer by its own `interface`. Take a token whose `transfer` returns `true`, and an interface that declares no result for it. The call succeeds, and the caller doesn't see the `true`. If the interface expects a result and the token returns none, as USDT does, the call fails. So declare what the other contract really has. The rules for proofs about such calls also need the same name, arguments and results on both sides, and say so if they differ.

**Views can be asked while their contract waits.** Take `counter.shown()`, which asks `reader.next()`, which asks `counter.value()`. All three calls stand in the history, and `value()` answers from the state in which `counter` waits. Only a contract that asks a view of its own is missing. The report then has a [condition](#conditions).

**Nobody calls one of them while it waits.** With a [lock](../reference/calls.md) such a call changes nothing: it fails, or it is a view and answers. A contract with `during` lets others in, and these histories leave such calls out. So the theorem is proved only under a [condition](#conditions), for each such contract:

```text
ONLY IF nobody calls Vault while it waits for another contract to answer: no user, no other contract of this history and not Vault itself, not even for a view
```

The condition falls away if nobody can call back: the premises name every contract that `Vault` asks, as in `h.vault.start.coin = h.coin.me`, only the constructor sets these fields, and none of these contracts asks anybody or pays ether.

Such theorems are about the specifications only. `--package` does not carry them over to bytecode.

### Can everybody be paid?

A pool that owes its users more than it holds pays the first ones, and the last one gets nothing. `h.solvent` says that this never happens: at every moment between two calls from outside, the balance of the pool at the token is at least the sum of what it owes its users. The pool here is `ordinary/Rewards.hence` in `tests/core/theorems`:

```lean
hence_import Rewards from "../Rewards.hence"
hence_import Token from "../Token.hence"
hence_together Market with pool : Rewards, coin : Token

def Rewards.State.owed (s : Rewards.State) (who : Address) : Nat :=
  (s.User_staked who * s.acc - s.User_debt who) / 10^18

theorem all_paid (h : Market) (own : h.pool.start.coin = h.coin.me) : h.solvent .pool .coin (·.owed) := by auto_hence
```

You write down what one user can take out, here `owed`. The premise says which field of the pool holds this token. The proof finds the rest: it keeps the debts of every finite group of users without the last rounding, and the report shows it after `the proof keeps this in every history`. If users have a part of a whole, such as `shares * assets / supply`, it looks for the field that is always as much as all parts together.

**One wrong rounding, and the last one goes empty.** `ordinary/OneCoinRounded.hence` pays stakes and rewards in the same token. So what it owes a user is the sum of both. Two separate theorems would each count the whole balance for themselves.

```lean
hence_import OneCoinRounded from "../OneCoinRounded.hence"
hence_import Token from "../Token.hence"
hence_together Market with pool : OneCoinRounded, coin : Token

def OneCoinRounded.State.owed (s : OneCoinRounded.State) (who : Address) : Nat :=
  s.User_staked who + (s.User_staked who * s.acc / 10^18 - s.User_debt who)

theorem all_paid (h : Market) (own : h.pool.start.coin = h.coin.me) : h.solvent .pool .coin (·.owed) := by auto_hence
```

This pool rounds `debt` down when somebody stakes. Whoever comes after a reward is then owed a little too much, less than one unit each. The report names the method at which the proof stops, and below it a history with three stakers. Here it is without the calls that the contracts make:

```text
all_paid: false
  line 11: not proved. Tried: for every finite group of users, what the contract owes them is at most its balance
    not shown
    fund: could not show that it brings in what it adds to the debts
  This history breaks it:
    for users = Alice, Bob, Carol
    1. Alice calls coin.transfer(to = Bob, amount = 4) and gets 1
    2. Bob calls coin.approve(spender = pool, amount = 4) and gets 1
    3. Bob calls pool.stake(amount = 3)
    4. Bob calls pool.fund(amount = 1)
    5. Alice calls coin.approve(spender = pool, amount = 4) and gets 1
    6. Alice calls pool.stake(amount = 3)
    7. Alice calls coin.transfer(to = Carol, amount = 3) and gets 1
    8. Carol calls coin.approve(spender = pool, amount = 3) and gets 1
    9. Carol calls pool.stake(amount = 3)
    10. Alice calls pool.fund(amount = 1)
    broken: pool owes Alice 4, Bob 4 and Carol 4, which is 12, and has 11 of coin: 1 too little.
```

Nine units were staked and two paid in as rewards, so the pool has 11. If all three leave, one of them doesn't get everything. The repair is to keep `debt` as the exact product `staked * acc` and to divide only when a reward is paid, as in `ordinary/OneCoin.hence`. For that pool the same statement is proved from the source. The search is random and can show another history the next time.

## From the specification to the bytecode

Everything so far is about the source. If you have built a package from the same source, `--package` carries each proved theorem over to its bytecode:

```sh unrun
hence build Pool.hence Built
hence theorem --package Built
```

The command verifies the package again. If the package was built from another source of the same contract, the report says so, and the package adds nothing to the theorem. Otherwise the report names the creation code and the runtime code for which the theorem holds, and counts what this rests on. If the contract relies on another certified one, give the package of that one with a second `--package`. What the contract assumes about the answers of others stands in the report, since nobody has proved it. The code of a contract with `upgradeable` can be replaced, so `--package` refuses it so far.

For a contract with [`during`](../reference/calls.md), the calls in `c.inside` are the real ones too. This needs a source in which every key of a table is certainly below 2^256. `count + 1` may be larger, so declare `count` as `uint256` and store the number before you use it: `let id = count + 1`, then `count = id`. The report tells you if this is missing. Bytecode that Hence has not compiled may let others in without a lock. Such a contract takes plain ether at that time too, if it has a `receive`. In a history this payment stands in `c.inside` like any other call.

## In a Lean project of your own

You need no Lean project for `hence theorem`. If you have one, require this package in its `lakefile.toml`, and take the version of Lean from the `lean-toolchain` of Hence:

```toml
[[require]]
name = "hence"
path = "../hence"
```

`import Hence.Theory` is the same library: `hence_import`, the words above, `auto_hence` and the search. It contains nothing about bytecode. The path in `hence_import` counts from the folder of the file. The search is a command there, and its result is a theorem that says `¬ …`:

```lean
refute rounding_pays : NoArbitrage PoolRoundedUp first second
```

`lake build` accepts a proof that uses axioms. Only `hence theorem` checks what each theorem rests on.

## Read the result

The first line about a theorem says what is known. Only `proved`, without anything behind it, has no open question.

| The report says | Meaning |
| --- | --- |
| proved | Every [check](#what-stands-behind-proved) has confirmed the theorem |
| proved only under the conditions below | Lean has checked the proof, and at least one other check has not confirmed. Each line with `ONLY IF` names a [condition](#conditions). As long as you do not know that it holds, the theorem may say less than it seems to |
| false | There are calls that break the statement. Lean has replayed them, so this is certain for the specification |
| open | Neither a proof nor a counterexample. **That says nothing about whether the statement is true** |
| rests on an axiom, so it is not proved | Something was assumed without a proof. The report names the axiom and what it says |
| nobody can create the contract, or no history meets its premises, so it says nothing | The proof is right, and the theorem [is about nothing](#theorems-that-say-nothing). Repair the premises or the constructor |
| its statement has an error, so nothing was checked | Lean cannot read the statement, or it does not mean what it seems to. If you used a word that does not exist, the report lists those that do |
| there is an error outside of the theorems, so nothing is proved | An import or a definition has failed, in this file or in one that it imports. After that a name can stand for something else. Repair the line that the report names |
| a call breaks an invariant, so nothing is proved | The source has a mistake. The calls stand at the end of the report |

**"This was not shown"** stands in some conditions. The engine could not confirm the point and has not refuted it either, often because the time was over. So it may be true, but do not rely on it.

The exit code is 0 if every theorem is proved, 4 if some are proved only under conditions, and 3 if there is anything worse. If you know that the conditions of a theorem hold, `--accept NAME` takes them. The report then says `ACCEPTED` in place of `ONLY IF`, and the conditions stay in it. A line with [`not shown`](#what-stands-behind-proved) is not a condition of this kind, and `--accept` leaves it as it is.

### What stands behind "proved"

"Proved" is never the answer because nothing was found. The kernel of Lean has checked the proof, and then each of these checks has to confirm:

| The check | If it finds something |
| --- | --- |
| the proof is complete and rests on no axiom | The theorem is open, or it rests on an axiom |
| the statement has no error | Error |
| the text shown is the statement | Condition. The report prints the full form below the text |
| every word of the statement is known | Error. A name in `Hence.` is a definition of yours, or a word such as `h.now.a` is not the one that `hence_import` makes |
| it speaks about a source of the project, or about none | Error. The specification was written in Lean, so no source stands behind it. Or a term picks it, and nobody knows which source it comes from. Write `Vault.spec`, or a variable for every specification |
| a history meets its premises | Condition, or an error if there certainly is no such history |
| each method or field that it names is in the source | Condition |
| the report names what it takes for granted | It always answers |
| h.gain misses nothing here | Condition. This check is only for statements with `h.gain` |
| no premise about all callers leaves out a call of the contract to itself | Condition |
| a common history has every call of its contracts to their own views | Condition. This check is only for theorems about several contracts |
| nobody calls a contract of this history while it waits | Condition for each contract that lets others in while it waits. This check is only for theorems about several contracts |

And for each contract that the theorem speaks about, here `Vault`:

| The check | If it finds something |
| --- | --- |
| the source of Vault is the text that was read | Error |
| the constructor of Vault asks nobody | Error, see [refused sources](#sources-that-are-refused) |
| nobody replaces the code of Vault | Condition |
| the histories of Vault contain every call | Condition, or an error if a call breaks an invariant |

**`not shown`** with the name of a check means that this check gave no answer at all. The theorem does not count as proved, and `--accept` does not take it. This says nothing about the theorem. It normally is a fault of the command or of a file, so please report it.

**Each theorem names its contracts and their files,** as in `speaks about Vault, Vault.hence`. Two files of a project can have a contract of the same name, for example an old copy, and this line says which one is meant. It begins with `its proof uses` if only the proof needs the contract. A theorem without any, for example a lemma about numbers, `speaks about no specification of the project`.

**The text of a statement can say less than the statement,** because Lean leaves out some of it. `h.now.n ≤ 5` could use a `≤` that somebody has defined anew. So the command reads the printed text again, without the definitions of the project:

- If this gives the same statement, there is nothing to say.
- If only a longer text gives it, the report adds this one: `In full, because the short text can be read in another way`. The long text is the one that counts.
- If no text gives it, the theorem has a condition. Compare the full form with what you meant.

A comment on a theorem stands behind `|`, so that nobody takes it for a line of the report.

**If somebody else wrote the file**, nothing that it says about its own theorems counts, because the command checks each of them again. But a statement means what its definitions say, and only you can judge that: read each definition and each theorem that the report lists after `its words include`. If one has the name of a word of Hence, the line says so: `a definition of this project and not Hence.Core.Spec.Life`. And read the project before you run the command, because Lean [runs code from it](#a-pool-with-a-mistake) with your rights, and such code could change Hence itself.

Two more lines belong to a theorem that is proved:

- **`takes for granted`** names what nobody can check here, for example that a token moves exactly the amount of a transfer. If it is wrong for your token, the theorem says nothing about it.
- **`rests on`** counts the answers of Z3 and cvc5 and the results of compiled code. The kernel of Lean does not check these.

All of this is about the specification. It holds for a contract on the chain only if the report also says [`proved for the bytecode in`](#from-the-specification-to-the-bytecode).

A statement can use definitions of your own. The report names each of them with its file and line, because the theorem says only what they say. Names that begin with `Hence.` belong to the engine and are refused.

**A theorem that a command or a macro has made** has its place in the report too, with the line `A command has made this theorem. It does not stand in the text`.

### Time

The command ends after about ten minutes, even if it is not done, and `--minutes 30` gives it more time. Every 30 seconds it says what it is working on and at which method. For each longer step it also says how long it took.

The report then names what is missing:

- **A theorem is open** if Lean did not finish its file. Lean starts such a file again from its beginning, so give it more time or put its theorems into several files.
- **A theorem has a condition** if its proof is done, but not the proof that [no call is missing in the histories](#conditions). The condition names the methods.

Everything that was finished is stored, and the same command goes on from there.

### Theorems that say nothing

If the premises of a theorem contradict each other, it is true and says nothing about the contract:

```lean
theorem never (h : Life Vault.spec) (low : h.now.assets < 3) (high : 5 < h.now.assets) : h.now.assets = 100 := by omega
```

```text
never: no history meets its premises, so it says nothing, theorems/Vault.lean, line 9
```

The same happens if nobody can create the contract, because its constructor always fails. So `hence theorem` looks for a history that each proved theorem speaks about, and shows it in the report. If there is none and the engine can show that, the theorem counts as an error.

### Sources that are refused

`hence theorem` refuses a source whose constructor calls another contract, sends ether or creates a contract, as [`hence build` does](../reference/state.md#constructor):

```text
theorems/All.lean, line 3: ../Grant.hence, line 11: a constructor does not support a call of another contract yet. Write it into a method that works only once
```

In a history the creation has no such call, so a theorem would say nothing about a contract that makes one. No theorem about such a source counts.

### Conditions

There are eleven kinds of conditions.

**No history is known that meets all premises.** The search has found none, and nobody has shown that there is none. Then the theorem may [say nothing](#theorems-that-say-nothing). The report says whether a creation was found. With `--search 0` every theorem has this condition, because nobody has looked.

**The code can be replaced**, with [`upgradeable by`](../reference/upgrades.md). Whoever may do that can put any code in the place of this one, and no history shows what it does.

**The contract is a second version**, with [`upgrade from`](../reference/upgrades.md#the-next-version). Its histories begin with its own constructor. A contract that was upgraded begins with what the first version has stored, and the theorem says nothing about that one.

**The statement names something that the contract does not have**, such as `c.method = "burn"` for a token without `burn`.

**The contract can call itself,** with [`during`](../reference/calls.md), and the statement speaks about the calls in other words than `h.others` or `h.gain`. The caller of such a call is the contract itself. So a premise such as `∀ c ∈ h.calls, c.caller = a` leaves out every history with such a call, and the condition says that the contract does not call itself. The report names the places in the source. Write the premise with `h.others`, then this condition falls away.

**`h.gain` can miss something.** It counts the transfers that the contract asks for with `transfer` and `transferFrom` as ERC-20 declares them. The report names each place in the source where something else can happen:

| The source | The condition |
| --- | --- |
| calls `mint` or `burn` of the token | None of the units goes to the group, or is taken from it |
| calls another method of the token, such as `approve` | The group gets and loses nothing through it |
| calls such a method at another field, which could hold the same token | The two fields are different contracts. This falls away with an invariant such as `coin != shares`, if only the constructor sets the two. For a table such as `token[Coin]` the statement has to give the key as a constant, and the invariant has to name this entry |
| declares `transferFrom` without a result | Its last argument is an amount and not the number of an NFT |
| declares `transfer` or `transferFrom` in another way than ERC-20 | With an array as the amount, nothing is counted, and the group gets and loses nothing through it. With the usual number of arguments it is counted, and it moves what the method of ERC-20 moves. A view moves nothing, so there the amount has to be 0 |
| writes the field that holds the token | It is the same token in the whole history |
| writes something that decides which token the statement means, or the gain or address of which contract. For example, a function picks one of two fields, or the choice depends on a call | The statement means the same token in the whole history. If you mean the token from the beginning, write `h.start.coin`, which never changes |
| has a `transfer` of its own | The token is not the contract itself |

The number of calls or their times can decide which token is meant, even if no contract writes a field. The condition about the same token then names no place in the source, and ends with `Nothing here says which token it is`.

The report shows these conditions for an open theorem too, since a proof would not remove them.

So with a condition about `mint`, `h.gain G h.now.shares ≤ 0` does not say that nobody gets shares. If you have the source of the token, `h.balanceChange` counts every change of a balance.

`h.gain G h.me` is an error for the same reason: a contract moves its own units in its own fields and asks nobody for it. Use the fields, such as `h.now.units`.

The report looks at each gain by itself. It knows which token you mean if you write `ether`, a field of the contract such as `h.now.coin` or `h.start.token 0`, or another contract of the same history such as `h.vault.me`. A definition of yours that says one of these is fine too. **Every other token can be any address**, and then the report names all places that matter for some token. This is also so for `h.now.token k` with a variable `k`. If the theorem names no source, the condition is `h.gain counts everything that the contract does`, since there is nothing to look at. For ether nothing is missing, as nobody has code at the address 0.

**Somebody can call a contract while it waits.** This is about a history of [several contracts](#several-contracts) in which one has no lock. An ordinary token calls nobody. A token that lets others in during a transfer, as ERC-777 does, breaks the condition. If another contract of the same history can call back, the report names the request during which it can.

**The text shown is not the statement.** See [above](#what-stands-behind-proved) what the report compares.

**The words of a source have to be those that `hence_import` makes.** The report imports each source once more and compares. If a file brings its own `State`, `view` or `Spec.Model`, `h.now.a` could show another field, so a theorem about it is an error.

**A contract can ask a view of its own,** and the theorem is about [several contracts](#several-contracts). Their common history never has such a call, and on the chain the view answers. It is enough that the contract declares the call as one of a view: its own method can answer it without the word `view` too, if it writes nothing. The report names each place in the source where this can happen.

**Calls may be missing in the histories.** A history contains only calls that keep all invariants. If a method can break one, no theorem says anything about that call. The same holds for a call that writes one entry of a table twice, and for a `?` that gets its value from the invariants. So Hence proves for each contract that no call is missing, and stores the result until you change the source. If this does not succeed, the report names the method, the line and the reason. The package of the contract shows it too, so the condition falls away with `--package`.

A contract with an `assumption` is different. The report repeats it under `takes for granted`, and every theorem holds only as long as no answer of the other contract breaks it.

If you know why a condition holds, take it with `--accept` and the name of the theorem. The report repeats it and still does not call the theorem proved, but the exit code no longer counts it:

```sh unrun
hence theorem --accept never
```

For an open theorem the report says how much was tried:

```text
no counterexample among 1943 histories with up to 10 calls by 3 callers, one of them repeated up to 4096 times, 80520 calls tried, 20 s on 2 threads, which does not show that it is true
```

With `--tactics interpreted`, or if the compiled tactics could not be made, the search tries fewer histories in the same time. Then a false statement can stay `open`, and the report says so below this line.

If `auto_hence` fails at one method, the report also shows where. Take a contract in which `plan` checks that the new fee is at most 100, and `apply` puts it into force. The statement `h.now.fee ≤ 100` is true, and still open:

```text
an induction over the calls stops at apply:
  Bob creates Fee()
  1. Alice calls apply()
  suppose that the state is now another one, which keeps all invariants and the statement:
    planned = 200, and not 0
  2. Alice calls apply()
  then this is false: h.now.fee ≤ 100, the left side is 200 and the right side 100
  If calls can lead to such a state, the statement is false. If not, an invariant is missing that excludes it.
```

No call can lead to `planned = 200`, but nothing in the source says so. With `invariant planned <= 100` the theorem is proved. In an editor, `why_not` in front of a statement shows the same. If it finds nothing within 5 seconds, that does not mean that the step holds.

The search tries calls at random and can miss a mistake. In a test with 20 different random numbers and a single search of 20 seconds each, it found the attack on the vault 19 times. Statements about loans with interest need much longer. The command starts one search on each processor, and `hence theorem --search 120` gives them more time. Calls that were found once stay in the report until you change the file or the contract.

**More time helps only within the limits of the search:**

- At most ten different calls by three people. One of the calls can come up to 4,096 times in a row. So an attack that needs a million deposits is never found.
- All tokens are honest. It does not look for a token that lies.
- Nobody uses a contract of their own for the attack.
- When an assignment uses `?`, the search may need some invariants to compute a value. It cannot disprove those same invariants in that search. An unsuccessful search lists their source lines in `requiredRules` and explains the restriction. The proof obligations still include those rules.
- A [sum over a part of the records](../reference/invariants.md#the-sum-over-a-part-of-the-records) is checked separately for each group. For example, each reserve must account for its own loans. A surplus in another reserve cannot make up the difference. Replay checks that unnamed keys contribute zero. If it cannot establish this, the candidate history is inconclusive.


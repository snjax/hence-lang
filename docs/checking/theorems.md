# Theorems

Some questions are about many calls and many people. **Can somebody who trades alone win? Can a depositor take money from the others?** You state such a question as a theorem about everything that can happen to the contract. `hence theorem` then proves it, or looks for calls that break it.

This checks the specification. No bytecode takes part, and `hence build` never asks for it.

## A pool with a mistake

A project is a folder with the contracts and a file of theorems:

```text
Pool.hence   PoolRoundedUp.hence   Vault.hence   RepairedVault.hence
theorems/Protocol.lean
```

[Pool](../../tests/core/theorems/ProductPool.hence) trades two tokens and rounds every payout down. [PoolRoundedUp](../../tests/core/theorems/ProductPoolRoundedUp.hence) differs in one line: `back` rounds up.

```text
let out = input * x / (y + input)                      // Pool
let out = (input * x + y + input - 1) / (y + input)    // PoolRoundedUp
```

The same theorem for both:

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

`first` and `second` are the fields of the contract that hold the two tokens. `auto_hence` looks for the proof. Run `hence theorem` in the folder. `fair` is **proved**, for every number of calls and all amounts. `rounded_up` is **false**, and the report shows why (shortened here, as below):

```text
rounded_up: false, theorems/Protocol.lean, line 12
  The same for the pool that rounds up.
  line 13: not proved. Tried: a pool with the reserves x and y, whose product never falls
    back: could not show that x * y never falls
  This history breaks it:
    for G = Bob
    Bob creates ProductPoolRoundedUp(a = first, b = second)  (line 12)
    1. Alice calls seed(a = 2407, b = 1)  (line 17)
    2. Bob calls back(input = 49) and gets 2359  (line 35)
    3. Bob calls swap(input = 2357) and gets 49  (line 26)
    broken: Bob has gained 2 of first since call 2. The statement allows no gain
```

Bob pays 49 of `second` and gets them back, and keeps 2 of `first`. Two units are little. But the report names the method, and in a token with few decimals two units are worth more.

## A vault that does what it says

[This vault](../../tests/core/theorems/OneVirtualShare.hence) can be built and verified. Its shares never lose value. Is it safe to deposit?

```lean
/-- If all others only deposit, nobody takes out more than they have paid. -/
theorem no_inflation : NoInflation Vault asset deposit (10^6) := by auto_hence
```

`asset` is the field with the token, and `deposit` the method that the others may call, fewer than 10^6 times. The answer is **false**:

```text
This history breaks it:
  for G = Alice
  Alice creates OneVirtualShare(token = asset)  (line 48)
  1. Alice calls deposit(amount = 9) and gets 9  (line 16)
  2. Alice calls gain(amount = 1)  (line 39)
  3. Bob calls deposit(amount = 2) and gets 1  (line 16)
  4. Bob calls deposit(amount = 2) and gets 1  (line 16)
  5. Alice calls redeem(units = 9) and gets 11  (line 28)
  broken: Alice has gained 1 of asset. The statement allows no gain
```

This is the inflation attack. After call 2 a share costs more than 1, so each deposit of 2 buys one share only, and the rest of it goes to all shares. Alice paid 10 and took out 11. Bob paid 4, and his two shares would pay 2.

The certificate of this vault is correct all the same: the bytecode does what the source says. The mistake is in the source.

[RepairedVault](../../tests/core/theorems/TokenVault.hence) counts 10^6 shares that belong to nobody. They take most of what the attacker pays in. The same theorem about it is **proved**:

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

`sorry` says that you have no proof. The search still looks for calls that break the statement.

## The words

| Word | Meaning |
| --- | --- |
| `h : Life Pool.spec` | A creation and any list of successful calls, by anybody and with any answers of other contracts |
| `h.now.asset`, `h.now.Holder_shares a` | A field at the end, and the field `shares` of the entity `Holder` for the address `a` |
| `h.start.asset` | The same field right after the creation |
| `h.calls` | All calls in their order |
| `c.method`, `c.caller`, `c.paid`, `c.time` | The name of the method, who called, with how much ether and at what time |
| `G : Group` | Some accounts that act together |
| `h.others G` | The calls of everybody else |
| `h.gain G token` | What the group has received of a token in calls of this contract, less what it has paid |
| `h.gainAfter n G token` | The same for the calls after the first `n`. `NoArbitrage` uses it |

An address is a number, and so is an amount. A `bool` is compared with `true` or `false` on the right, as in `h.now.closed = true`. In a report it is 1 or 0.

`h.gain` counts what the contract asks a token to move. That is what people really get **if the token is honest**: it moves exactly this amount and takes no fee.

The contract itself never counts as a member of the group, also if its address is in `G`.

A contract with a method that has [`during`](../reference/calls.md) has no `h.gain` yet, because it would have to count the calls that arrive while it waits. `c.inside` lists them. Lean then says that it cannot find an instance of `OneCallAtATime`.

## From the specification to the bytecode

Everything so far is about the source. If you have built a package from the same source, `--package` carries each proved theorem over to its bytecode:

```sh
hence build Pool.hence Built
hence theorem --package Built
```

The command verifies the package again. Then the report names the creation code and the runtime code for which the theorem holds, and counts what this rests on.

If your contract relies on another verified one, with `certified` in its endpoint, give both packages. You can also give the packages of several contracts at once, and each theorem then holds for the package of its own contract:

```sh
hence theorem --package out/Shop --package out/PriceFeed
```

Nobody but you can check that the feed was really created from that package. So the report names its creation code, and says at the end what to check. If your contract has an `assumption` about others instead, the report repeats it. The theorem then holds until an answer breaks the assumption.

The code of a contract with `upgradeable` can be replaced, so `--package` refuses it so far.

For a contract with [`during`](../reference/calls.md), the calls in `c.inside` are the real ones too. This needs a source in which every key of a table is certainly below 2^256. `count + 1` may be larger, so declare `count` as `uint256` and store the number before you use it: `let id = count + 1`, then `count = id`. The report tells you if this is missing.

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

| Result | Meaning |
| --- | --- |
| proved | Lean has checked the proof. The report counts what it rests on besides the kernel of Lean, such as results of compiled code. It also shows a history that meets all premises |
| false | There are calls that break the statement. Lean has replayed them, so this is certain for the specification |
| open | Neither a proof nor a counterexample. **That says nothing about whether the statement is true** |
| its statement has an error | Lean cannot read the statement, so nothing was checked. If you used a word that does not exist, the report lists those that do |

**Take a `WARNING` below a proved theorem seriously.** The first line then says `proved, but see the warning`. Most often no history was found that meets all premises. If they contradict each other, the theorem is true and says nothing about the contract:

```lean
theorem never (h : Life Vault.spec) (low : h.now.assets < 3) (high : 5 < h.now.assets) : h.now.assets = 100 := by omega
```

The same happens if nobody can create the contract, because its constructor always fails. Another warning tells you that the statement names a method that the contract does not have, such as `c.method = "burn"` for a token without `burn`.

For an open theorem the report says how much was tried:

```text
no counterexample among 2824 histories with up to 10 calls by 3 callers, 125123 calls tried, 20 s on 2 threads, which does not show that it is true
```

The search tries calls at random and can miss a mistake. In a test with 20 different random numbers and a single search of 20 seconds each, it found the attack on the vault 18 times. Statements about loans with interest need much longer. The command starts one search on each processor. So give an open theorem more time, as in `hence theorem --search 120`. Calls that were found once stay in the report until you change the file or the contract.

The search uses tokens that are honest, at most ten calls and three people. It does not look for attacks with a token that lies, or that go through a second contract.

The exit code is 0 if every theorem is proved, and 3 if one is false or open.

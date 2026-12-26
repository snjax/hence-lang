# Theorems

Some questions are about many calls and many people. **Can somebody who trades alone win? Can a depositor take money from the others?** You state such a question as a theorem about everything that can happen to the contract. `hence theorem` then proves it, or looks for calls that break it.

This checks the specification. No bytecode takes part, and `hence build` never asks for it.

## A pool with a mistake

A project is a folder with the contracts and a file of theorems:

```text
Pool.hence   PoolRoundedUp.hence   Vault.hence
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

/-- Whoever trades alone cannot win one token without losing the other. -/
theorem fair : NoArbitrage Pool first second := by auto_hence

/-- The same for the pool that rounds up. -/
theorem rounded_up : NoArbitrage PoolRoundedUp first second := by auto_hence
```

`first` and `second` are the fields of the contract that hold the two tokens. `auto_hence` looks for the proof. Run `hence theorem` in the folder. `fair` is **proved**, for every number of calls and all amounts. `rounded_up` is **false**, and the report shows why (shortened here, as below):

```text
rounded_up: false, theorems/Protocol.lean, line 11
  The same for the pool that rounds up.
  line 12: not proved. Tried: a pool with the reserves x and y, whose product never falls
    back: may lower x * y
  This history breaks it:
    for G = Alice, n = 2
    Alice creates ProductPoolRoundedUp(a = first, b = second)  (line 12)
    1. Alice calls seed(a = 8, b = 1)  (line 17)
    2. Alice calls back(input = 1) and gets 4  (line 35)
    3. Alice calls back(input = 1) and gets 2  (line 35)
    4. Alice calls swap(input = 1) and gets 1  (line 26)
    broken: Alice has gained 1 of first since call 3. The statement allows no gain
```

In calls 3 and 4 Alice pays 1 of `second` and gets it back, and she keeps 1 of `first`. One unit is little. But the report names the method, and a token with few decimals or a pool with small reserves makes one unit worth more.

## A vault that does what it says

[This vault](../../tests/core/theorems/OneVirtualShare.hence) can be built and verified. Its shares never lose value. Is it safe to deposit? Suppose that all others only deposit:

```lean
/-- If all others only deposit, nobody takes out more than they have paid. -/
theorem no_inflation : ∀ h : Life Vault.spec, ∀ G : Group,
    (∀ c ∈ h.others G, c.method = "deposit") → h.gain G h.now.asset ≤ 0 := by sorry
```

`sorry` says that you have no proof. The search still looks for a counterexample:

```text
This history breaks it:
  for G = Alice
  Alice creates OneVirtualShare(token = asset)  (line 48)
  1. Alice calls deposit(amount = 7) and gets 7  (line 16)
  2. Alice calls gain(amount = 1)  (line 39)
  3. Bob calls deposit(amount = 2) and gets 1  (line 16)
  4. Bob calls deposit(amount = 2) and gets 1  (line 16)
  5. Alice calls redeem(units = 7) and gets 9  (line 28)
  broken: Alice has gained 1 of asset. The statement allows no gain
```

This is the inflation attack. After call 2 a share costs more than 1, so each deposit of 2 buys one share only, and the rest of it goes to all shares. Alice paid 8 and took out 9. Bob paid 4, and his two shares would pay 2.

The certificate of this vault is correct all the same: the bytecode does what the source says. The mistake is in the source. More virtual shares make the attack a loss for the attacker.

## The words

| Word | Meaning |
| --- | --- |
| `h : Life Pool.spec` | A creation and any list of successful calls, by anybody and with any answers of other contracts |
| `h.now.asset`, `h.now.Holder_shares a` | A field at the end, and a table of an entity |
| `h.calls`, `c.method` | All calls, and the name of the method of one |
| `G : Group` | Some accounts that act together |
| `h.others G` | The calls of everybody else |
| `h.gain G token` | What the group has received of a token in calls of this contract, less what it has paid |

`h.gain` counts what the contract asks a token to move. That is what people really get **if the token is honest**: it moves exactly this amount and takes no fee.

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

**Take a `WARNING` below a proved theorem seriously.** It says that no history was found that meets all premises. If they contradict each other, the theorem is true and says nothing about the contract:

```lean
theorem never (h : Life Vault.spec) (low : h.now.assets < 3) (high : 5 < h.now.assets) : h.now.assets = 100 := by omega
```

For an open theorem the report says how much was tried:

```text
no counterexample among 2896 histories with up to 10 calls by 3 callers, 129068 calls tried, 20 s on 2 threads, which does not show that it is true
```

This line is from the vault above, which is broken. Two searches for 20 seconds missed the attack, and four found it. The command starts one on each processor. So give an open theorem more time, as in `hence theorem --search 120`. Calls that were found once stay in the report until you change the file or the contract.

The search uses tokens that are honest, at most ten calls and three people. It does not look for attacks with a token that lies, or that go through a second contract.

The exit code is 0 if every theorem is proved, and 3 if one is false or open.

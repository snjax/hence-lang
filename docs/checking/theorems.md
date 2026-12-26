# Theorems

Some questions are about many calls and many people. **Can somebody who trades alone win? Can a depositor take money from the others?** You state such a question as a theorem about everything that can happen to the contract. `hence theorem` then proves it, or looks for calls that break it.

This checks the specification. No bytecode takes part, and `hence build` never asks for it. Theorems are written in [Lean](https://lean-lang.org), the language in which Hence checks its proofs. You need only a few words of it, and this page explains them.

## A pool with a mistake

A project is a folder with the contracts and a file of theorems:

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
  state x, y, shares: UInt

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

`PoolRoundedUp` differs in one line. `back` rounds up:

```diff
-    let out = input * x / (y + input)
+    let out = (input * x + y + input - 1) / (y + input)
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

The first lines are the same in every such file, with a `hence_import` for each contract. A theorem has three parts:

| Part | Meaning |
| --- | --- |
| `theorem fair` | A name of your choice. The report uses it |
| `NoArbitrage Pool first second` | The statement: if a group acts alone from some moment on and loses neither token, it wins neither of them. `first` and `second` are the fields of the contract that hold the two tokens |
| `:= by auto_hence` | Hence shall look for the proof |

Run `hence theorem` in the folder. `fair` is **proved**, for every number of calls and all amounts. `rounded_up` is **false**, and the report shows why (shortened here, as below):

```text
rounded_up: false, theorems/Protocol.lean, line 12
  The same for the pool that rounds up.
  line 13: not proved. Tried: a pool with the reserves x and y, whose product never falls
    back: may lower x * y
  This history breaks it:
    for G = Bob, n = 1
    Bob creates PoolRoundedUp(a = first, b = second)  (line 20)
    1. Alice calls seed(a = 2407, b = 1)  (line 26)
    2. Bob calls back(input = 49) and gets 2359  (line 46)
    3. Bob calls swap(input = 2357) and gets 49  (line 36)
    broken: Bob has gained 2 of first since call 2. The statement allows no gain
```

Bob pays 49 of `second` and gets them back, and keeps 2 of `first`. Two units are little. But the report names the method, and in a token with few decimals two units are worth more.

## A vault that does what it says

`Vault` takes a token and gives shares for it, by this rule:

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
  Alice creates Vault(token = asset)
  1. Alice calls deposit(amount = 9) and gets 9
  2. Alice calls gain(amount = 1)
  3. Bob calls deposit(amount = 2) and gets 1
  4. Bob calls deposit(amount = 2) and gets 1
  5. Alice calls redeem(units = 9) and gets 11
  broken: Alice has gained 1 of asset. The statement allows no gain
```

This is the inflation attack. After call 2 a share costs more than 1, so each deposit of 2 buys one share only, and the rest of it goes to all shares. Alice paid 10 and took out 11. Bob paid 4, and his two shares would pay 2.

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

## The words

| Word | Meaning |
| --- | --- |
| `h : Life Pool.spec` | A creation and any list of successful calls, by anybody and with any answers of other contracts |
| `h.now.asset`, `h.now.Holder_shares a` | A field at the end, and a table of an entity |
| `h.calls`, `c.method` | All calls, and the name of the method of one call `c` |
| `G : Group` | Some accounts that act together |
| `h.others G` | The calls of everybody else. `∀ c ∈ h.others G, …` says something about each of them |
| `h.gain G token` | What the group has received of a token in calls of this contract, less what it has paid |
| `h.gain G ether` | The same for ether. What is sent along with a call counts as paid |
| `h.gainAfter n G token` | The same for the calls after the first `n`. `NoArbitrage` uses it |

`h.gain` counts what the contract asks a token to move. That is what people really get **if the token is honest**: it moves exactly this amount and takes no fee. What people pay each other outside of the contract does not count.

The contract itself never counts as a member of the group, also if its address is in `G`.

A contract with a method that has [`during`](../reference/calls.md) has no `h.gain` yet, because the calls that arrive while it waits are not in the history. Lean then says that it cannot find an instance of `OneCallAtATime`.

## From the specification to the bytecode

Everything so far is about the source. If you have built a package from the same source, `--package` carries each proved theorem over to its bytecode:

```sh
hence build Pool.hence Built
hence theorem --package Built
```

The command verifies the package again. Then the report names the creation code and the runtime code for which the theorem holds, and counts what this rests on. Packages of contracts that create other contracts, call certified ones or assume something about others cannot be used here yet.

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
no counterexample among 2824 histories with up to 10 calls by 3 callers, 125123 calls tried, 20 s on 2 threads, which does not show that it is true
```

The search tries calls at random and can miss a mistake. In a test with 20 different random numbers and a single search of 20 seconds each, it found the attack on the vault 18 times. Statements about loans with interest need much longer. The command starts one search on each processor. So give an open theorem more time, as in `hence theorem --search 120`. Calls that were found once stay in the report until you change the file or the contract.

The search uses tokens that are honest, at most ten calls and three people. It does not look for attacks with a token that lies, or that go through a second contract.

The exit code is 0 if every theorem is proved, and 3 if one is false or open.

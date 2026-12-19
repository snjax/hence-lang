# Tokens with a variable set of methods

[Credits.hence](Credits.hence) gives the creator a million units, accepts `pay` translations, and gives you two ways to read a single balance. The same compiler accepts [LP's historical interface](../historical/LiquidityToken.hence), which output when created is zero. The external interface, the output amount, the order, number, and method names are derived from the contents of the file.

```sh
python3 scripts/ledger.py examples/ledgers/Credits.hence --out .work/Credits
python3 scripts/verify_ledger.py examples/ledgers/Credits.hence .work/Credits
python3 scripts/test_ledger.py --proof
python3 bench/toolchain.py
python3 bench/ledger_smoke.py .work/Credits
```

The build result contains the source, ABI, plan, two bytecode images, theorems `LedgerBundle.delivered` and `LedgerBundle.observed`, and checksums. Independent verification reads the source as data and restores the obligation on the transmitted bytes. It tests both theorems in a separate project and runs `leanchecker`. The `--proof` parameter in the tests changes the goal of the `pay` transition and updates the constructor with runtime. Such a package rejects the Lean core.

You can set exactly one issue to the creator through pair assignments in the constructor or omit the constructor. In both cases, there is no event in the creation. To check for the change, change both amounts to 500, rename `pay`, and specify a new directory to build. If the amounts diverge or the meaning of the transfer changes, the recognition will reject the contract.

The default policy is the historical LP. Address zero is allowed if the source does not specify an additional prohibition. Any limit decreases at `transferFrom`, including the maximum limit. Transfers verify the availability of funds and do not change the balance. When translating yourself through an intermediary, the limit is spent. Events and checks are taken from complete body methods. `bytes32` metadata has a fixed length.

[General run for release](../../scripts/engine_suite.py) includes four packages of this profile. `LedgerCredits` checks the base set, `LedgerSplit` checks the distribution, `LedgerRestricted` checks the constraints, and `LedgerLiquidity` uses [LP](../historical/LiquidityToken.hence) without initial emission.

## Restrictions on operations

[Restricted.hence](Restricted.hence) sets one limit for two types of transfers. The owner can grant permission over the limit. The contract prohibits transferring to zero address and issuing permission to himself.

```text
const cap = 100000

external transferFrom(owner: Provider, to: Provider, amount: UInt) {
  require owner != zero && to != zero
  require amount <= cap
  let spender = Provider(msg.sender)
  move(owner, to, amount)
  require amount <= limit(owner, spender)
  limit(owner, spender) -= amount
  emit Transfer(owner, to, amount)
  return true
}
```

```sh
python3 scripts/ledger.py examples/ledgers/Restricted.hence --out .work/Restricted
python3 scripts/verify_ledger.py examples/ledgers/Restricted.hence .work/Restricted
python3 bench/ledger_smoke.py .work/Restricted
```

Before the first `let` or action in translation, authorization, or distribution, `require` with `==`, `!=`, `<`, and `<=` operators can be added. Method parameters, `msg.sender`, `zero`, constants, and entire literals within a word are available. To compare addresses and numbers, you need values of the same type. Conditions are checked in order. At the first revert, the contract reverts with an empty answer. Such a revert does not change the balance, the allowances, and the events. The rules of this group don't read the vault. Checks of balance and permits are included in the initial transactions and remain mandatory.

To set the range from 6 to 25 000, change `cap` to 25000 and write `require 5 < amount && amount <= cap` in both translations. The build will re-introduce the checks on the parameter positions and prove them for any input. For a nine-method scheme, up to six comparisons are available for each method. The overall boundary of `22 × method count + 31 × comparisons per method ≤ 396` leaves room for the rest of the checks in the 512 gas unit budget at entry.

It is also useful to check the opposite condition on the sender, for example, to allow only your own debits. This configuration is compiled with the same names and signatures.

```sh
sed 's/contract Restricted/contract Windowed/; s/const cap = 100000/const cap = 25000/; s/require amount <= cap/require 5 < amount \&\& amount <= cap/; s/require spender != msg.sender/require spender == msg.sender/' \
  examples/ledgers/Restricted.hence > .work/Windowed.hence
python3 scripts/ledger.py .work/Windowed.hence --out .work/Windowed
python3 scripts/verify_ledger.py .work/Windowed.hence .work/Windowed
python3 bench/ledger_smoke.py .work/Windowed
```

The `--proof` test checks the initial variant, the change in the limit with the addition of a lower bound and the conditions for the [Split.hence](Split.hence) distribution. The kernel also checks the order of the conditions, even if their permutation changes only the revert price. Metadata uses the historical `bytes32` format, `decimals()` returns `uint256`. For a allowance equal to the largest whole word, the usual debit is retained.

## Historic LP

```sh
python3 scripts/ledger.py examples/historical/LiquidityToken.hence --out .work/LedgerLP
python3 scripts/verify_ledger.py examples/historical/LiquidityToken.hence .work/LedgerLP
python3 bench/ledger_smoke.py .work/LedgerLP
```

In this example, all nine LP methods are verified after metadata initialization. The constructor of the individual token leaves a zero output. Verification on local EVM covers reads, allowances, zero translations, and reverts. The booth then sets the synthetic values of the owner’s output and balance through `anvil_setStorageAt` and checks the actual transfer of funds and the consumption limits. The general call theorem is also applicable for non-zero emission if a correct representation of the state is given. Adding liquidity and issuing shares on the exchange are beyond the scope of this file.

## Computable methods

In [Panel.hence](Panel.hence), two arbitrary names and formulas are added to the same token.

```text
external view weighted(a: Provider, b: Provider) = (3 * a.units + b.units) / 4
external view outstanding(a: Provider) = shares - a.units
```

```sh
python3 scripts/ledger.py examples/ledgers/Panel.hence --out .work/Panel
python3 scripts/verify_ledger.py examples/ledgers/Panel.hence .work/Panel
python3 bench/ledger_smoke.py .work/Panel
```

Expressions allow for one or two parameters, `shares`, balance, integer constants, and operations `+`, `-`, `*`, `/` over natural numbers. The division throws away the fractional part. From the invariant sum, the engine outputs an upper estimate of each balance. The constructor sets the release, all actions save it. Therefore, when calculating `outstanding`, the output can be substituted as a literal. To test a new formula, it is enough to change, for example, the numerator `weighted` to `3 * a.units + b.units + 1` and restart the build to another directory.

[Analysis of intervals](../../Hence/DSL/Ledger/Term.lean) checks each intermediate result. Both addresses can match, so the upper limit of `2 * shares` is checked for `a.units + b.units`. When `2^256 - 1` is released, such calculations are rejected. [Byte testing](../../Hence/IR/Ledger/Eval.lean) limits the computation of 75 000 units of gas at the top estimate and 1024 elements of the stack. The `--proof` test additionally replaces the multiplication with addition in `weighted` and checks for kernel failure.

## Repetitive terms

[Rewards.hence](Rewards.hence) introduces a reward calculation with the portion held rounded down.

```text
external view net(a: Provider, b: Provider) = 3 * a.units + b.units - (a.units + 2 * a.units) / 10
external view carry(a: Provider, b: Provider) = a.units + a.units + b.units - 2 * a.units
```

```sh
python3 scripts/ledger.py examples/ledgers/Rewards.hence --out .work/Rewards
python3 scripts/verify_ledger.py examples/ledgers/Rewards.hence .work/Rewards
python3 bench/ledger_smoke.py .work/Rewards
```

[Comparison of sums](../../Hence/DSL/Ledger/Alias.lean) takes into account the multiplicity of each term and the decrease in the value of the division. For `net`, the compiler proves that three copies of the `a` balance are enough to subtract at any address. For `carry`, it matches two `a.units` entries with one `2 * a.units` product. If the multiplier is replaced by 3 in the deductible, the expression can become negative at a zero balance of `b`. The build will reject it. The rules are conservative. For example, they do not use a permutation of nonlinear multipliers to prove `a.units * b.units - b.units * a.units`. If no rule proves safety, assembly is terminated.

## Modified fee

In [Split.hence](Split.hence), the `distribute` method deducts the entire amount and distributes it between two addresses. The fee size is set by one line.

```text
let fee = amount * 37 / 10000
let net = amount - fee
```

```sh
python3 scripts/ledger.py examples/ledgers/Split.hence --out .work/Split
python3 scripts/verify_ledger.py examples/ledgers/Split.hence .work/Split
python3 bench/ledger_smoke.py .work/Split
```

[Testing the formula](../../Hence/DSL/Ledger/Portion.lean) allows for `amount`, integer division `x / d`, a fraction of `x * k / d`, and the addition of `amount - x`. In each case, `x` may be the result of a previous operation. The constants satisfy `0 ≤ k ≤ d`, `0 < d < 2^256`. The build will reject the multiplication if the emission cannot guarantee the absence of overflow. If the first address should get one seventh and the second all the rest, it is enough to replace the formula with `let fee = amount - amount / 7`. The following commands create such an option and test it without new proof manually.

```sh
sed 's/contract Split/contract Rest/; s#amount \* 37 / 10000#amount - amount / 7#' \
  examples/ledgers/Split.hence > .work/Rest.hence
python3 scripts/ledger.py .work/Rest.hence --out .work/Rest
python3 scripts/verify_ledger.py .work/Rest.hence .work/Rest
python3 bench/ledger_smoke.py .work/Rest
```

[Proof of distribution](../../Hence/DSL/Ledger/Distribute.lean) uses the amount on all accounts and saves it if any match of sender, receiver and builder. The requirement to cover the full amount is checked before the credits are credited, even when all addresses are equal. In [code EVM](../../Hence/IR/Ledger/Split.lean), each enrollment reads the result of the previous entry. The two events remain separate, including at zero enrollment. The upper limit for calculating the fraction itself is 1024 gas, 80 000 gas is enough for the entire call without the transaction cost. The `--proof` test replaces the bet in bytecode and checks for kernel failure.

## What can be restored by events

For any `a` address and any reference history, `LedgerBundle.observed` gives exact equality in natural numbers.

```text
balance(a) + Σ Transfer(a, _, amount) = initial(a) + Σ Transfer(_, a, amount)
totalSupply = initialSupply
```

`initial(a)` is equal to the release for the creator and zero for the rest. If the contract is created without issuance, all these values are zero. The sums take into account the `amount` field of each stored event. The transfer itself falls into both amounts, the distribution takes into account both events even when the addresses match. The issuance of a permit does not change any of the amounts.

[The law for the specification](../../Hence/DSL/Ledger/Journal.lean) is proven once for all supported classes of methods. [Chain induction](../../Hence/DSL/Ledger/Series.lean) uses the original `initializes` and `admits` without importing EVM. [Relationship to execution](../../Hence/Proof/Ledger/History.lean) starts with the actual `creation.hex` at zero payment and enough gas to create. For each treatment, `runtime.hex` receives arbitrary data and a gas budget. Verification includes reverts, static calls, unknown selectors, parent frame cancellations, and transaction boundaries. [Reading lairs](../../Hence/Proof/Ledger/Logs.lean) selects new entries of the current address by topic and data. The balance of each address is calculated independently of the logs via slot `2 + a`, the release is read from slot `1`.

The theorem refers to the history of a single instance of a contract. The senders must be placed in the 160 bit. Emission and equality of balances on the journal are also proved when the keys of the storage of different limits match. Each method addresses a maximum of one owner-intermediary pair, so `Package.accounting` reads the limit of that pair out of the actual slot before each call.

**Guarantee limit.** The movement of funds can be confirmed from the journal. In order to separately confirm the mediator’s right to write off and preserve other people’s limits throughout history, theorem `Proof.Ledger.history` with the `LP.Separate` condition for the pairs used is needed. Match of slots of different pairs could give them an overall limit, while maintaining the right events and final balances.

[Test Anvil](../../bench/ledger_smoke.py) verifies the balances recovered from the log against slots after each transaction is sent.

## Boundaries

The state schema, invariant sums, events, translation equations and limit issuance correspond to the example. Computable and constant reads, total output, balance, limit, translation, distribution to two addresses, issuing a limit and transfer to a limit are allowed. Any method can be renamed, omitted or provided several times under different names. The linear table contains up to 18 selectors. The total block of operations occupies 314 bytes and is still stored even when methods are skipped. The loader checks individual bytes of the source, the size of which is limited to 16 KiB.

[Package commitment](../../Hence/Proof/Ledger/Package.lean) connects the result of parsing, initialization, creation and all calls to two images. [call](../../Hence/Proof/Ledger/Runtime.lean) requires a presented correct state, an 160-bit sender address, and the storage keys for the owner-intermediary pairs used. For balances, the difference is proven at all addresses. Other preconditions and external calls to this subset are not available.

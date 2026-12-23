# Your first contract

Reserve 250 units from a budget of 10,000 and charge a fee of 3. How many storage slots do you need for the three balances? With Hence, **two**. The invariant determines the third.

```hence
contract Allocation {
  state free, reserved, fees: UInt
  constructor() { free = 10000 }
  invariant free + reserved + fees == 10000

  external allocate(amount: UInt, fee: UInt) {
    require amount <= free
    require fee <= free - amount
    free -= amount + fee
    reserved += amount
    fees = ?
  }

  external view available() = free
}
```

`fees = ?` asks Hence to infer the new balance. The invariant leaves one answer, `10000 - (free + reserved)`. Anyone can call this example. It tracks a budget without moving ETH.

## Install Hence

Use Linux x86-64 with glibc 2.27 or later, Node.js 18+ with npm, tar, gzip and [Elan](https://lean-lang.org/install/). The package includes the compiler, verifier and both solvers. No system Python installation is required.

<!-- npm-install -->
From a Git checkout, run `npm install --global .`. With the prebuilt package, run the command below in the download directory.

```sh
npm install --global ./hence-lang-cli-0.1.0-alpha.3.tgz
```
<!-- /npm-install -->

To reproduce the published build, [install the tagged archive](alpha.md#install-the-tagged-cli). The npm command `hence --version` should report `0.1.0-alpha.3`.

Start in an empty directory. Skip `hence examples` if you already have the examples in a checkout.

```sh
hence --version
hence examples
```

## Build and verify

Elan downloads the [pinned Lean toolchain](../lean-toolchain) on first use. Building the Lean modules can take several minutes. Hence caches them for future runs. No wallet or RPC endpoint is needed.

The code above is already in [Allocation.hence](../examples/auto/Allocation.hence). Run it with a fresh output directory.

```sh
src=examples/auto/Allocation.hence
out=.work/Allocation
hence build "$src" "$out" --engine auto
hence verify "$src" "$out" --engine auto
```

Look for `Verified Allocation`. The alpha produces 96 creation bytes and 78 runtime bytes. Open `plan.json` in the output directory. The `slots` object lists `free` and `reserved`. Look under `derived` for the formula for `fees`.

## Follow a call

| Request | Free | Reserved | Fees | Outcome |
|---|---:|---:|---:|---|
| Deploy | 10,000 | 0 | 0 | Ready |
| `allocate(250, 3)` | 9,747 | 250 | 3 | Success |
| `allocate(9747, 1)` | 9,747 | 250 | 3 | Revert |
| `available()` | 9,747 | 250 | 3 | Returns 9,747 |

The second request fits the amount check. Its fee would put the budget one unit over the limit. The second `require` fails and all three balances stay unchanged.

## Prove an extra rule

Can another successful call reduce fees? Ask Lean about the specification alone. You can run this even before `hence build`.

```sh
hence prove "$src" --nondecreasing fees
```

Once you have a build, connect the rule to its verified bytecode.

```sh
hence prove "$src" --nondecreasing fees --package "$out"
```

The rule compares fees before and after each allowed transition. It says nothing about [who can spend the budget](language.md#caller-and-abi). Next, try [splitting a payment](transfers.md#split-a-payment) or [proving a no-arbitrage rule](no-arbitrage.md) across many calls.

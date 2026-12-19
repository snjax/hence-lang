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

## Build and verify

Use Linux, Python 3.11+ and [Elan](https://lean-lang.org/install/). Get the [source](../) and open a terminal in the project directory. The first run downloads the [pinned Lean toolchain](../lean-toolchain) and builds dependencies. No wallet or RPC endpoint is needed.

The code above is already in [Allocation.hence](../examples/auto/Allocation.hence). Run it with a fresh output directory.

```sh
src=examples/auto/Allocation.hence
out=.work/Allocation
bin/hence build "$src" "$out" --engine auto
bin/hence verify "$src" "$out" --engine auto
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

Can another successful call reduce fees? Check this property separately, keeping the same package.

```sh
bin/hence prove "$src" --nondecreasing fees --package "$out"
```

The rule compares the fee balance before and after each allowed transition. It says nothing about who can spend the budget. Learn [how to restrict the caller](language.md#caller-and-abi) or [how to split a payment](transfers.md#split-a-payment).

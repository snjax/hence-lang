# Your first contract

**This is a beta, without an independent audit.** Hence still refuses [many correct contracts](../BETA.1.md#limits). Read [what you have to trust and what is not proved](trust.md).

Reserve 250 units from a budget of 10,000 and charge a fee of 3. What does the fee balance have to be afterwards? You do not have to write it down. The invariant leaves **one** answer, and Hence finds it.

```hence from=examples/auto/Allocation.hence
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

`fees = ?` asks Hence for the new balance. Only `10000 - (free + reserved)` keeps the invariant. Anyone can call this example. It tracks a budget without moving ETH.

## Install Hence

There is no package for macOS or Windows. Use Linux x86-64 with glibc 2.27 or later, Node.js 18+ with npm, tar, gzip and [Elan](https://lean-lang.org/install/). The package includes the compiler, verifier and both solvers. No system Python installation is required. Plan with 16 GB of memory. Contracts of 100 to 200 lines took 2 to 6 GB here. 3pool, our largest, took 8.2 GB on four processors, and a method near the [limit of cases](../BETA.1.md#limits) about 13 GB.

<!-- npm-install -->
From a Git checkout, run `npm install --global .`. This also needs Git, Bash, curl, unzip and sha256sum, and it downloads Python and both solvers. The prebuilt package is on the [release page](https://github.com/snjax/hence-lang/releases), with its SHA-256. Run the command below in the download directory.

```sh unrun
npm install --global ./hence-lang-cli-0.1.0-beta.1.tgz
```
<!-- /npm-install -->

Start in an empty directory. Skip `hence examples` if you already have the examples in a checkout.

```sh
hence --version
hence examples
```

## Build and verify

Elan downloads the [pinned Lean toolchain](../lean-toolchain) on first use. The first command compiles the engine, and the first `build` also its tactics. Here it took 3 minutes for the first command and over one more for the first `build`, with 16 threads. On a bare Ubuntu 24.04 with four processors both together took about 8 minutes, including the download of Lean. This happens once for each version of Hence. No wallet or RPC endpoint is needed.

The code above is already in [Allocation.hence](../examples/auto/Allocation.hence). Ask what can make a call fail, build the contract into a new directory and verify the result.

```sh
src=examples/auto/Allocation.hence
out=.work/Allocation
hence explain "$src"
hence build "$src" "$out"
hence verify "$src" "$out"
```

`build` and `verify` print `Verified` with the hashes of the bytecode, and then what the certificate says about each method:

```text output
allocate(uint256,uint256)  at most 44,340 gas
  reverts only if it gets less gas or if
    the calldata does not match the signature
    ether is sent
    it runs inside a static call and has an effect
    line 7: free < amount
    line 8: free - amount < fee
```

Lines 7 and 8 are the two `require` statements. `explain` also listed two reasons that the proof excluded, so this list no longer has them: that `free` does not cover what line 9 takes, and that no value of `fees` satisfies the invariant.

The bytecode is in `creation.hex` and `runtime.hex`, and the interface in `abi.json`. Whoever receives the package runs `verify` with their own copy of the source. Nothing else in the package has to be trusted.

## Follow a call

| Request | Free | Reserved | Fees | Outcome |
|---|---:|---:|---:|---|
| Deploy | 10,000 | 0 | 0 | Ready |
| `allocate(250, 3)` | 9,747 | 250 | 3 | Success |
| `allocate(9747, 1)` | 9,747 | 250 | 3 | Revert |
| `available()` | 9,747 | 250 | 3 | Returns 9,747 |

The second request fits the amount check. Its fee would put the budget one unit over the limit. The second `require` fails and all three balances stay unchanged.

## Prove an extra rule

Can a later call reduce the fees? State what you expect in a [file of its own](../examples/core/properties/Allocation.hence).

```hence from=examples/core/properties/Allocation.hence
import "../../auto/Allocation.hence"

property FeesStay of Allocation {
  nondecreasing(fees)
}
```

Hence proves it from the specification alone, so you can do this before you build anything.

```sh
rule=examples/core/properties/Allocation.hence
hence prove "$rule"
```

Once you have a build, state the rule for its bytecode.

```sh
hence prove "$rule" --package "$out"
```

The rule compares the fees before and after each change of the state. It says nothing about who can spend the budget: in this contract, anyone can. Next, read the [language](reference/index.md) or the [commands](cli.md), or look at the [examples](../examples/core/README.md).

# Your first contract

**This is a beta, without an independent audit.** Hence still refuses [many correct contracts](limits.md#correct-contracts-that-are-refused). Read [what you have to trust and what is not proved](trust.md).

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

| You need | |
| --- | --- |
| System | Linux x86-64 with glibc 2.27 or later. There is no package for macOS or Windows |
| Programs | Node.js 18 or later with npm, tar, gzip and [Elan](https://lean-lang.org/install/) |
| Memory | 16 GB. Contracts of 100 to 200 lines took 2 to 6 GB here |

The package brings the compiler, the verifier and both solvers.

<!-- npm-install -->
From a Git checkout, run `npm install --global .`. This also needs Git, Bash, curl, unzip and sha256sum, and it downloads Python and both solvers. The prebuilt package is on the [release page](https://github.com/snjax/hence-lang/releases), with its SHA-256. Run the command below in the download directory.

```sh unrun
npm install --global ./hence-lang-cli-0.1.0-beta.4.tgz
```
<!-- /npm-install -->

Start in an empty directory. Skip `hence examples` if you already have the examples in a checkout.

```sh
hence --version
hence examples
```

## Build and verify

On first use Elan downloads the [right version of Lean](../lean-toolchain), and Hence compiles its engine. Here this took 4 to 8 minutes, once for each version of Hence. You need no wallet and no RPC endpoint.

The code above is already in [Allocation.hence](../examples/auto/Allocation.hence). Ask what can make a call fail, build the contract into a new directory and verify the result.

```sh
src=examples/auto/Allocation.hence
out=.work/Allocation
hence explain "$src"
hence build "$src" "$out"
hence verify "$src" "$out"
```

`build` and `verify` print `Verified` with the hashes of the bytecode, and then what the [certificate](words.md), the theorem that Hence has proved, says about each method:

```text output
allocate(uint256,uint256)  at most 22,261 gas
  reverts only if it gets less gas or if
    the calldata does not match the signature
    ether is sent
    it runs inside a static call and has an effect
    line 7: free < amount
    line 8: free - amount < fee
```

The static call means that another contract called `allocate` from a `view` of its own, where nothing may change. Lines 7 and 8 are the two `require` statements. `explain` also listed two reasons that the proof excluded, so this list no longer has them: that `free` does not cover what line 9 takes, and that no value of `fees` satisfies the invariant.

The bytecode is in `creation.hex` and `runtime.hex`, and the interface in `abi.json`. Whoever receives the package runs `verify` with their own copy of the source. Nothing else in the package has to be trusted.

[After Verified](after-verified.md) shows how to deploy a package, test it and check what stands on the chain.

## Follow a call

| Request | Free | Reserved | Fees | Outcome |
|---|---:|---:|---:|---|
| Deploy | 10,000 | 0 | 0 | Ready |
| `allocate(250, 3)` | 9,747 | 250 | 3 | Success |
| `allocate(9747, 1)` | 9,747 | 250 | 3 | Revert |
| `available()` | 9,747 | 250 | 3 | Returns 9,747 |

The second `allocate` fits the amount check. Its fee would put the budget one unit over the limit. The second `require` fails and all three balances stay unchanged.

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

The rule compares the fees before and after each change of the state. It says nothing about who can spend the budget: in this contract, anyone can.

## Go on

* [A tour of Hence](tour.md): twelve small contracts, each with one new idea.
* [Coming from Solidity](from-solidity.md): what becomes of the things that you use every day.
* [Language reference](reference/index.md): every rule in one place.
* [Theorems about a contract](checking/theorems.md): whether somebody can gain at the cost of others, over many calls by several people.
* [Prove a contract that already exists](existing-code.md): a specification for the bytecode of Solidity or Vyper.

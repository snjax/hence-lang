# Hence

[Website](https://hence-lang.org/) · [Your first contract](docs/index.md) · [Language](docs/reference/index.md) · [Commands](docs/cli.md) · [Examples](examples/core/README.md) · [What you have to trust](docs/trust.md)

Hence is a declarative language for the EVM. You write what a contract does as mathematics, and nothing about storage, loops or word sizes. The compiler finds an implementation, and Lean checks one theorem: this creation code and this runtime code do what the specification says, for every caller, input and call history.

```hence
contract Allocation {
  state free, reserved, fees: UInt
  constructor() { free = 10000 }
  invariant free + reserved + fees == 10000

  external allocate(amount: UInt, fee: UInt) {
    require amount + fee <= free
    free -= amount + fee
    reserved += amount
    fees = ?
  }
}
```

`fees = ?` is the only value that the invariant allows. Hence finds the formula, compiles it and proves it.

**[Beta.2](BETA.2.md)** reduces the deployment gas of the verified 3pool example by 39.6% and the cost of 100 quotes, trades and liquidity operations by 11.9% compared with beta.1. See the [measurements](docs/gas.md#3pool-regression-check), [import guide](docs/existing-code.md) and [theorems about a specification](docs/checking/theorems.md).

**This is a beta.** The [state of the beta](docs/beta.md) says what verifies and what does not work yet, and the [beta plan](BETA.md) has the milestones. Use it for local experiments. There was no independent audit, and a contract that holds real assets needs one.

**Expect refusals.** Of 58 contracts that we wrote from the guide alone, 22 verified on the first run, and of the six in the independent round none. A refusal does not mean that your contract is wrong. The [limits](docs/limits.md) say what does not work yet, and [this page](docs/troubleshooting.md#a-correct-contract-is-refused) says what helps.

## Try it

You need Linux x86-64 with glibc 2.27 or later, Node.js 18+ with npm, tar, gzip and [Elan](https://lean-lang.org/install/). To build the command from a checkout of this repository, you also need Git, Bash, curl, unzip and sha256sum. The build downloads Python and both solvers:

```sh unrun
npm install --global .
hence --version
```

Then, in an empty directory:

```sh
hence examples
hence explain examples/auto/Claim.hence
hence build examples/auto/Claim.hence .work/Claim
hence verify examples/auto/Claim.hence .work/Claim
hence prove examples/core/properties/ShareLedger.hence
```

* `explain` lists every method and what can make it revert.
* `build` compiles the contract and proves the theorem about the exact bytes. The package holds the bytecode, the ABI, the source and hints for the proof.
* `verify` proves the theorem again for a package that you received, from the source that you approved. Even a changed space requires a new build.
* `prove` proves properties of a contract from its source alone. With `--package DIR` they hold for the bytecode.
* `theorem` checks [theorems about whole histories](docs/checking/theorems.md), for example that nobody can gain by trading with a pool. It is optional and shows the calls that break a false one.
* `import` writes a draft of a specification for [a contract that already exists](docs/existing-code.md), compiled by Solidity or Vyper, and compares both.

The first command that reads a contract compiles the engine, and the first `build` also its tactics. Together this took over 4 minutes here with 16 threads and about 8 with four. It happens once for each version. The command brings its own Python and both solvers.

## What a certificate says

* A call that succeeds returns, stores and logs what the specification says.
* No other storage of the contract changes. If a call changes a slot, this slot belongs to a field that the specification changes. A slot that belongs to no field never changes, with one exception: an upgrade changes the word with the version and the address of its code.
* A call reverts only for a reason in the specification, if it has enough gas. The report lists the reasons for each method. The [trust page](docs/trust.md#what-the-theorem-says) names rare exceptions for libraries and upgrades.
* Every method and the constructor have a proved gas bound. The gas that called and created contracts use comes on top. For an upgrade and the calls after it, the report states an amount that is enough, and not the most that they can use.
* Code of others may run before, between and during the calls. A method that the source does not allow during an external call reverts then, views included. Only while your contract makes a static call, its views may still answer, with the state before that call.
* All of this holds as long as no two hashes collide, because two table entries could then share a storage slot. The report states a bound for the probability.

The theorem rests on these things:

* the specification, and that Hence reads it as you do,
* a model of the EVM for Cancun. Ethereum has had two upgrades since then, Pectra in May 2025 and Fusaka in December 2025. We have not compared the model with all their rules. The gas bounds are proved for the prices of Cancun, and count what a call to an account that delegates can cost more since Pectra. The next upgrade, Glamsterdam, [raises the prices of storage](https://blog.ethereum.org/2026/08/24/glamsterdam-repricing-testing),
* Lean with its native evaluation and its C compiler,
* the solvers Z3 and cvc5, our translation of conditions for them, and the program that puts their answers together,
* Keccak-256, which is taken as a random function,
* the contracts that yours calls as `certified`: each of them must have been created with the creation code of its package. The certificate cannot see this, and the report lists it under `deployment`,
* if your contract uses them: what its source assumes about other contracts, the code of a library at its address, and the code that an upgrade installs. The report lists these conditions too.

The [trust page](docs/trust.md) has the exact list, and what the theorem does not say.

## This repository

| Folder | Content |
| --- | --- |
| [examples](examples/core/README.md) | Contracts from an allowance table to two whole protocols: the market of Uniswap V1, for any token that answers, and Curve's 3pool, proved with the token of this repository as its three coins and not with DAI, USDC and USDT. A [table](examples/core/README.md#other-contracts-that-they-call) says which contracts each example can call |
| [Hence/Core](design/Core.md) | The language, the checker and its proofs in Lean |
| [backend/core](design/CoreHints.md) | The compiler. Nothing depends on its correctness except whether a build succeeds |
| [scripts](docs/cli.md), [untrusted](untrusted/README.md) | The commands, and the programs that test the engine |
| [bench/core](bench/core) | The contracts in Solidity and Lithe that the gas is compared with |

`python3 -B untrusted/beta_ci.py jobs --candidate` lists the checks of a release, and `python3 -B untrusted/beta_ci.py SUITE` runs one of them.

## Licence

Hence is under the [MIT licence](LICENSE). Some files in this repository come from other projects and keep their own terms. The [list of third-party files](design/third-party.md) names them.

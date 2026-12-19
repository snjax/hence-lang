# Quickstart

Hence is a declarative language for EVM contracts. Specify the state, the permitted changes and the invariants. The compiler proposes an implementation. The verifier checks the creation and runtime bytes against the source in Lean.

## Install the tools

On Linux, install Python 3.11 or later and [Elan](https://lean-lang.org/install/). From the project root, run

```sh
export PATH="$PWD/bin:$PATH"
lake --version
hence --help
```

Elan selects the Lean and Lake versions in [lean-toolchain](../lean-toolchain). The first build may download tools and take several minutes to prepare the Lean modules. The examples below require no wallet, RPC node or external solver.

## Verify a quote

An exact-output swap has to charge for the full value of the tokens the trader will receive. In [ExactOut.hence](../examples/auto/curves/ExactOut.hence), two inequalities specify a tight price bound. A rate of 1.0375 and a payout of 79 units imply a liability of 81.9625, so the integer quote must be 82. Read [the Balancer case study](amm.md#balancer-v2) to see why the rounding direction matters.

```sh
src=examples/auto/curves/ExactOut.hence
hence explain "$src"
hence build "$src" .work/ExactOut --engine auto
hence verify "$src" .work/ExactOut --engine auto
```

Choose an unused directory for each build. Use the same path when you verify it. `explain` lists the methods. `build` generates and checks a package. `verify` checks it again against the specified source. Keep an approved copy of the specification outside the package.

## Read the result

| File | Contents |
| --- | --- |
| `creation.hex` | Deployment bytecode |
| `runtime.hex` | Code installed at the contract address |
| `abi.json` | Methods, events and errors |
| `AutoProof.lean` | Generated Lean proof for the Auto profile |
| `plan.json` | State representation and compilation plan |

To see how a wrong implementation fails, run `python3 -B scripts/test_exact_out.py`. It changes the bytecode to round down while keeping the specification fixed. The test succeeds when Lean accepts the original and rejects the mutation.

For a second example, [Claim.hence](../examples/auto/Claim.hence) starts with 10,000 units in reserve. A successful redemption debits the reserve and emits an event. An excessive claim returns the typed error `Insufficient(amount)`.

```sh
hence explain examples/auto/Claim.hence
hence build examples/auto/Claim.hence .work/Claim --engine auto
hence verify examples/auto/Claim.hence .work/Claim --engine auto
```

## Choose a profile

- [Auto](../examples/auto/README.md) reads text files with a `.hence` extension. Use it for local transitions, integer formulas and balances.
- [Fixed](language.md#your-first-fixed-contract) embeds the DSL in Lean. It supports external calls, events, errors and verification across multiple contracts. Only load trusted Lean sources, as they can execute code.
- The [CLI reference](../scripts/hence.md) covers specialized profiles, commands and trust modes.

This alpha is for experiments. Review the [certificate guarantees](conformance.md), [trust assumptions](trust.md) and [coverage](status.md) before relying on any result.

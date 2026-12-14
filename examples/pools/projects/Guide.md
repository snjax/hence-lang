# Deploying a pool from one file

Choose the contract family and its deployment in one ASCII file. The family
selects a complete pool specification and certified fixed-supply ERC20s.

```
deploy V1 {
  creator = 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
  nonce = 0
  maxPoolGas = 237510
  maxPoolBytes = 852
}
```

Run these from the repository root with the pinned Lean toolchain.

```sh
python3 scripts/pool_project.py examples/pools/projects/V1.fem --plan
python3 scripts/pool_project.py examples/pools/projects/V1.fem --out .work/ProjectV1
python3 scripts/pool_project.py examples/pools/projects/V1.fem --check .work/ProjectV1
```

`--plan` previews addresses, CREATE order, image hashes and cost before the
proof run. `--out` builds a certified package. `--check` compares a supplied
package to your original source and reconstructs the proof in a fresh
directory. Both proof modes run Lean at trust level zero, audit theorem
dependencies and replay the generated modules with leanchecker. They leave
existing packages untouched. Choose a new output directory after an edit.
These commands run locally without sending transactions.

## Families

| Example | Operations | Assets in creation order | Fee rule |
| --- | --- | --- | --- |
| [V1](V1.fem) | One initial LP and four trade methods | assetA, assetB | Input factor 997/1000 |
| [Liquidity](Liquidity.fem) | Multiple LPs, transferable units, deposits, withdrawals and trades | assetA, assetB | Input factor 997/1000 |
| [Stable](Stable.fem) | One initial LP and six directed exchanges | coinA, coinB, coinC | Normalized output divided by 2500, rounded down |

The pool is created last. The ERC20 instances have separate ledgers with
10^24 base units each. V1 and Liquidity use 18-decimal assets. Stable uses
18/6/6 decimals. The linked implementations and fee formulas are fixed by
the Lean specifications for [V1](../../../FormalEVM/DSL/Contracts/V1.lean),
[Liquidity](../../../FormalEVM/DSL/Contracts/Liquidity.lean) and
[Stable](../../../FormalEVM/DSL/Contracts/Stable.lean). Changing a formula
requires a new implementation proof. An unknown field such as `fee` is
rejected.

## Linking

- `creator` requests consecutive CREATE addresses. The first `nonce`
  defaults to zero. The examples use the first local Anvil account. Each
  example assumes its own fresh deployment.
- Alternatively, specify `pool` and **all** asset addresses as in
  [Explicit.fem](Explicit.fem). This checks a placement at those addresses
  without claiming they can be reached from a particular creator. Each
  address must be distinct and between 11 and 2^160−1. External assets
  still require the certified code and initialization of this family.
- Combining both forms as in [Liquidity.fem](Liquidity.fem) treats every
  explicit address as an assertion about CREATE. A discrepancy stops the
  build. A nonce without a creator is an error.
- `maxPoolGas` and `maxPoolBytes` are optional positive limits. The first
  covers the pool creation transaction with an empty access list, excluding
  the separate token deployments. The second covers the deposited pool
  runtime. Both are checked in the final theorem. Omit them for a first
  preview if you change addresses.
- Use decimal or `0x` hexadecimal integers. Each field may occur once in
  any order. Separate assignments by spaces or newlines. Files are limited
  to 1024 bytes. Comments, expressions, imports and extra declarations
  are rejected.

## What a package proves

`project.fem` preserves the original bytes, including whitespace.
`link.fem` names every resolved address. The proof module contains the
original bytes as a list of numbers. Its `requested` theorem checks the
same [parser](../../../scripts/PoolPlan.lean) in the Lean kernel and ties
the chosen family, address constraints and deployment limits to the
certified runtime and constructor. Where a creator is present, the theorem
includes the computed CREATE sequence. A one-byte source edit requires
a new package even if it leaves the addresses unchanged.

The `delivered` theorem covers the actual token and pool images. The
history guarantees retain the family's `applicable` conditions, including
initial gas budgets, target addresses and separation of accessed token
storage keys. See [the pair proof](../Link.md) or [Stable](../Stable.md)
for the execution scope. No claim is made about a live chain's state,
nonce availability, or arbitrary code already present at an address.

The manifest records hashes, measured byte length, deployment gas, audited
roots and the module list. Verification reads supplied files as data. Only
proofs regenerated from local templates and candidate images are executed.
Stable additionally reconstructs its fixed six-decimal token from the local
[StableB](../../tokens/StableB.fem) specification. The local repository,
Lean toolchain and shared library definitions are inputs to verification.
Run `python3 scripts/test_pool_project.py` to check the parser, limits,
source binding and rejection of altered packages.

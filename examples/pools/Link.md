# Linking verified two-token pools

For a single source file with optional CREATE and deployment limits, see
[deploying a pool from one file](projects/Guide.md).

Use the pool specification in [Liquidity.lean](../../Hence/DSL/Contracts/Liquidity.lean)
and bind its three named endpoints in [Linked.hence](Linked.hence). The fixed-supply
Token implementation is shared. The two deployments have distinct ledgers
and can have different creators. Each endpoint must be distinct, above
the Cancun precompiles and smaller than 2^160. Both decimal and hex work.

Run from the project root with the pinned Lean toolchain.

```sh
python3 scripts/link.py examples/pools/Linked.hence --output .work/Pair
python3 scripts/verify_link.py examples/pools/Linked.hence --output .work/Pair
```

The second command reads candidate hex as data, rebuilds a fresh proof
project from local templates and checks that all package files match.
It does not import the assembler or execute delivered Lean source or build
files. Both commands build the specialized modules, check theorem roots
with Lean at trust level zero, restrict the axiom set to propext,
Classical.choice and Quot.sound, and replay every generated module with
leanchecker. The repository and its shared EVM, Token and DSL definitions
are local inputs. Run the repository audit for the shared dependencies.
The fast parser, relocation and tampering tests run separately with
`python3 scripts/test_link.py`.

## Consecutive CREATE transactions

The optional sender mode derives the addresses from a creator and the
first nonce. The first two transactions create assetA and assetB, the
third creates the pool. An explicit link file can be supplied as a further
check. The standard local Anvil sender starts at nonce zero.

```sh
sender=0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
python3 scripts/link.py --sender "$sender" --nonce 0
python3 scripts/verify_link.py examples/pools/Anvil.hence --sender "$sender" --nonce 0
python3 bench/toolchain.py
python3 bench/linked_liquidity.py
```

The last command starts a disposable Cancun chain. It checks deployment
addresses and code, all twelve methods, rollback on a failed second
transfer, a direct donation, two LPs and a new epoch after full redemption.
For this sender and nonce the pool uses 380119 deployment gas and each
token uses 231713. Deployment gas can change with the addresses.

## V1 profile

[V1.lean](../../Hence/DSL/Contracts/V1.lean) has a single initial LP,
four views and four trades. Shares remain with the original provider.
The [V1 link](V1.hence) selects this profile. Without a file, choose
`--profile V1` to derive the three addresses from the creator.

```sh
sender=0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
python3 scripts/link.py --profile V1 --sender "$sender" --output .work/PairV1
python3 scripts/verify_link.py examples/pools/V1.hence --sender "$sender" --output .work/PairV1
python3 bench/linked_liquidity.py .work/PairV1
```

This run checks all nine methods including rejection of a second seed.
V1 deployment costs 237510 gas with these endpoints.

When both addresses take 20 bytes, each pair of trades shares one
address literal. The first seed transfer reuses the same code in both
pools. Liquidity also shares the second literal with its second transfer.
V1 keeps that transfer inline to reduce gas spent on a failed seed.
For a bit set only in the low byte of A, the two direction tests use
a bit mask. Otherwise the code compares the full address. Only A and B
reach these branches. The generated proofs check the selected branch,
both jumps through the shared code, stack and memory effects and gas costs
for the actual byte sequence.

Run `python3 scripts/test_link_mask.py` to exercise two deliberately
incorrect V1 builds. The test changes both the selected bit in the bytes
and the local proof hints to a bit shared by both assets. Lean should
verify the resulting instruction trace and reject its composition with
the reverse trade. Each direction test is changed separately, first at
the reserve read and then at the reserve write.

## Certificate and boundary

The default output directory is `.work/PoolLink`. It contains the link,
four byte images, both ABIs exported from the DSL, generated Lean sources
and a manifest with SHA-256 digests and theorem dependencies.
The output directory is reusable for an identical build. Choose a new
directory for another deployment.

Read the generated `PoolLink.lean` first. The theorem
`Hence.Liquidity.delivered` identifies the DSL link, initializers and
runtime bytes. It proves pool pricing, implementation of the pool and token
specifications and a trace from creation through the entire supplied list
of calls. The final ledger still contains all three runtimes at the
requested addresses. Changes to immediates, byte offsets, jump tables and
gas are checked in Lean for each supplied image. The optional theorem
`Hence.Liquidity.sequential` connects that trace to the CREATE addresses
at the requested creator nonces. For V1 these two roots are
`Hence.V1.delivered` and `Hence.V1.sequential`.

The model starts with fresh, separately deployed accounts. Transaction
signatures, sender funding, admission to the chain and occupancy of the
addresses in an existing chain are outside this result. The decidable
`applicable` condition checks creator restrictions, deployment budgets,
direct call destinations and disjointness of the actual token storage
keys used by the history. Direct calls target one of the three accounts.
Token calls by the pool occur as children of a pool call. Reverts and
out-of-gas receipts are included. Replacing either asset with a different
token implementation requires a new certificate.

## Five deployment profiles

Run the fast input, relocation and mutation tests for V1, Liquidity,
Stable and Flash with `python3 scripts/check_linked.py`. To generate all
five packages, including the [ERC-20 proxy](../tokens/README.md#update-erc-20),
and replay their Lean proofs, add `--linked`. Each profile
uses an independent deployment starting at nonce zero. The Anvil option
requires the local benchmark toolchain and starts fresh chains.

```sh
python3 bench/toolchain.py --only anvil
python3 scripts/check_linked.py --linked --anvil
python3 scripts/check_linked.py --linked --only V1
python3 scripts/check_linked.py --check .work
```

The output directories are `.work/LinkedV1`, `.work/LinkedLiquidity`,
`.work/LinkedStable`, `.work/LinkedFlash` and `.work/LinkedTokenProxy`.
An existing package is
checked in a fresh Lean project without overwriting it. `--check DIR`
expects those five directories inside `DIR` and never generates missing
packages. Each checker uses a copy of the submitted data and the proof
templates from the local checkout. Use `--only` to narrow a full replay.

The historical [research archive](../../scripts/release.py) requires the
[original benchmark inputs](../../bench/README.md#reproduce-the-historical-inputs).
Run its packaging commands in that checkout. It runs the fast linker tests
by default. See the [alpha distribution](../../docs/alpha.md) for its separate
packaging and replay commands. With `--linked` the research archive
includes all five packages under `artifacts`, a SHA-256 digest for
each package tree and checksums for all files. Lake build caches and
local package manifests are excluded from these deployment packages.

```sh
python3 scripts/release.py --linked
rev=$(git rev-parse HEAD)
name="hence-$(git rev-parse --short=12 HEAD)-linked"
tar -xzf ".work/releases/$name.tar.gz" -C .work
python3 scripts/verify_release.py --revision "$rev" --linked ".work/$name"
```

For independent verification, select the revision and run the last
command from a trusted checkout. The verifier rebuilds the source and
proofs from that revision and checks every archived file against them.

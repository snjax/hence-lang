# Deploying a pool from one file

Choose a full declaration to review the contract and its deployment in
one ASCII file. Each example starts with a deployment block. You can also
supply just this block to use the built-in specification.

```
deploy V1 {
  creator = 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
  nonce = 0
  maxPoolGas = 237510
  maxPoolBytes = 852
}
```

Run these commands with the [alpha CLI](../../../docs/index.md#install-hence)
from the repository root. In an empty directory, run `hence examples` first.

```sh
pool=examples/pools/projects/FullStable.hence
hence explain "$pool" --engine alpha
hence prove "$pool" --no-round-trip --out .work/StableFlow.lean --engine alpha
hence build "$pool" .work/Stable --engine alpha
hence verify "$pool" .work/Stable --engine alpha
```

`explain` previews the addresses, CREATE order, image hashes and pool
deployment cost. The [model proof](../../../docs/no-arbitrage.md) uses only
the full Stable specification. It can run before there is a package.

`build` produces the pool and token certificates. Supply the approved input
again to `verify`. The verifier rebuilds the proof from the candidate images
in a fresh directory. Both commands run Lean at trust level zero, audit
theorem dependencies and replay the generated modules with leanchecker.
Existing packages stay untouched. Choose a new output directory after an
edit. These commands run locally without sending transactions.

The checkout also provides `python3 scripts/pool_project.py "$pool"` with
`--plan`, `--out DIR` and `--check DIR` for the preview, build and verification
steps respectively.

## Families

| Full contract | Short form | Operations | Assets in creation order | Fee rule |
| --- | --- | --- | --- | --- |
| [FullV1](FullV1.hence) | [V1](V1.hence) | One initial LP and four trade methods | assetA, assetB | Default input factor 997/1000 |
| [FeeV1](FeeV1.hence) | Full source only | Same operations as FullV1 | assetA, assetB | Configurable input factor, example 995/1000 |
| [FullLiquidity](FullLiquidity.hence) | [Liquidity](Liquidity.hence) | Multiple LPs, transferable units, deposits, withdrawals and trades | assetA, assetB | Default input factor 997/1000 |
| [FeeLiquidity](FeeLiquidity.hence) | Full source only | Same operations as FullLiquidity | assetA, assetB | Configurable input factor, example 995/1000 |
| [FullStable](FullStable.hence) | [Stable](Stable.hence) | One initial LP and six directed exchanges | coinA, coinB, coinC | Normalized output divided by 2500, rounded down |

The pool is created last. The ERC20 instances have separate ledgers with
10^24 base units each. V1 and Liquidity use 18-decimal assets. Stable uses
18/6/6 decimals. The Lean specifications for
[V1](../../../Hence/DSL/Contracts/V1.lean),
[Liquidity](../../../Hence/DSL/Contracts/Liquidity.lean) and
[Stable](../../../Hence/DSL/Contracts/Stable.lean) fix the linked
implementations. V1 and Liquidity can specialize their pricing at build time.

## Choosing a V1 or Liquidity fee

Edit the single line after `guard transient` in [FeeV1](FeeV1.hence) or
[FeeLiquidity](FeeLiquidity.hence).

```
const netPermille = 995
```

The fraction of input used for pricing is 995/1000, giving a fee of 0.5%.
Both `exactInput` and `exactOutput` use this value in both directions.
The pool receives the entire input. The coefficient is fixed in the
deployed code and consumes no storage. You can rename `netPermille` to
a fresh identifier such as `swapFactor` at its declaration and both uses.

In [FullV1](FullV1.hence) and [FullLiquidity](FullLiquidity.hence), you can
also edit the two literal factors directly. For a 0.9% fee, replace
`997 * dx` with `991 * dx` and `997 * (y - dy)` with `991 * (y - dy)`.
The compiler infers a single factor from the parsed contract. Lean checks
the entire source against the specialized contract, including both quote
directions. A named constant must agree with the formulas even if they use
literals.

Use a decimal integer from 343 to 999. The lower limit comes from the
optimized exact-input quote. For positive reserves at most 10^24 and
input at least 2^161, the quote is always the output reserve minus one. The proof
uses `1000 * (10^24)^2 ≤ netPermille * 2^161`, which first holds at 343.
The upper limit requires a positive fee. Rates outside these bounds,
a mismatched factor in either formula, or a `fee` field in `deploy` are
rejected. Other economic formulas still require implementation proofs.

```sh
python3 scripts/pool_project.py examples/pools/projects/FeeV1.hence --plan
python3 scripts/pool_project.py examples/pools/projects/FeeV1.hence --out .work/FeeV1
python3 scripts/pool_project.py examples/pools/projects/FeeV1.hence --check .work/FeeV1
python3 scripts/pool_project.py examples/pools/projects/FeeLiquidity.hence --plan
python3 scripts/pool_project.py examples/pools/projects/FeeLiquidity.hence --out .work/FeeLiquidity
python3 scripts/pool_project.py examples/pools/projects/FeeLiquidity.hence --check .work/FeeLiquidity
```

The preview and manifest include `netPermille` and `feePermille` for a
named constant or a nondefault literal factor.
Each build specializes the rounding, reserve and word-size proofs and
checks both pricing paths against the actual instructions. To compare
equivalent implementations on a local Anvil with this example's CREATE
addresses, run `python3 bench/linked_compare.py .work/FeeV1 --write .work/FeeReports`.
Replace `.work/FeeV1` with `.work/FeeLiquidity` to compare the multi-LP
contract. The same coefficient is used for all reference compilers.

## Contract source

The full form continues after the deployment block with `contract V1 { ... }`,
`contract Liquidity { ... }` or `contract Stable { ... }`. For example, the
pricing transition in [FullV1](FullV1.hence) reads as follows.

```
transition exactInput(x: UInt, y: UInt, dx: UInt, minimum: UInt) {
  require x > 0
  require minimum > 0
  let net = 997 * dx
  let dy = net * y / (1000 * x + net)
  require dy >= minimum
  return dy
}
```

An `external` method defines an ABI entry. A `transition` has lexical scope
and may invoke earlier transitions. Arguments and local bindings are
read-only values. A `storage UInt` parameter can refer to a named scalar
state variable. Two such parameters in one invocation must refer to
different variables. The `guard transient` policy closes the pool to
callbacks while it interacts with the linked ERC20s. Calls use their
certified ABI.

[FullStable](FullStable.hence) defines the liquidity curve once. Each swap
chooses the least integer level above or equal to the current liquidity,
then the largest debit that preserves it. Local `min ?` and `max ?` choices
also express the rounding policy for fees and transfers.
See [the pricing rules](../../../docs/no-arbitrage.md#one-curve-six-swaps).

```hence
external swapAB(amount, minimum) = exchange(coinA, coinB, coinC, 1, scale)
```

The five fixed arguments bind the route and units. The two names on the left
must match the final parameters of `exchange` in order. They inherit their
types, so the ABI signature is `swapAB(uint256,uint256)`. An omitted, extra
or reordered name fails translation.

The [contract parser](../../../Hence/DSL/PoolSource.lean) builds the
typed DSL contract from the full source, substituting the linked addresses.
The backend compares this tree with the family instantiated at the same
addresses and pricing parameters. Renaming a local variable or reversing
a comparison with its operands can yield the same tree. Changing the
recipient of a payment or a storage write changes the tree even when the
ABI stays the same. In that case the CLI identifies the affected methods
or declarations and stops. It can also reject mathematically equivalent
rewrites that yield different trees.

### Optimizing a frequent swap

The six swap methods share the code that arranges the token addresses on the stack.
If most trades go from C to B or from C to A, try a second build from the same source.

```sh
pool=examples/pools/projects/FullStable.hence
hence build "$pool" .work/Weighted --call-weight swapCB=9 --call-weight swapCA=4 --engine alpha
hence prove "$pool" --no-round-trip --package .work/Weighted --engine alpha
```

The compiler considers 12 orders with the same code size. It minimizes the weighted
cost of arranging the addresses. Each step adds four gas. Unlisted swaps have zero
weight. Without weights, the compiler keeps the original order. Verification
derives the order, token addresses and path costs from the supplied bytes.
The weights never restrict which swaps a caller may use.

On the nine successful swaps in [the settlement test](../../../scripts/test_pool_settlement.py),
these weights reduced the total from 792,552 to 792,548 gas. The reverted calls
cost 36 more gas in total. Both builds used 457,779 gas to deploy the 1,871-byte
pool runtime. Compare both successful and reverted calls on your own workload.

### Changing the economics of Stable

To charge 5 basis points, change the fee divisor from `2500` to `2000`.
To accrue one third of that fee, change the admin divisor from `2` to `3`.

```hence
let fee   = max ? { fee * 2000 <= dy }
let admin = max ? { admin * unitOut * 3 <= fee }
let paid  = max ? { paid * unitOut + fee <= dy }
```

You can also replace the two curve coefficients `5999` and `6000` with
`2999` and `3000`. Run the three commands above with your edited file and
a new output directory. Check the four values in the plan. The certificate
binds the exact source, all six trades, the integer rounding inequalities
and the deployed bytes. Verifying the original package with the edited
source fails even for a local rename.

This backend supports fee divisors from 2 to 65535, admin divisors from
2 to 255 and coefficient pairs `(m-1, m)` for even `m` from 512 to 24856.
These limits cover the current proof of fee retention, instruction widths
and intermediate products. They impose no extra checks on trades.

## Linking

- `creator` requests consecutive CREATE addresses. The first `nonce`
  defaults to zero. The examples use the first local Anvil account. Each
  example assumes its own fresh deployment.
- Alternatively, specify `pool` and **all** asset addresses as in
  [Explicit.hence](Explicit.hence). This checks a placement at those addresses
  without claiming they can be reached from a particular creator. Each
  address must be distinct and between 11 and 2^160−1. External assets
  still require the certified code and initialization of this family.
- Combining both forms as in [Liquidity.hence](Liquidity.hence) treats every
  explicit address as an assertion about CREATE. A discrepancy stops the
  build. A nonce without a creator is an error.
- `maxPoolGas` and `maxPoolBytes` are optional positive limits. The first
  covers the pool creation transaction with an empty access list, excluding
  the separate token deployments. The second covers the deposited pool
  runtime. Both are checked in the final theorem. Omit them for a first
  preview if you change addresses.
- Use decimal or `0x` hexadecimal integers. Each field may occur once in
  any order. Separate assignments by spaces or newlines. The deployment
  block is limited to 1024 bytes and accepts literal values. A full project
  can contain up to 6144 bytes. Comments, imports, Lean commands and
  trailing declarations are rejected.

## What a package proves

`project.hence` preserves the original bytes, including whitespace.
`link.hence` names every resolved address. The proof module contains the
original bytes as a list of numbers. Its `requested` theorem checks the
same [parser](../../../scripts/PoolPlan.lean) in the Lean kernel and ties
the chosen family, address constraints and deployment limits to the
certified runtime and constructor. For a full declaration the same theorem
also proves `DSL.PoolSource.Translation` or, for a declared rate,
`DSL.PoolSource.PricedTranslation`. Parsing the supplied file at these
addresses yields exactly the contract used by the implementation proof.
The latter also binds the coefficient to the source. The theorem states
the exact integer inequalities for both rounding directions. Exact-output
trades add one to the input quotient even for exact division.
For Liquidity the theorem also pins the fee and rounding contributions to
growth of the reserve product per squared LP supply. For one successful
trade with reserves `x, y`, input `dx`, output `dy` and unchanged supply `s`,
these are the exact numerators over the common denominator `1000 * s^4`.

```
fees     = (1000 - netPermille) * dx * (y - dy) * s^2
rounding = (netPermille * dx * (y - dy) - 1000 * x * dy) * s^2
```

[Attribution](../../../Hence/DSL/Examples/LiquidityAttribution.lean)
combines these contributions across successful calls within an active
epoch. Burning the last share closes the epoch.

Where a creator is present, the theorem includes the computed CREATE
sequence. A one-byte source edit requires a new package even if it leaves
the addresses unchanged.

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
[StableB](../../tokens/StableB.hence) specification. The local repository,
Lean toolchain and shared library definitions are inputs to verification.
Run `python3 scripts/test_pool_project.py` to check the parser, limits,
source binding and rejection of altered packages.
Run `python3 scripts/test_pool_source.py` to check the full example sources
and three edited bodies in the kernel, independently of the CLI preflight.
It also checks that each fee variant differs from its default contract
and that the default rate fails to describe the supplied source.
The script uses the small reference addresses for each family. Each actual
package repeats the positive check with its own deployment addresses.

## Exposing Stable state

In [FullStable](FullStable.hence), insert either declaration between methods.
The return type follows the state declaration. The provider is an address and
the number of shares is a uint256 at the ABI boundary.

```hence
external view providerAddress() = provider
external view outstanding() = shares
```

A new getter shares the pool's transient guard and reads one existing field.
Adding one leaves the set of allowed state changes unchanged. The checker
compares the whole method list, including order, to the source. A getter with
arguments, a computed expression or a duplicate signature is outside this
subset. The compact dispatcher needs a collision-free mask or modulus for
its 32 slots and a one-byte half-offset for each method. It checks the full
selector after selecting a slot. A selector ending in zero also needs an
explicit length check because EVM zero-extends short inputs.

## Repeating a Stable proof

Each `--out` and `--check` run generates a fresh Lake project. A
successful run can leave one build in the checkout at
`.lake/stable-linked-local-v1`.
The verifier never seeds this project from the delivery's `.lake` or from
the host build tree. Lake still builds the host library as a dependency.
Only a successful audit and package comparison or export can update the
snapshot. The build has a 256 MiB retention limit. The package contains
no cache files.

The cache belongs to the trusted local checkout. Keep it private. Its
SHA-256 digest detects corruption and is unsuitable for authenticating a
snapshot from another machine. Changes to the Lean revision, pinned
toolchain, Lake configuration, host sources, declared inputs or generated
module names trigger a fresh build. Changing generated Lean source bytes
invalidates that module and its importers using the previous local Lake
dependency graph. Lake rehashes all inputs with downloads disabled.
Every check runs a local `lean --trust=0` query that imports the rebuilt
`StableLink` module and reads all three ABIs and the axioms of each
required theorem. The verifier supplies the query and the list of theorem
names. It then replays every generated module using
`leanchecker -v StableLink FixedStableB`. The final manifest and delivery
checks are identical on cache hits and misses.

To measure the effect on the same package, use a new output directory.
The first command builds it and warms the snapshot. The second bypasses
both reading and writing the snapshot, retaining the normal host library.
The third allows reuse. Compare the two verification times and confirm
the same module count, root count and gas figure.

```sh
source_file=examples/pools/projects/FullStable.hence
mkdir -p .work
bundle=$(mktemp -d .work/stable-cache.XXXXXX)/package
python3 -B scripts/pool_project.py "$source_file" --out "$bundle"
time env HENCE_STABLE_CACHE=0 python3 -B scripts/pool_project.py "$source_file" --check "$bundle"
time env HENCE_STABLE_CACHE=1 python3 -B scripts/pool_project.py "$source_file" --check "$bundle"
```

Run `python3 -B scripts/test_stable_cache.py` for the smaller regression.
It uses two generated Lean modules and a host dependency. It checks that a
stale proof fails after changing a definition even with a preserved file
timestamp, and checks isolation from supplied artifacts and failed runs.
